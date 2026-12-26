/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.One
public import LogEuler.Zoom.DilationFourier
public import LogEuler.Moments
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! In the convention `J (a,b) = (-b,a)`, the curl of the prescribed
velocity is minus the scalar after applying the numerator symbol. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff
namespace LogEuler.Plane.Zoom

variable {f : Field} {u : Point → Point} {m : ℝ → ℝ}

/-- Scalar curl in Cartesian coordinates. -/
def curl (u : Point → Point) (x : Point) : ℝ :=
  (fderiv ℝ u x (1,0)).2 - (fderiv ℝ u x (0,1)).1

/-- The phased real part of the scalar Fourier transform. -/
def inverseMode (f : Field) (x k : Point) : ℝ :=
  (transform f k).1 * cos (dot k x) - (transform f k).2 * sin (dot k x)

/-- Scalar multiplier reconstructed in the angular-frequency convention. -/
def inverseSymbol (m : ℝ → ℝ) (f : Field) (x : Point) : ℝ :=
  ((2*π)^2)⁻¹ * ∫ k : Point, m (√(sq k)) * inverseMode f x k

private theorem inverse_phase (x k : Point) :
    2 * π * ⟪frequencyScale k, WithLp.toLp 2 x⟫ = dot k x := by
  change 2 * π * ⟪WithLp.toLp 2 (((2*π)⁻¹ : ℝ) • k), WithLp.toLp 2 x⟫ = dot k x
  simp only [WithLp.prod_inner_apply, Prod.smul_fst, Prod.smul_snd,
    Real.inner_apply, smul_eq_mul, dot]
  field_simp

/-- Pointwise inversion without a truncation, on the original product plane. -/
theorem angular_inverse (hf : Rapid f) (x : Point) :
    ((2*π)^2)⁻¹ * (∫ k, inverseMode f x k) = f x := by
  let G := fun y : WithLp 2 Point =>
    Complex.exp (↑(2 * π * ⟪y, WithLp.toLp 2 x⟫) * Complex.I) * 𝓕 (fftPlane hf) y
  have hi : Integrable G := by
    refine (𝓕 (fftPlane hf)).integrable.norm.mono' ?_ ?_
    · exact (Continuous.mul (by fun_prop) (𝓕 (fftPlane hf)).continuous).aestronglyMeasurable
    · filter_upwards with y
      unfold G
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hg : (∫ y, G y) = (f x : ℂ) := by
    change (∫ y : WithLp 2 Point,
      Complex.exp (↑(2 * π * ⟪y, WithLp.toLp 2 x⟫) * Complex.I) • 𝓕 (fftPlane hf) y) = _
    rw [← Real.fourierInv_eq', ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
    rfl
  let H := fun k : Point => RCLike.re (G (WithLp.toLp 2 k))
  have he : (∫ k, H k) = f x := by
    unfold H
    rw [(WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
      (MeasurableEquiv.toLp 2 Point).measurableEmbedding (fun y => RCLike.re (G y)),
      integral_re hi, hg, RCLike.re_to_complex, Complex.ofReal_re]
  have heq : inverseMode f x = fun k : Point => H (((2*π)⁻¹ : ℝ) • k) := by
    funext k
    rw [inverseMode, ← hf.spectrum_apply]
    change (𝓕 (fftPlane hf) (frequencyScale k)).re * cos (dot k x) -
      (𝓕 (fftPlane hf) (frequencyScale k)).im * sin (dot k x) =
      RCLike.re (Complex.exp (↑(2 * π * ⟪frequencyScale k, WithLp.toLp 2 x⟫) *
        Complex.I) * 𝓕 (fftPlane hf) (frequencyScale k))
    rw [inverse_phase, RCLike.re_to_complex, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [heq, int_scale (by positivity : 0 < (2*π)⁻¹) H, smul_eq_mul, he, inv_pow, inv_inv,
    inv_mul_cancel_left₀ (by positivity)]

private theorem drift_cross {k : Point} (hk : k ≠ 0) (m : ℝ → ℝ) :
    k.1 * (drift m k).2 - k.2 * (drift m k).1 = m (√(sq k)) := by
  have hp : 0 < sq k := by
    by_cases hx : k.1 = 0
    · have hy : k.2 ≠ 0 := fun hy => hk (Prod.ext hx hy)
      unfold sq
      positivity
    unfold sq
    positivity
  calc
    _ = sq k * potential m (√(sq k)) := by
      simp only [drift, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sq]
      ring
    _ = _ := by
      rw [potential, ite_eq_right (sqrt_pos.mpr hp).ne', sq_sqrt hp.le,
        mul_div_cancel₀ _ hp.ne']

private def entry (m : ℝ → ℝ) (f : Field) (x v : Point) (p : Point →L[ℝ] ℝ)
    (k : Point) : ℝ :=
  dot k v * ((transform f k).2 * sin (dot k x) - (transform f k).1 * cos (dot k x)) *
    p (drift m k)

/-- At the origin the drift has been set to zero. The algebraic cancellation
of the inverse Laplacian only uses nonzero frequencies. -/
private theorem cross_ae (m : ℝ → ℝ) (f : Field) (x : Point) :
    (fun k => entry m f x (0,1) (ContinuousLinearMap.fst ℝ ℝ ℝ) k -
      entry m f x (1,0) (ContinuousLinearMap.snd ℝ ℝ ℝ) k) =ᵐ[volume]
    (fun k => m (√(sq k)) * inverseMode f x k) := by
  have h0 : ∀ᵐ k : Point, k ≠ 0 := by
    rw [ae_iff]
    have he : {k : Point | ¬ k ≠ 0} = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by
      ext k
      simp [Prod.ext_iff]
    rw [he, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    simp
  filter_upwards [h0] with k hk
  rw [← drift_cross hk m]
  simp [entry, inverseMode, dot]
  ring

/-- Absolute convergence holds for every polynomially bounded symbol. -/
theorem inverseSymbol_integrable (hm : SymbolBound m) (hf : Rapid f) (x : Point) :
    Integrable (fun k => m (√(sq k)) * inverseMode f x k) := by
  have hi := hf.moments.integrable_fderiv_entry hm hf.integrable x
  exact ((hi (0,1) (ContinuousLinearMap.fst ℝ ℝ ℝ)).sub
    (hi (1,0) (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr (cross_ae m f x)

/-- Curl of the general velocity law, with the sign fixed by the stated
orientation of the rotation. -/
theorem curl_of_symbol (hm : SymbolBound m) (hf : Rapid f) (hv : Velocity m f u) (x : Point) :
    curl u x = -inverseSymbol m f x := by
  have hi := hf.moments.integrable_fderiv_entry hm hf.integrable x
  apply neg_eq_iff_eq_neg.mp
  change -(ContinuousLinearMap.snd ℝ ℝ ℝ (fderiv ℝ u x (1,0)) -
    ContinuousLinearMap.fst ℝ ℝ ℝ (fderiv ℝ u x (0,1))) = _
  rw [neg_sub, hv.fderiv_entry_of_bound hm hf.moments, hv.fderiv_entry_of_bound hm hf.moments,
    ← mul_sub, ← integral_sub (hi (0,1) (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (hi (1,0) (ContinuousLinearMap.snd ℝ ℝ ℝ)), inverseSymbol]
  exact congrArg (fun a => ((2*π)^2)⁻¹ * a) (integral_congr_ae (cross_ae m f x))

theorem euler_curl (hf : Rapid f) (hv : Velocity (doublePower 0) f u) (x : Point) :
    curl u x = -f x := by
  rw [curl_of_symbol (SymbolBound.doublePower_bound le_rfl) hf hv]
  simpa only [inverseSymbol, doublePower, rpow_zero, one_mul] using
    congrArg Neg.neg (angular_inverse hf x)

/-- Interchanging the two spatial derivatives introduces no sign change. -/
theorem curl_direction (hu : ContDiff ℝ ∞ u) (x d : Point) :
    fderiv ℝ (curl u) x d = curl (fun y => fderiv ℝ u y d) x := by
  have hd := (hu.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x
  have hs : IsSymmSndFDerivAt ℝ u x := hu.contDiffAt.isSymmSndFDerivAt (by simp)
  have he (e : Point) : HasFDerivAt (fun y => fderiv ℝ u y e)
      ((fderiv ℝ (fderiv ℝ u) x).flip e) x := by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const e x)
  have hc := (he (1,0)).snd.sub (he (0,1)).fst
  change HasFDerivAt (curl u) _ x at hc
  rw [hc.fderiv, curl, (he d).fderiv]
  change (fderiv ℝ (fderiv ℝ u) x d (1,0)).2 - (fderiv ℝ (fderiv ℝ u) x d (0,1)).1 =
    (fderiv ℝ (fderiv ℝ u) x (1,0) d).2 - (fderiv ℝ (fderiv ℝ u) x (0,1) d).1
  rw [hs d (1,0), hs d (0,1)]

/-- The derivative of the curl has an absolutely convergent inverse Fourier
integral for every fixed direction and every polynomially bounded numerator. -/
theorem curl_fderiv (hm : SymbolBound m) (hf : Rapid f) (hv : Velocity m f u)
    (x d : Point) :
    Integrable (fun k => m (√(sq k)) * dot k d * sineFactor f x k) ∧
    fderiv ℝ (curl u) x d = ((2*π)^2)⁻¹ *
      ∫ k : Point, m (√(sq k)) * dot k d * sineFactor f x k := by
  have he : (fun k => m (√(sq k)) * inverseMode (fun y => fderiv ℝ f y d) x k) =
      fun k => -(m (√(sq k)) * dot k d * sineFactor f x k) := by
    funext k
    rw [inverseMode, transform_direction hf]
    dsimp only [sineFactor]
    ring
  constructor
  · have hi := inverseSymbol_integrable hm (rapid_direction hf d) x
    rw [he] at hi
    exact hi.neg.congr (Eventually.of_forall fun k => neg_neg _)
  rw [curl_direction (hv.smooth_of_bound hm hf.moments),
    curl_of_symbol hm (rapid_direction hf d) (velocity_direction hv hf hm d), inverseSymbol,
    he, integral_neg, mul_neg, neg_neg]

end LogEuler.Plane.Zoom
