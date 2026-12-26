/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.One
public import LogEuler.Zoom.DilationFourier
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Plancherel in the angular-frequency convention

Only the Hilbert product is used for Mathlib's complex Fourier isometry.
The squared modulus in the real coordinates of the problem is `sq`,
whereas the norm of the spatial differential is the operator norm for
the maximum norm on the domain.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
namespace LogEuler.Plane.Zoom

variable {f : Field}

/-- The two real Fourier components carry the full complex modulus. -/
private theorem spectrum_sq (hf : Rapid f) (k : Point) :
    sq (transform f k) = ‖𝓕 (fftPlane hf) (frequencyScale k)‖^2 := by
  rw [← hf.spectrum_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold sq
  rw [pow_two, pow_two]
  rfl

/-- The angular transform has Jacobian factor `(2π)²` in the plane.
Both squared moduli are integrable before identifying their integrals. -/
theorem angular_plancherel (hf : Rapid f) :
    Integrable (fun x => f x ^ 2) ∧ Integrable (fun k => sq (transform f k)) ∧
      (∫ k, sq (transform f k)) = (2 * π)^2 * ∫ x, f x ^ 2 := by
  let G := fun y : WithLp 2 Point => ‖𝓕 (fftPlane hf) y‖ ^ 2
  let H := fun k : Point => G (WithLp.toLp 2 k)
  have hvol := WithLp.volume_preserving_toLp ℝ ℝ
  have hemb := (MeasurableEquiv.toLp 2 Point).measurableEmbedding
  have hi : Integrable G :=
    ((𝓕 (fftPlane hf)).memLp 2 (by norm_num) volume).norm.integrable_sq
  have hj : Integrable H := (hvol.integrable_comp_emb hemb).mpr hi
  have hphys : Integrable (fun x => f x ^ 2) := by
    let _ : Measure.HasTemperateGrowth (volume : Measure Point) := by
      rw [Measure.volume_eq_prod]
      infer_instance
    exact (hf.schwartz.memLp 2 (by norm_num) volume).integrable_sq
  have he : (fun k => sq (transform f k)) =
      fun k : Point => H (((2 * π)⁻¹ : ℝ) • k) := funext (spectrum_sq hf)
  rw [he]
  have hpos : 0 < (2 * π)⁻¹ := by positivity
  refine ⟨hphys, (integrable_scale hpos H).mpr hj, ?_⟩
  rw [int_scale hpos H, smul_eq_mul, inv_pow, inv_inv]
  congr 1
  change (∫ k : Point, G (WithLp.toLp 2 k)) = _
  rw [hvol.integral_comp hemb G]
  unfold G
  rw [SchwartzMap.integral_norm_sq_fourier, ← hvol.integral_comp hemb]
  apply integral_congr_ae
  filter_upwards with x
  change ‖(f x : ℂ)‖^2 = f x ^ 2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact gradient identity before converting to the operator norm. -/
theorem gradient_plancherel (hf : Rapid f) :
    Integrable (fun k => sq k * sq (transform f k)) ∧
    Integrable (fun x => sq (fderiv ℝ f x (1,0), fderiv ℝ f x (0,1))) ∧
    (∫ k, sq k * sq (transform f k)) =
      (2*π)^2 * ∫ x, sq (fderiv ℝ f x (1,0), fderiv ℝ f x (0,1)) := by
  obtain ⟨ix, fx, ex⟩ := angular_plancherel (rapid_direction hf (1,0))
  obtain ⟨iy, fy, ey⟩ := angular_plancherel (rapid_direction hf (0,1))
  have he : (fun k => sq k * sq (transform f k)) =
      fun k => sq (transform (fun x => fderiv ℝ f x (1,0)) k) +
        sq (transform (fun x => fderiv ℝ f x (0,1)) k) := by
    funext k
    rw [transform_direction hf, transform_direction hf]
    dsimp only [sq, dot]
    ring
  rw [he]
  refine ⟨fx.add fy, ix.add iy, ?_⟩
  rw [integral_add fx fy, ex, ey, ← mul_add, ← integral_add ix iy]
  rfl

/-- Both diagonal directions are unit vectors for the maximum norm. -/
theorem coord_sq_le_opNorm_sq (A : Point →L[ℝ] ℝ) :
    sq (A (1,0), A (0,1)) ≤ ‖A‖^2 := by
  have h (d : Point) (hd : ‖d‖ = 1) : (A d)^2 ≤ ‖A‖^2 := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg A), ← Real.norm_eq_abs]
    exact (A.le_opNorm d).trans_eq (by rw [hd, mul_one])
  have hp := h ((1,0) + (0,1)) (by simp [Prod.norm_def])
  have hm := h ((1,0) - (0,1)) (by simp [Prod.norm_def])
  rw [map_add] at hp
  rw [map_sub] at hm
  dsimp only [sq]
  nlinarith only [hp, hm]

/-- The reverse comparison loses a factor of two after squaring. -/
theorem opNorm_sq_le_twice_coord_sq (A : Point →L[ℝ] ℝ) :
    ‖A‖^2 ≤ 2 * sq (A (1,0), A (0,1)) := by
  have hA : ‖A‖ ≤ ‖A (1,0)‖ + ‖A (0,1)‖ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
    intro d hd
    have hd₁ : ‖d.1‖ ≤ 1 := (norm_fst_le d).trans_eq hd
    have hd₂ : ‖d.2‖ ≤ 1 := (norm_snd_le d).trans_eq hd
    have hv : d.1 • ((1,0):Point) + d.2 • ((0,1):Point) = d := by ext <;> simp
    calc
      _ = ‖d.1 • A (1,0) + d.2 • A (0,1)‖ := by rw [← map_smul, ← map_smul, ← map_add, hv]
      _ ≤ ‖d.1 • A (1,0)‖ + ‖d.2 • A (0,1)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hd₁)
          (mul_le_of_le_one_left (norm_nonneg _) hd₂)
  refine (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans ?_
  dsimp only [sq, Real.norm_eq_abs]
  nlinarith only [sq_nonneg (|A (1,0)| - |A (0,1)|), sq_abs (A (1,0)), sq_abs (A (0,1))]

/-- The squared spatial operator norm is integrable without a support hypothesis. -/
theorem gradient_norm_integrable (hf : Rapid f) : Integrable (fun x => ‖fderiv ℝ f x‖^2) := by
  let _ : Measure.HasTemperateGrowth (volume : Measure Point) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact ((SchwartzMap.fderivCLM ℝ Point ℝ hf.schwartz).memLp 2
    (by norm_num) volume).norm.integrable_sq

end LogEuler.Plane.Zoom
