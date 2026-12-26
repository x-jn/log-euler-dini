/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ParseFourier
public import LogEuler.Zoom.FrequencyEnergy
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Frequency amplitudes for the individual entries of the velocity Hessian.
The drift singularity cancels when taking the two derivatives. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open scoped ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {f : Field} {u : Point → Point} {a b : Point}
  {p : Point →L[ℝ] ℝ}

private def amplitude (m : ℝ → ℝ) (f : Field) (a b : Point)
    (p : Point →L[ℝ] ℝ) (k : Point) : ℂ :=
  let c := dot k a * dot k b * p (drift m k)
  ⟨(transform f k).2 * c, (transform f k).1 * c⟩

private theorem amplitude_measurable (hm : SymbolBound m) (hf : Rapid f) :
    Measurable (amplitude m f a b p) := by
  have h : Measurable (fun k : Point => √(k.1 ^ 2 + k.2 ^ 2)) := by fun_prop
  have hv : Measurable (fun k : Point => potential m (√(k.1 ^ 2 + k.2 ^ 2))) := by
    unfold potential
    exact Measurable.ite (measurableSet_eq_fun h measurable_const)
      measurable_const ((hm.1.comp h).div (by fun_prop))
  have hd : Measurable (drift m) := hv.smul (measurable_snd.neg.prodMk measurable_fst)
  have hc : Measurable (fun k => dot k a * dot k b * p (drift m k)) := by
    unfold dot
    fun_prop
  have ht := hf.continuous_transform.measurable
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    ((ht.snd.mul hc).prodMk (ht.fst.mul hc))

private theorem square_nn (k : Point) : 0 ≤ sq k := by unfold sq; positivity

private theorem square_le (k : Point) : sq k ≤ 2 * ‖k‖^2 := by
  have hx : k.1^2 ≤ ‖k‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le k)
  have hy : k.2^2 ≤ ‖k‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le k)
  rw [sq,two_mul]
  exact add_le_add hx hy

private theorem drift_square (m : ℝ → ℝ) (k : Point) :
    sq k ^ 2 * sq (drift m k) = sq k * (m (√(sq k)))^2 := by
  rcases (square_nn k).eq_or_lt with hk | hk
  · rw [← hk]; ring
  have he (c : ℝ) : sq (c • (-k.2,k.1)) = c^2 * sq k := by
    simp only [sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  change sq k ^ 2 * sq (potential m (√(sq k)) • (-k.2,k.1)) = _
  rw [he, potential, ite_eq_right (sqrt_pos.mpr hk).ne', sq_sqrt hk.le]
  field_simp

private theorem amplitude_le (m : ℝ → ℝ) (f : Field)
    (ha : ∀ k, dot k a ^ 2 ≤ sq k) (hb : ∀ k, dot k b ^ 2 ≤ sq k)
    (hp : ∀ z, p z ^ 2 ≤ sq z) (k : Point) :
    ‖amplitude m f a b p k‖^2 ≤ sq k * (m (√(sq k)))^2 * sq (transform f k) := by
  have hk := square_nn k
  rw [← drift_square]
  calc
    _ = (dot k a ^ 2 * dot k b ^ 2 * p (drift m k) ^ 2) * sq (transform f k) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp only [amplitude,sq]
      ring
    _ ≤ _ := by
      rw [pow_two (sq k)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul (ha k) (hb k) (sq_nonneg _) hk) (hp _) (sq_nonneg _)
          (mul_nonneg hk hk)) (square_nn _)

private theorem amplitude_l1 (hm : SymbolBound m) (hf : Rapid f)
    (ha : ∀ k, dot k a ^ 2 ≤ sq k) (hb : ∀ k, dot k b ^ 2 ≤ sq k)
    (hp : ∀ z, p z ^ 2 ≤ sq z) :
    Integrable (amplitude m f a b p) := by
  obtain ⟨N,hN⟩ := hm.2
  refine ((hf.moments (4*N+1)).const_mul 2).mono'
    (amplitude_measurable hm hf).aestronglyMeasurable ?_
  filter_upwards with k
  have hk := square_nn k
  have hbase : 1+sq k ≤ (1+‖k‖)^4 := by
    nlinarith [square_le k, norm_nonneg k, pow_nonneg (norm_nonneg k) 3, sq_nonneg (‖k‖^2)]
  have hm' : (m (√(sq k)))^2 ≤ ((1+‖k‖)^(4*N))^2 := by
    have h := hN (√(sq k))
    rw [sq_sqrt hk] at h
    rw [← sq_abs, ← Real.norm_eq_abs, pow_mul (1+‖k‖)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (pow_le_pow_left₀ (by positivity) hbase _)) _
  have hk' : sq k ≤ 2*(1+‖k‖)^2 := by nlinarith [square_le k,norm_nonneg k]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (amplitude_le m f ha hb hp k).trans ?_
  calc
    _ ≤ (2*(1+‖k‖)^2) * ((1+‖k‖)^(4*N))^2 * (2 * ‖transform f k‖^2) :=
      mul_le_mul (mul_le_mul hk' hm' (sq_nonneg _) (by positivity)) (square_le _)
        (square_nn _) (by positivity)
    _ = _ := by rw [pow_succ (1+‖k‖) (4*N)]; ring

private theorem amplitude_l2 (hm : SymbolBound m) (hf : Rapid f)
    (ha : ∀ k, dot k a ^ 2 ≤ sq k) (hb : ∀ k, dot k b ^ 2 ≤ sq k)
    (hp : ∀ z, p z ^ 2 ≤ sq z) :
    Integrable (fun k => ‖amplitude m f a b p k‖^2) ∧
    (∫ k, ‖amplitude m f a b p k‖^2) ≤ Zoom.gradEnergy m f := by
  have hi := Zoom.gradFinite_symbol hm hf
  unfold Zoom.GradFinite at hi
  have hj : Integrable (fun k => ‖amplitude m f a b p k‖^2) := by
    refine hi.mono' ((amplitude_measurable hm hf).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with k
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact amplitude_le m f ha hb hp k
  exact ⟨hj, integral_mono hj hi (amplitude_le m f ha hb hp)⟩

private theorem entry_eq (hm : SymbolBound m) (hf : Rapid f) (hu : Velocity m f u)
    (ha : ∀ k, dot k a ^ 2 ≤ sq k) (hb : ∀ k, dot k b ^ 2 ≤ sq k)
    (hp : ∀ z, p z ^ 2 ≤ sq z) (x : Point) :
    p (fderiv ℝ (fderiv ℝ u) x b a) =
      ((2*π)^2)⁻¹ * RCLike.re (oscillation (amplitude m f a b p) x) := by
  let A := ContinuousLinearMap.apply ℝ Point a
  have hd := ((hu.smooth_of_bound hm hf.moments).fderiv_right
    (m := 1) (by simp)).differentiable one_ne_zero x
  have he : fderiv ℝ (fun y => fderiv ℝ u y a) x b = fderiv ℝ (fderiv ℝ u) x b a :=
    DFunLike.congr_fun (A.hasFDerivAt.comp x hd.hasFDerivAt).fderiv b
  have hi : Integrable (fun k => Complex.exp (↑(-dot k x) * Complex.I) *
      amplitude m f a b p k) := by
    refine (amplitude_l1 hm hf ha hb hp).norm.mono' ?_ ?_
    · have hc : Continuous (fun k => Complex.exp (↑(-dot k x) * Complex.I)) := by
        unfold dot
        fun_prop
      exact (hc.measurable.mul (amplitude_measurable hm hf)).aestronglyMeasurable
    · filter_upwards with k
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← he, (Zoom.velocity_direction hu hf hm a).fderiv_entry_of_bound hm
    (Zoom.rapid_direction hf a).moments, oscillation, ← integral_re hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  rw [Zoom.transform_direction hf, RCLike.re_to_complex, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  dsimp only [amplitude]
  ring

/-- Plancherel controls each scalar entry of the second spatial derivative.
Neither the velocity nor its Fourier integrand is required to be in L². -/
theorem entry_energy (hm : SymbolBound m) (hf : Rapid f) (hu : Velocity m f u)
    (ha : ∀ k, dot k a ^ 2 ≤ sq k) (hb : ∀ k, dot k b ^ 2 ≤ sq k)
    (hp : ∀ z, p z ^ 2 ≤ sq z) :
    Integrable (fun x => (p (fderiv ℝ (fderiv ℝ u) x b a))^2) ∧
    (∫ x, (p (fderiv ℝ (fderiv ℝ u) x b a))^2) ≤ ((2*π)^2)⁻¹ * Zoom.gradEnergy m f := by
  let G := amplitude m f a b p
  obtain ⟨hi₂,he⟩ := amplitude_l2 hm hf ha hb hp
  obtain ⟨hiO,hO⟩ := oscillation_norm (amplitude_l1 hm hf ha hb hp) hi₂
  let d := ((2*π)^2)⁻¹
  have hbnd (x) : (p (fderiv ℝ (fderiv ℝ u) x b a))^2 ≤ d^2 * ‖oscillation G x‖^2 := by
    rw [entry_eq hm hf hu ha hb hp, mul_pow, RCLike.re_to_complex]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hct := ((hu.smooth_of_bound hm hf.moments).fderiv_right
    (m := 1) (by simp)).continuous_fderiv one_ne_zero
  have hc : Continuous (fun x => (p (fderiv ℝ (fderiv ℝ u) x b a))^2) :=
    (p.continuous.comp ((hct.clm_apply continuous_const).clm_apply continuous_const)).pow 2
  have hI : Integrable (fun x => (p (fderiv ℝ (fderiv ℝ u) x b a))^2) := by
    refine (hiO.const_mul (d^2)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbnd x
  refine ⟨hI,(integral_mono hI (hiO.const_mul (d^2)) hbnd).trans ?_⟩
  rw [integral_const_mul, hO, ← mul_assoc, show d^2*(2*π)^2=d by unfold d; field_simp]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end LogEuler.Plane.Rough
