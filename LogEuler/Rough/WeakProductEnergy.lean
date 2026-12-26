/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm

/-! Pointwise comparisons of Fourier multipliers on the support of a spectrum. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace LogEuler.Plane.Rough.Weak

variable {f : Spec} {l u C a b : ℝ} {w v q : Point → ℝ}

theorem L2.finite_band (hf : L2 f) (hf' : band l u f) (hw : Measurable w)
    (hC : ∀ k, Plane.sq k ∈ Icc l u → |w k| ≤ C) : finite w f := by
  refine (hf.2.const_mul C).mono' ((hw.mul (hf.1.norm.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards with k
  by_cases h : f k = 0
  · simp [h]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖f k‖)]
    exact mul_le_mul_of_nonneg_right (hC k (hf' k h)) (sq_nonneg _)

theorem energy_nonneg_band (hf' : band l u f)
    (hw : ∀ k, Plane.sq k ∈ Icc l u → 0 ≤ w k) : 0 ≤ energy w f := by
  apply integral_nonneg
  intro k
  by_cases h : f k = 0
  · simp [h]
  · exact mul_nonneg (hw k (hf' k h)) (sq_nonneg _)

theorem energy_le_band (hf' : band l u f) (hw : finite w f) (hv : finite v f)
    (hle : ∀ k, Plane.sq k ∈ Icc l u → a * w k ≤ b * v k) :
    a * energy w f ≤ b * energy v f := by
  unfold energy
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono (hw.const_mul a) (hv.const_mul b)
  intro k
  by_cases h : f k = 0
  · simp [h]
  · simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle k (hf' k h)) (sq_nonneg _)

theorem energy_mul_le_band (hf' : band l u f) (hw : finite w (mul q f)) (hv : finite v f)
    (hle : ∀ k, Plane.sq k ∈ Icc l u → a * w k * q k ^ 2 ≤ b * v k) :
    a * energy w (mul q f) ≤ b * energy v f := by
  unfold energy
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono (hw.const_mul a) (hv.const_mul b)
  intro k
  by_cases h : f k = 0
  · simp [mul,h]
  · simp only [mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle k (hf' k h)) (sq_nonneg _)

end LogEuler.Plane.Rough.Weak
