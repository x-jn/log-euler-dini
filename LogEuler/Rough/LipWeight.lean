/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm

/-! Dyadic bounds for the exact double logarithm in the squared frequency variable. -/
@[expose] public section
noncomputable section
open Real
namespace LogEuler.Plane.Rough

theorem dyadic_weight {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (j : ℕ) :
    doublePower p (Real.sqrt (4^j)) ≤ 4 * wt p j := by
  have hj : 1 ≤ (4 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hl := log_nonneg (show 1 ≤ 1 + (4 : ℝ)^j by linarith)
  have hw : 1 ≤ log (exp 1 + (j : ℝ)) := by
    simpa only [log_exp] using log_le_log (exp_pos 1)
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) j))
  have h4 : log 4 ≤ 3 := by
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have hi : 1 + log (1 + (4 : ℝ)^j) ≤ 4 * (exp 1 + (j : ℝ)) := by
    have h := log_le_log (show 0 < 1 + (4 : ℝ)^j by positivity)
      (show 1 + (4 : ℝ)^j ≤ 2 * 4^j by linarith)
    rw [log_mul (by norm_num) (by positivity), log_pow] at h
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) j),
      one_le_exp (show (0 : ℝ) ≤ 1 by norm_num), Nat.cast_nonneg (α := ℝ) j]
  have hb := log_le_log (show 0 < 1 + log (1 + (4 : ℝ)^j) by positivity) hi
  rw [log_mul (by norm_num) (by positivity)] at hb
  have he := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) hu
  rw [rpow_one] at he
  rw [doublePower, single, sq_sqrt (by positivity), wt]
  calc
    _ ≤ (4 * log (exp 1 + (j : ℝ))) ^ p :=
      rpow_le_rpow (log_nonneg (le_add_of_nonneg_right hl)) (by linarith) hp
    _ ≤ _ := by
      rw [mul_rpow (by norm_num) (zero_le_one.trans hw)]
      exact mul_le_mul_of_nonneg_right he (rpow_nonneg (zero_le_one.trans hw) _)

theorem dyadic_low {p : ℝ} (hp : 0 ≤ p) (j : ℕ) :
    doublePower p (Real.sqrt ((4^j)⁻¹)) ≤ 1 := by
  have hj : ((4 : ℝ)^j)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have hl := log_nonneg (show 1 ≤ 1 + ((4 : ℝ)^j)⁻¹ by
    exact le_add_of_nonneg_right (by positivity))
  rw [doublePower, single, sq_sqrt (by positivity)]
  refine rpow_le_one (log_nonneg (le_add_of_nonneg_right hl)) ?_ hp
  linarith [log_le_sub_one_of_pos (show 0 < 1 + ((4 : ℝ)^j)⁻¹ by positivity),
    log_le_sub_one_of_pos (show 0 < 1 + log (1 + ((4 : ℝ)^j)⁻¹) by positivity)]

end LogEuler.Plane.Rough
