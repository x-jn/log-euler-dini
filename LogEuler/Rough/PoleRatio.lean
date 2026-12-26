/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Symbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Low-frequency decay and a uniform two-scale bound for the pole integral. -/

@[expose] public section
noncomputable section
open Real
namespace LogEuler.Plane.Rough.Pole

variable {p s R : ℝ}

private theorem shifted_log (hs : 0 ≤ s) :
    0 ≤ log (1 + s) ∧ log (1 + s) ≤ s := by
  exact ⟨log_nonneg (le_add_of_nonneg_right hs),
    by linarith [log_le_sub_one_of_pos (show 0 < 1 + s by positivity)]⟩

private theorem lower_bounds (hR : 1 ≤ R) :
    1/3 ≤ log (1 + R) ∧ 1/3 ≤ log (1 + log (1 + R)) := by
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have h3 : (1:ℝ)/3 ≤ log (3/2) := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2) using 1
    norm_num
  have h := h2.trans (log_le_log (by norm_num) (show 2 ≤ 1 + R by linarith))
  exact ⟨by linarith, h3.trans (log_le_log (by norm_num) (by linarith))⟩

/-- Taking the second logarithm preserves the additive increment bound. -/
private theorem increments (hR : 1 ≤ R) (hs : R ≤ s) :
    log (1 + 2*s) ≤ log (1 + R) + (1 + log (s/R)) ∧
    log (1 + log (1 + 2*s)) ≤ log (1 + log (1 + R)) + (1 + log (s/R)) := by
  have hR0 := zero_lt_one.trans_le hR
  have hs0 := hR0.trans_le hs
  have hu := (one_le_div hR0).mpr hs
  have he : (1 + R) * (2 * (s/R)) = 2 * (s/R) + 2*s := by
    field_simp
  have h1 := log_le_log (show 0 < 1 + 2*s by positivity)
    (show 1 + 2*s ≤ (1 + R) * (2 * (s/R)) by rw [he]; linarith)
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity)] at h1
  have h : log (1 + 2*s) ≤ log (1 + R) + (1 + log (s/R)) := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine ⟨h, ?_⟩
  have hy := (shifted_log hR0.le).1
  have hx := (shifted_log (show 0 ≤ 2*s by positivity)).1
  have hd : 0 ≤ 1 + log (s/R) := add_nonneg zero_le_one (log_nonneg hu)
  have h2 := log_le_log (show 0 < 1 + log (1 + 2*s) by positivity)
    (show 1 + log (1 + 2*s) ≤ (1 + log (1 + R)) * (1 + (1 + log (s/R))) by
      nlinarith [mul_nonneg hy hd])
  rw [log_mul (by positivity) (by positivity)] at h2
  exact h2.trans (add_le_add_right (shifted_log hd).2 _)

private theorem gain {u : ℝ} (hp : 1 < p) (hu : 1 ≤ u) :
    1 + log u ≤ 2*p * u^(1/(2*p)) := by
  have hp0 := zero_lt_one.trans hp
  have hu0 := zero_lt_one.trans_le hu
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hu0 (1/(2*p)))
  rw [log_rpow hu0] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*p by positivity)
  rw [← mul_assoc, mul_one_div_cancel (by positivity : 2*p ≠ 0), one_mul] at h'
  linarith

private theorem raise_ratio {x y u : ℝ} (hp : 1 < p) (hu : 1 ≤ u)
    (hx : 0 ≤ x) (hy : 1/3 ≤ y) (h : x ≤ y + (1 + log u)) :
    x^p ≤ (1 + 6*p)^p * √u * y^p := by
  have hp0 := zero_lt_one.trans hp
  have hu0 := zero_lt_one.trans_le hu
  have hy0 : 0 ≤ y := by linarith
  have hu1 : 1 ≤ u^(1/(2*p)) := one_le_rpow hu (by positivity)
  have hb : x ≤ (1 + 6*p) * u^(1/(2*p)) * y := by
    calc
      _ ≤ y + (1 + log u) := h
      _ ≤ u^(1/(2*p)) * y + (2*p * u^(1/(2*p))) * (3*y) :=
        add_le_add (le_mul_of_one_le_left hy0 hu1)
          ((gain hp hu).trans (le_mul_of_one_le_right (by positivity) (by linarith)))
      _ = _ := by ring
  refine (rpow_le_rpow hx hb hp0.le).trans_eq ?_
  rw [mul_rpow (by positivity) hy0, mul_rpow (by positivity) (by positivity),
    ← rpow_mul hu0.le, show 1/(2*p)*p = 1/2 by field_simp, sqrt_eq_rpow]

/-- The two exact symbols evaluated at squared-frequency parameter s.
The high-frequency constant is independent of both cutoffs. -/
theorem ratio_bounds {m : ℝ → ℝ} (hp : 1 < p) (hm : m = logPower p ∨ m = doublePower p) :
    (∀ s : ℝ, 0 < s → s ≤ 1 → m (√s) ≤ s^p) ∧
    (∀ s : ℝ, 0 < s → 0 ≤ m (√s)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s R : ℝ, 1 ≤ R → R ≤ s →
      m (√(2*s)) ≤ C * √(s/R) * m (√R) := by
  have hp0 := zero_lt_one.trans hp
  refine ⟨?_, ?_, (1 + 6*p)^p, by positivity, ?_⟩
  · intro s hs _
    have h1 := shifted_log hs.le
    rcases hm with rfl | rfl
    · rw [logPower, single, sq_sqrt hs.le]
      exact rpow_le_rpow h1.1 h1.2 hp0.le
    · rw [doublePower, single, sq_sqrt hs.le]
      have h2 := shifted_log h1.1
      exact rpow_le_rpow h2.1 (h2.2.trans h1.2) hp0.le
  · intro s hs
    have h1 := (shifted_log hs.le).1
    rcases hm with rfl | rfl
    · rw [logPower, single, sq_sqrt hs.le]
      exact rpow_nonneg h1 _
    · rw [doublePower, single, sq_sqrt hs.le]
      exact rpow_nonneg (shifted_log h1).1 _
  · intro s R hR hs
    have hR0 := zero_lt_one.trans_le hR
    have hs2 : 0 ≤ 2*s := mul_nonneg (by norm_num) (hR0.le.trans hs)
    have hu := (one_le_div hR0).mpr hs
    have h1 := (shifted_log hs2).1
    have hlow := lower_bounds hR
    have hinc := increments hR hs
    rcases hm with rfl | rfl
    · simp only [logPower, single, sq_sqrt hs2, sq_sqrt hR0.le]
      exact raise_ratio hp hu h1 hlow.1 hinc.1
    · simp only [doublePower, single, sq_sqrt hs2, sq_sqrt hR0.le]
      exact raise_ratio hp hu (shifted_log h1).1 hlow.2 hinc.2

end LogEuler.Plane.Rough.Pole
