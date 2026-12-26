/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A dyadic counting bound for the squared double-logarithmic multiplier. -/

@[expose] public section
noncomputable section
open Real
namespace LogEuler.Plane.Rough

/-- The product norm is the maximum norm, while the symbol uses the Euclidean radius. -/
private theorem log_ball (k : Point) (N : ℕ) (h : ‖k‖ ≤ (2 : ℝ)^N) :
    1 + log (1 + sq k) ≤ 3 + 2 * (N : ℝ) := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hx := pow_le_pow_left₀ (abs_nonneg k.1) ((le_max_left _ _).trans h) 2
  have hy := pow_le_pow_left₀ (abs_nonneg k.2) ((le_max_right _ _).trans h) 2
  rw [sq_abs] at hx hy
  have h1 : (1 : ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have hs : 1 + sq k ≤ 3 * ((2 : ℝ)^N)^2 := by
    unfold sq
    nlinarith
  have hlog := log_le_log (show 0 < 1 + sq k by unfold sq; positivity) hs
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at hlog
  push_cast at hlog
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num))
    (Nat.cast_nonneg (α := ℝ) N)
  linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]

/-- The first logarithm costs at most a constant per completed dyadic scale. -/
theorem log_count (k : Point) (N : ℕ) (h : ‖k‖ ≤ (2 : ℝ)^N) :
    1 + log (1 + sq k) ≤ 5 * (1 + ∑ j ∈ Finset.range N,
      if 2 * (2 : ℝ)^j ≤ ‖k‖ then (1 : ℝ) else 0) := by
  induction N with
  | zero =>
    have hb := log_ball k 0 h
    norm_num at hb ⊢
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : 0 ≤ (if 2 * (2 : ℝ)^n ≤ ‖k‖ then (1 : ℝ) else 0) := by
      split <;> norm_num
    by_cases hlo : ‖k‖ ≤ (2 : ℝ)^n
    · linarith [ih hlo]
    · have hfull : (∑ j ∈ Finset.range n,
          if 2 * (2 : ℝ)^j ≤ ‖k‖ then (1 : ℝ) else 0) = (n : ℝ) := by
        calc
          _ = ∑ _j ∈ Finset.range n, (1 : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            apply ite_eq_left
            rw [mul_comm, ← pow_succ]
            exact (pow_le_pow_right₀ (by norm_num)
              (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans (lt_of_not_ge hlo).le
          _ = (n : ℝ) := by simp
      rw [hfull]
      have hb := log_ball k (n + 1) h
      push_cast at hb
      linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Each squared double-logarithmic symbol of exponent in [0,1] is controlled by
one plus the number of completed dyadic scales, uniformly in the outer cutoff. -/
theorem double_count {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Point, ∀ N : ℕ, ‖k‖ ≤ (2 : ℝ)^N →
      (doublePower p (√(sq k)))^2 ≤ C * (1 + ∑ j ∈ Finset.range N,
        if 2 * (2 : ℝ)^j ≤ ‖k‖ then (1 : ℝ) else 0) := by
  refine ⟨20, by norm_num, fun k N h => ?_⟩
  have hs : 0 ≤ sq k := by unfold sq; positivity
  rw [doublePower, single, Real.sq_sqrt hs]
  let t := 1 + log (1 + sq k)
  have ht : 1 ≤ t := le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_right hs))
  have ht0 := zero_lt_one.trans_le ht
  have hA : 1 ≤ 2 * √t := by
    have hsqrt := sqrt_le_sqrt ht
    rw [sqrt_one] at hsqrt
    linarith
  have hB : log t ≤ 2 * √t := by
    have hl := log_le_sub_one_of_pos (Real.sqrt_pos.2 ht0)
    rw [log_sqrt ht0.le] at hl
    linarith
  have hpow : log t ^ p ≤ 2 * √t := by
    calc
      _ ≤ (2 * √t) ^ p := rpow_le_rpow (log_nonneg ht) hB hp
      _ ≤ (2 * √t) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hA hu
      _ = 2 * √t := rpow_one _
  calc
    _ ≤ (2 * √t)^2 := pow_le_pow_left₀ (rpow_nonneg (log_nonneg ht) p) hpow 2
    _ = 4 * t := by rw [mul_pow, Real.sq_sqrt ht0.le]; norm_num
    _ ≤ _ := by
      unfold t
      linarith [log_count k N h]

end LogEuler.Plane.Rough
