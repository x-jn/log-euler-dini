/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ModBasic


/-! A dyadic sum giving the borderline two-logarithm Osgood modulus.
The threshold index is bounded by twice the natural logarithm of the
reciprocal displacement, rounded up. -/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal
namespace LogEuler.Plane.Rough

def clippedWeight (p D : ℝ) (j : ℕ) : ℝ := min D ((1/2)^j) * wt p j

variable {p D : ℝ}

private theorem wt_le_log (hu : p ≤ 1) (j : ℕ) :
    wt p j ≤ log (exp 1 + j) := by
  simpa only [wt, rpow_one] using
    rpow_le_rpow_of_exponent_le (log_weight_ge_one (Nat.cast_nonneg j)) hu

private theorem log_shift (j N : ℕ) :
    log (exp 1 + ((j+N : ℕ) : ℝ)) ≤
      2 * (3/2)^j * log (exp 1 + N) := by
  have h := log_weight_ge_one (Nat.cast_nonneg N)
  have ha := one_le_exp (show (0:ℝ) ≤ 1 by norm_num)
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hn := Nat.cast_nonneg (α := ℝ) N
  have hh : exp 1 + ((j+N : ℕ):ℝ) ≤ (exp 1 + N) * (1 + j) := by
    rw [Nat.cast_add]
    nlinarith [mul_le_mul_of_nonneg_right ha hj]
  have hl := log_le_log (show 0 < exp 1 + ((j+N : ℕ):ℝ) by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at hl
  have hc : 1 + (j:ℝ) ≤ 2*(3/2)^j := by
    have hc' := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2 by norm_num) j
    rw [show (1:ℝ)+1/2 = 3/2 by norm_num] at hc'
    linarith
  calc
    _ ≤ (1 + j) * log (exp 1 + N) := by
      linarith only [hl,log_le_sub_one_of_pos (show 0 < 1 + (j:ℝ) by positivity),
        mul_le_mul_of_nonneg_left h hj]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (zero_le_one.trans h)

private theorem clip_series (hu : p ≤ 1) (hd : 0 < D) {N : ℕ}
    (hN : (1/2:ℝ)^N ≤ D) :
    Summable (clippedWeight p D) ∧
      (∑' j, clippedWeight p D j) ≤ ((N:ℝ)+8) * D * log (exp 1 + N) := by
  have hL := log_weight_ge_one (Nat.cast_nonneg N)
  have hL' := zero_le_one.trans hL
  have head : ∑ j ∈ Finset.range N, clippedWeight p D j ≤
      (N:ℝ) * (D * log (exp 1 + N)) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, D * log (exp 1 + N) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : exp 1 + (j:ℝ) ≤ exp 1 + N :=
          add_le_add le_rfl (Nat.cast_le.mpr (Finset.mem_range.mp hj).le)
        exact mul_le_mul (min_le_left _ _)
          ((wt_le_log hu j).trans (log_le_log (by positivity) hj')) (wt_pos p j).le hd.le
      _ = _ := by simp
  have tail (j : ℕ) : clippedWeight p D (j+N) ≤
      2 * D * log (exp 1 + N) * (3/4)^j := by
    calc
      _ ≤ (1/2:ℝ)^(j+N) * (2 * (3/2)^j * log (exp 1 + N)) :=
        mul_le_mul (min_le_right _ _) ((wt_le_log hu _).trans (log_shift j N))
          (wt_pos _ _).le (by positivity)
      _ ≤ ((1/2:ℝ)^j * D) * (2 * (3/2)^j * log (exp 1 + N)) := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity))
          (by positivity)
      _ = _ := by
        rw [show (3/4:ℝ) = (1/2)*(3/2) by norm_num,mul_pow]
        ring
  have ht := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 3/4 by norm_num)
    (by norm_num)).mul_left (2 * D * log (exp 1+N))
  have hi : Summable (fun j => clippedWeight p D (j+N)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg
      (le_min hd.le (by positivity)) (wt_pos _ _).le) tail ht
  have hs := (summable_nat_add_iff N).mp hi
  refine ⟨hs,?_⟩
  rw [← hs.sum_add_tsum_nat_add N]
  refine (add_le_add head (hi.tsum_le_tsum tail ht)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

theorem clipped_sum (hu : p ≤ 1) (hd : 0 < D) (hD : D ≤ 1) :
    Summable (clippedWeight p D) ∧
    (∑' j, clippedWeight p D j) ≤
      30 * D * (1 + log (1/D)) * log (exp 1 + log (1/D)) := by
  let L := log (1/D)
  have hl : 0 ≤ L := log_nonneg ((one_le_div hd).mpr hD)
  let N := ⌈2*L⌉₊
  have hN : (1/2:ℝ)^N ≤ D := by
    have h₂ : (1/2:ℝ) ≤ log 2 := by
      convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
      norm_num
    have hk : 1/D ≤ (2:ℝ)^N := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
      change L ≤ _
      have hn : 2 * L ≤ N := Nat.le_ceil _
      linarith only [hn,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) N)]
    rw [div_pow,one_pow,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hd).mp hk
  obtain ⟨hs,he⟩ := clip_series hu hd hN
  refine ⟨hs, he.trans ?_⟩
  have hn : (N:ℝ) < 2*L+1 := Nat.ceil_lt_add_one (by positivity)
  have he₁ : (N:ℝ) + 8 ≤ 10 * (1 + L) := by linarith
  have he₂ : log (exp 1 + N) ≤ 3 * log (exp 1 + L) := by
    have hh : exp 1 + (N:ℝ) ≤ 3 * (exp 1 + L) := by
      linarith [add_one_le_exp 1]
    have h' := log_le_log (show 0 < exp 1 + (N:ℝ) by positivity) hh
    rw [log_mul (by norm_num) (by positivity)] at h'
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num),log_weight_ge_one hl]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he₁ hd.le) he₂
    (zero_le_one.trans (log_weight_ge_one (Nat.cast_nonneg N))) (by positivity)).trans_eq ?_
  unfold L
  ring

theorem clipped_one (hu : p ≤ 1) :
    Summable (clippedWeight p 1) ∧ (∑' j, clippedWeight p 1 j) ≤ 30 := by
  simpa using clipped_sum hu zero_lt_one le_rfl

end LogEuler.Plane.Rough
