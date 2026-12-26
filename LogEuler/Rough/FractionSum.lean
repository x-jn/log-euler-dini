/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A normalization for finite samples of a fractional-power profile
on a geometric grid. The supremum ranges only over finite real sums. -/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane.Rough.Pole.Fraction

variable {β q b : ℝ}

def term (β x : ℝ) : ℝ := x ^ β / (1 + x)

def samples (β q b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, term β (b * q^i)

theorem term_pos {x : ℝ} (hx : 0 < x) (β : ℝ) : 0 < term β x := by
  unfold term
  positivity

theorem samples_mono (β : ℝ) (hq : 0 < q) (hb : 0 < b) : Monotone (samples β q b) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    (fun k _ _ => (term_pos (by positivity) β).le)

theorem samples_add (β : ℝ) (q b : ℝ) (j n : ℕ) :
    samples β q b (j+n) = samples β q b j + samples β q (b*q^j) n := by
  unfold samples
  rw [Finset.sum_range_add]
  simp only [pow_add, ← mul_assoc]

private theorem rpow_pow (hq : 0 < q) (n : ℕ) (β : ℝ) :
    (q^n)^β = (q^β)^n := by
  rw [← Real.rpow_natCast_mul hq.le, mul_comm, Real.rpow_mul_natCast hq.le]

private theorem low (hβ : 0 < β) (hq : 1 < q) (hb : 0 < b)
    {j : ℕ} (hj : j = 0 ∨ b*q^j ≤ q) :
    samples β q b j ≤ q^β / (q^β-1) := by
  have hq' := zero_lt_one.trans hq
  have hr := Real.one_lt_rpow hq hβ
  rcases hj with rfl|hj
  · rw [samples, Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (zero_le_one.trans hr.le) (sub_nonneg.mpr hr.le)
  calc
    _ ≤ ∑ i ∈ Finset.range j, b^β * (q^β)^i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [term, ← rpow_pow hq', ← Real.mul_rpow hb.le (by positivity)]
      exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
    _ = ((b*q^j)^β - b^β) / (q^β-1) := by
      rw [← Finset.mul_sum, geom_sum_eq hr.ne', Real.mul_rpow hb.le (by positivity),
        rpow_pow hq', ← mul_div_assoc, mul_sub, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right
      ((sub_le_self _ (by positivity)).trans (Real.rpow_le_rpow (by positivity) hj hβ.le))
      (sub_nonneg.mpr hr.le)

private theorem high (h1 : β < 1) (hq : 1 < q) (hb : 1 ≤ b) (n : ℕ) :
    samples β q b n ≤ 1 / (1-q^(β-1)) := by
  have hq' := zero_lt_one.trans hq
  have hb' := zero_lt_one.trans_le hb
  have hr := Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr h1)
  calc
    _ ≤ ∑ i ∈ Finset.range n, (q^(β-1))^i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [term, ← rpow_pow hq']
      calc
        _ ≤ (b*q^i)^(β-1) := by
          rw [Real.rpow_sub_one (by positivity)]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_add_of_nonneg_left zero_le_one)
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity)
          (le_mul_of_one_le_left (by positivity) hb) (sub_nonpos.mpr h1.le)
    _ = (1 - (q^(β-1))^n) / (1 - q^(β-1)) := by
      rw [geom_sum_eq hr.ne, ← neg_sub 1 ((q^(β-1))^n), ← neg_sub 1 (q^(β-1)), neg_div_neg_eq]
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sub_nonneg.mpr hr.le)

private theorem straddle (hq : 1 < q) (hb : 0 < b) :
    ∃ j : ℕ, 1 ≤ b*q^j ∧ (j = 0 ∨ b*q^j ≤ q) := by
  rcases le_total 1 b with h|h
  · exact ⟨0, by simpa using h, Or.inl rfl⟩
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hb).mpr h) hq
  have hu := (le_div_iff₀ hb).mp hj
  have hl := (div_lt_iff₀ hb).mp hj'
  refine ⟨j+1, by rw [mul_comm]; exact hl.le, Or.inr ?_⟩
  rw [pow_succ, ← mul_assoc, mul_comm b]
  exact mul_le_of_le_one_left (zero_lt_one.trans hq).le hu

/-- A common upper bound for every grid origin and every length, with
one finite near-maximizer. Both tails have elementary geometric bounds. -/
theorem normalize (hβ : 0 < β) (h1 : β < 1) (hq : 1 < q) :
    ∃ K : ℝ, 0 < K ∧ (∀ b : ℝ, 0 < b → ∀ n : ℕ, samples β q b n ≤ K) ∧
      ∃ b : ℝ, 0 < b ∧ ∃ n : ℕ, K / q < samples β q b n := by
  let D : Set ℝ := {x | ∃ b : ℝ, 0 < b ∧ ∃ n : ℕ, x = samples β q b n}
  have hx : samples β q 1 1 ∈ D := ⟨1, zero_lt_one, 1, rfl⟩
  have hp : 0 < samples β q 1 1 := by
    simpa only [samples, Finset.sum_range_one, pow_zero, mul_one] using
      term_pos (by norm_num : (0:ℝ) < 1) β
  have hq' := zero_lt_one.trans hq
  have hd : BddAbove D := by
    refine ⟨q^β / (q^β-1) + 1 / (1-q^(β-1)), ?_⟩
    rintro _ ⟨b,hb,n,rfl⟩
    obtain ⟨j,hj,hj'⟩ := straddle hq hb
    refine (samples_mono β hq' hb (Nat.le_add_left n j)).trans ?_
    rw [samples_add]
    exact add_le_add (low hβ hq hb hj') (high h1 hq hj n)
  have hk : 0 < sSup D := hp.trans_le (le_csSup hd hx)
  have hlt := div_lt_self hk hq
  obtain ⟨_,⟨b,hb,n,rfl⟩,he⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨_,hx⟩) hlt
  exact ⟨sSup D, hk, fun x hx n => le_csSup hd ⟨x,hx,n,rfl⟩, b, hb, n, he⟩

end LogEuler.Plane.Rough.Pole.Fraction
