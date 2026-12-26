/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PoleBasic
public import LogEuler.Rough.FractionSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive rational minorants of a fractional power with prescribed
relative accuracy on a compact interval of the positive axis. -/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane.Rough.Pole

namespace Fraction

variable {β q K c x l u b : ℝ}

/-- Poles on one geometric grid. The weights use the same normalization
for every observation point. -/
def grid (β q K c : ℝ) (n : ℕ) : List (ℝ × ℝ) :=
  (List.range n).map fun i => ((c*q^i)^β / K, c*q^i)

theorem grid_positive (β : ℝ) (hq : 0 < q) (hK : 0 < K) (hc : 0 < c) (n : ℕ) :
    positive (grid β q K c n) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  dsimp
  constructor <;> positivity

private theorem atom (β : ℝ) (hK : 0 < K) {t : ℝ} (ht : 0 < t) (hx : 0 < x) :
    t^β / K * sa t x = x^β / K * term β (t/x) := by
  rw [sa, term, Real.div_rpow ht.le hx.le]
  have hx' := Real.rpow_pos_of_pos hx β
  field_simp

theorem grid_eval (β : ℝ) (hq : 0 < q) (hK : 0 < K) (hc : 0 < c)
    (hx : 0 < x) (n : ℕ) :
    measureSum (grid β q K c n) x = x^β / K * samples β q (c/x) n := by
  induction n with
  | zero => simp [grid, samples]
  | succ n ih =>
    have he : grid β q K c (n+1) = grid β q K c n ++ [((c*q^n)^β / K, c*q^n)] := by
      simp only [grid, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [he, measureSum_append, ih, measureSum_cons, measureSum_nil, add_zero]
    dsimp only
    rw [atom β hK (by positivity) hx]
    simp only [samples, Finset.sum_range_succ, mul_add,
      show c/x*q^n = c*q^n/x by ring]

private theorem samples_shift (β : ℝ) (hq : 0 < q) (hl : 0 < l) (hb : 0 < b)
    {j N : ℕ} (hj : j ≤ N) (n : ℕ) :
    samples β q b n ≤ samples β q (l*b/(l*q^j)) (N+n) := by
  have hc : 0 < l*b/(l*q^j) := by positivity
  refine le_trans ?_ (samples_mono β hq hc (Nat.add_le_add_right hj n))
  rw [samples_add, show l*b/(l*q^j)*q^j = b by field_simp]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun i _ => (term_pos (by positivity) β).le)

private theorem at_node (hq : 0 < q) (hK : 0 < K) (hl : 0 < l) (hb : 0 < b)
    {j N n : ℕ} (hj : j ≤ N) (hn : K / q < samples β q b n) :
    (l*q^j)^β ≤ q * measureSum (grid β q K (l*b) (N+n)) (l*q^j) := by
  have hh := hn.le.trans (samples_shift β hq hl hb hj n)
  rw [grid_eval β hq hK (by positivity) (by positivity)]
  calc
    _ = q * ((l*q^j)^β / K * (K/q)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh (by positivity)) hq.le

/-- The lower estimate at a smaller node propagates over the whole
adjacent cell by monotonicity. No one-sided endpoint is omitted. -/
theorem window (hβ : 0 < β) (h1 : β < 1) (hq : 1 < q) (hK : 0 < K)
    (hl : 0 < l) (hb : 0 < b) {N n : ℕ} (hN : u/l < q^(N+1))
    (hn : K / q < samples β q b n) (hx : x ∈ Icc l u) :
    x^β ≤ q^2 * measureSum (grid β q K (l*b) (N+n)) x := by
  have hq' := zero_lt_one.trans hq
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hl).mpr hx.1) hq
  have hjN : j ≤ N := by
    by_contra! h
    exact hN.not_ge ((pow_le_pow_right₀ hq.le (Nat.succ_le_of_lt h)).trans
      (hj.trans (div_le_div_of_nonneg_right hx.2 hl.le)))
  have hx₀ : l*q^j ≤ x := by rw [mul_comm]; exact (le_div_iff₀ hl).mp hj
  have hx₁ : x ≤ q*(l*q^j) :=
    ((div_lt_iff₀ hl).mp hj').le.trans_eq (by rw [pow_succ]; ring)
  have hp := grid_positive β hq' hK (mul_pos hl hb) (N+n)
  have hd := (at_node hq' hK hl hb hjN hn).trans (mul_le_mul_of_nonneg_left
    (hp.mono (by positivity) hx₀) hq'.le)
  calc
    _ ≤ (q*(l*q^j))^β := Real.rpow_le_rpow (hl.le.trans hx.1) hx₁ hβ.le
    _ ≤ q * (l*q^j)^β := by
      rw [Real.mul_rpow hq'.le (by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le hq.le h1.le).trans_eq (Real.rpow_one q))
        (by positivity)
    _ ≤ _ := by rw [pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_left hd hq'.le

end Fraction

open Fraction

/-- Every strictly fractional positive power admits positive finite rational
minorants. The construction has no integral or infinite-series premise. -/
theorem approx_power {β : ℝ} (hβ : 0 < β) (h1 : β < 1) : Approx (fun z => z ^ β) := by
  intro l u Q hl hlu hQ
  let q := √Q
  have he : q^2 = Q := Real.sq_sqrt (zero_le_one.trans hQ.le)
  have hq : 1 < q := by
    have hn : 0 ≤ q := Real.sqrt_nonneg _
    nlinarith only [he,hQ,hn]
  have hq' := zero_lt_one.trans hq
  obtain ⟨K,hK,hmax,b,hb,n,hn⟩ := normalize hβ h1 hq
  obtain ⟨N,_,hN⟩ := exists_nat_pow_near ((one_le_div hl).mpr hlu) hq
  refine ⟨grid β q K (l*b) (N+n), grid_positive β hq' hK (by positivity) _, ?_, ?_⟩
  · intro z hz
    rw [grid_eval β hq' hK (by positivity) hz]
    exact (mul_le_mul_of_nonneg_left (hmax (l*b/z) (by positivity) (N+n))
      (by positivity : 0 ≤ z^β/K)).trans_eq (div_mul_cancel₀ _ hK.ne')
  · intro z hz
    exact (window hβ h1 hq hK hl hb hN hn hz).trans_eq (by rw [he])

end LogEuler.Plane.Rough.Pole
