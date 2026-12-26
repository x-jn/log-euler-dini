/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
import LogEuler.Differentiation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Pointwise estimates for the comparison energies, including the Euler endpoint. -/

@[expose] public section
noncomputable section
open Real MeasureTheory
namespace LogEuler.Plane.Rough.Weak

variable {m : ℝ → ℝ} {p : ℝ} {w : Field}

private theorem square_bounds (k : Point) :
    ‖k‖^2 ≤ sq k ∧ sq k ≤ 2 * ‖k‖^2 := by
  constructor
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
    rcases le_total |k.1| |k.2| with h | h
    · rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [sq, two_mul]
    exact add_le_add
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le k))
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le k))

private theorem square_pos {k : Point} (hk : k ≠ 0) : 0 < sq k :=
  (sq_pos_of_pos (norm_pos_iff.mpr hk)).trans_le (square_bounds k).1

theorem P_measurable (hm : good m p) : Measurable (P m) := by
  have H : SymbolBound m := by
    rcases hm with ⟨hp,rfl|rfl⟩
    · exact SymbolBound.logPower_bound hp
    · exact SymbolBound.doublePower_bound hp
  have h : Measurable (fun k : Point => √(sq k)) := by unfold sq; fun_prop
  unfold P potential
  exact Measurable.ite (measurableSet_eq_fun h measurable_const)
    measurable_const ((H.1.comp h).div (h.pow_const 2))

theorem extra_measurable (p : ℝ) : Measurable (extra p) := by
  unfold extra sq
  split_ifs <;> fun_prop

theorem Q_measurable (hm : good m p) : Measurable (Q m p) :=
  (P_measurable hm).add (extra_measurable p)

theorem P_pos (hm : good m p) {k : Point} (hk : k ≠ 0) : 0 < P m k := by
  have hs := square_pos hk
  have hl := log_pos (show 1 < 1 + sq k by linarith)
  rw [P, potential, ite_eq_right (sqrt_pos.mpr hs).ne', sq_sqrt hs.le]
  refine div_pos ?_ hs
  rcases hm with ⟨hp,rfl|rfl⟩
  · rw [logPower, single, sq_sqrt hs.le]
    exact rpow_pos_of_pos hl _
  · rw [doublePower, single, sq_sqrt hs.le]
    exact rpow_pos_of_pos (log_pos (by linarith)) _

theorem P_nonneg (hm : good m p) (k : Point) : 0 ≤ P m k := by
  by_cases hk : k = 0
  · simp [hk, P, potential, sq]
  exact (P_pos hm hk).le

theorem extra_nonneg (p : ℝ) (k : Point) : 0 ≤ extra p k := by
  unfold extra sq
  split <;> positivity

theorem Q_nonneg (hm : good m p) (k : Point) : 0 ≤ Q m p k :=
  add_nonneg (P_nonneg hm k) (extra_nonneg p k)

theorem Q_pos (hm : good m p) {k : Point} (hk : k ≠ 0) : 0 < Q m p k :=
  add_pos_of_pos_of_nonneg (P_pos hm hk) (extra_nonneg p k)

theorem weight_nonneg (hm : good m p) (hw : w = P m ∨ w = Q m p) (k : Point) :
    0 ≤ w k := by
  rcases hw with rfl|rfl
  · exact P_nonneg hm k
  · exact Q_nonneg hm k

theorem weight_measurable (hm : good m p) (hw : w = P m ∨ w = Q m p) :
    Measurable w := by
  rcases hw with rfl|rfl
  · exact P_measurable hm
  · exact Q_measurable hm

private theorem P_square (hm : good m p) (k : Point) :
    ‖k‖^2 * P m k ≤ log (1 + sq k)^p := by
  have hs := (sq_nonneg _).trans (square_bounds k).1
  have hl := log_nonneg (le_add_of_nonneg_right (a := (1:ℝ)) hs)
  by_cases hk : k = 0
  · rw [show ‖k‖ = 0 from norm_eq_zero.mpr hk, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact rpow_nonneg hl _
  have hs' := square_pos hk
  refine (mul_le_mul_of_nonneg_right (square_bounds k).1 (P_nonneg hm k)).trans ?_
  rw [P, potential, ite_eq_right (sqrt_pos.mpr hs').ne', sq_sqrt hs,
    mul_div_cancel₀ _ hs'.ne']
  rcases hm with ⟨hp,rfl|rfl⟩
  · rw [logPower, single, sq_sqrt hs]
  · rw [doublePower, single, sq_sqrt hs]
    apply rpow_le_rpow (log_nonneg (le_add_of_nonneg_right hl)) _ hp
    simpa only [add_sub_cancel_left] using
      log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hl)

private theorem extra_square (p : ℝ) (k : Point) :
    ‖k‖^2 * extra p k ≤ min (‖k‖^2) 1 := by
  have h : (1 + ‖k‖^2) * extra p k ≤ 1 := by
    have hs := (sq_nonneg _).trans (square_bounds k).1
    unfold extra
    split
    · rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
      nlinarith [(square_bounds k).1]
    · simp
  have hn := extra_nonneg p k
  have hn' := mul_nonneg (sq_nonneg ‖k‖) hn
  exact le_min (mul_le_of_le_one_right (sq_nonneg _) (by linarith)) (by linarith)

private theorem weight_square (hm : good m p) (hw : w = P m ∨ w = Q m p) (k : Point) :
    ‖k‖^2 * w k ≤ log (1 + sq k)^p + min (‖k‖^2) 1 := by
  have h : w k ≤ P m k + extra p k := by
    rcases hw with rfl|rfl
    · exact le_add_of_nonneg_right (extra_nonneg p k)
    · exact le_rfl
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (P_square hm k) (extra_square p k)

/-- At small frequencies any exponent between zero and min(p,1) can be kept. -/
theorem weight_square_low (hm : good m p) (hw : w = P m ∨ w = Q m p)
    {b : ℝ} (hb : 0 ≤ b) (hp : b ≤ p) (hb1 : b ≤ 1) (k : Point) (hk : ‖k‖ ≤ 1) :
    ‖k‖^2 * w k ≤ ((2 : ℝ)^p + 1) * ‖k‖^b := by
  have hs := (sq_nonneg _).trans (square_bounds k).1
  have hl : log (1 + sq k) ≤ sq k := by
    simpa only [add_sub_cancel_left] using
      log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hs)
  refine (weight_square hm hw k).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add ?_ ((min_le_left _ _).trans ?_)
  · refine (rpow_le_rpow (log_nonneg (le_add_of_nonneg_right hs))
      (hl.trans (square_bounds k).2) hm.1).trans ?_
    rw [mul_rpow (by norm_num) (sq_nonneg _), ← rpow_natCast ‖k‖ 2, ← rpow_mul (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hk hb (by push_cast; linarith))
      (by positivity)
  · rw [← rpow_natCast ‖k‖ 2]
    exact rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hk hb (by push_cast; linarith)

private theorem log_growth (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → log x ^ p ≤ C * x^(1/16:ℝ) := by
  let a := 1 / (16 * (p + 1))
  have ha : 0 < a := by unfold a; positivity
  have hap : a * p ≤ 1/16 := by
    unfold a
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨(1/a)^p, by positivity, fun x hx => ?_⟩
  have hx0 := zero_le_one.trans hx
  refine (rpow_le_rpow (log_nonneg hx) (log_le_rpow_div hx0 ha) hp).trans ?_
  rw [show x^a / a = (1/a) * x^a by ring, mul_rpow (by positivity) (by positivity),
    ← rpow_mul hx0]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx hap) (by positivity)

/-- The same majorant controls either energy weight up to and including the unit sphere. -/
theorem good.weight_decay (hm : good m p) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Field, (w = P m ∨ w = Q m p) →
      ∀ k : Point, 1 ≤ ‖k‖ → ‖k‖ * w k ≤ C * (1 + ‖k‖)^(-(3/4):ℝ) := by
  obtain ⟨C,hC,hlog⟩ := log_growth hm.1
  refine ⟨2 * (C + 1), by positivity, fun w hw k hk => ?_⟩
  have ht := zero_lt_one.trans_le hk
  have hs := (sq_nonneg _).trans (square_bounds k).1
  have hx : 1 + sq k ≤ (1 + ‖k‖)^4 := by
    nlinarith [(square_bounds k).2, pow_nonneg ht.le 3, sq_nonneg (‖k‖^2)]
  have hy : (1 + sq k)^(1/16:ℝ) ≤ (1 + ‖k‖)^(1/4:ℝ) := by
    refine (rpow_le_rpow (by positivity) hx (by norm_num : (0:ℝ) ≤ 1/16)).trans_eq ?_
    rw [← rpow_natCast (1 + ‖k‖) 4, ← rpow_mul (by positivity)]
    norm_num
  have hh : ‖k‖^2 * w k ≤ (C + 1) * (1 + ‖k‖)^(1/4:ℝ) := by
    refine (weight_square hm hw k).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add ((hlog _ (le_add_of_nonneg_right hs)).trans
      (mul_le_mul_of_nonneg_left hy hC.le))
      ((min_le_right _ _).trans (one_le_rpow (by linarith) (by norm_num)))
  rw [show (-(3/4):ℝ) = 1/4 - 1 by norm_num, rpow_sub_one (by positivity),
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖k‖ * w k * (2 * ‖k‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht.le (weight_nonneg hm hw k))
    _ = 2 * (‖k‖^2 * w k) := by ring
    _ ≤ _ := by linarith only [hh]

theorem weight_bounds (hm : good m p) (hw : w = P m ∨ w = Q m p) :
    ∃ C : ℝ, 0 < C ∧ (∀ k : Point, ‖k‖ ≤ 1 → ‖k‖^2 * w k ≤ C) ∧
      (∀ k : Point, 1 ≤ ‖k‖ → w k ≤ C) ∧ ∀ k : Point, 1 ≤ ‖k‖ → ‖k‖ * w k ≤ C := by
  obtain ⟨C,hC,hd⟩ := hm.weight_decay
  have h (k : Point) (hk : 1 ≤ ‖k‖) : ‖k‖ * w k ≤ C :=
    (hd w hw k hk).trans (mul_le_of_le_one_right hC.le
      (rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)))
  refine ⟨(2:ℝ)^p + 1 + C, by positivity, ?_, ?_, ?_⟩
  · intro k hk
    have hh := weight_square_low hm hw le_rfl hm.1 zero_le_one k hk
    rw [rpow_zero, mul_one] at hh
    exact hh.trans (le_add_of_nonneg_right hC.le)
  · intro k hk
    exact ((le_mul_of_one_le_left (weight_nonneg hm hw k) hk).trans
      (h k hk)).trans (le_add_of_nonneg_left (by positivity))
  · exact fun k hk => (h k hk).trans (le_add_of_nonneg_left (by positivity))

end LogEuler.Plane.Rough.Weak
