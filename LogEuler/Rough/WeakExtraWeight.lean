/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakWeightBasic
import LogEuler.Rough.PoleRatio
import LogEuler.All.Slow
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The two-pole correction and a common square-integrable weight. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter
namespace LogEuler.Plane.Rough.Weak.Extra

variable {p D : ℝ} {m : ℝ → ℝ}

def W (k : Point) : ℝ := 1 / (Plane.sq k + 1)

theorem measurable_W : Measurable W := by unfold W Plane.sq; fun_prop

private theorem sq_bound (k : Point) : ‖k‖^2 ≤ Plane.sq k := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Plane.sq]
  rcases le_total |k.1| |k.2| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem W_nonneg (k : Point) : 0 ≤ W k := by
  have h := (sq_nonneg _).trans (sq_bound k)
  unfold W
  positivity

theorem W_square : Integrable (fun k => W k ^ 2) := by
  have hdim : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hi := integrable_one_add_norm (E := Point) (μ := volume)
    (r := ((4:ℕ):ℝ)) (by rw [hdim]; norm_num)
  refine (hi.const_mul 4).mono' (measurable_W.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with k
  have h := (sq_nonneg _).trans (sq_bound k)
  have hh : (1 + ‖k‖)^2 ≤ 2 * (Plane.sq k + 1) := by
    nlinarith only [sq_bound k, sq_nonneg (‖k‖ - 1)]
  rw [Real.norm_of_nonneg (sq_nonneg _), W, div_pow, one_pow,
    rpow_neg (by positivity), rpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀
      (by positivity) (by positivity)]
  nlinarith only [pow_le_pow_left₀ (by positivity) hh 2]

private theorem mul_le_W (p : ℝ) (k : Point) {s : ℝ} (hs : s ≤ Plane.sq k + 2) :
    s * extra p k ≤ W k := by
  have h := (sq_nonneg _).trans (sq_bound k)
  unfold extra
  split
  · rw [← mul_div_assoc, mul_one, W, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ Plane.sq k + 1 by positivity)]
  · rw [mul_zero]
    exact W_nonneg k

theorem first (p : ℝ) (k : Point) : ‖k‖ * extra p k ≤ W k :=
  mul_le_W p k (by nlinarith only [sq_bound k, sq_nonneg (‖k‖-1)])

theorem second (p : ℝ) (k : Point) : ‖k‖^2 * extra p k ≤ W k :=
  mul_le_W p k ((sq_bound k).trans (le_add_of_nonneg_right (by norm_num)))

private theorem decay (p : ℝ) (k : Point) : extra p k ≤ W k ^ 2 := by
  have h := (sq_nonneg _).trans (sq_bound k)
  unfold extra
  split
  · rw [W, div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · exact sq_nonneg _

theorem energy_decay (k : Point) (hb : W k ≤ D * Q m p k) :
    (‖k‖ * extra p k)^2 ≤ W k ^ 2 * (D * Q m p k) := by
  rw [mul_pow, pow_two (extra p k), ← mul_assoc, mul_comm (W k ^ 2)]
  exact mul_le_mul ((second p k).trans hb) (decay p k)
    (extra_nonneg p k) ((W_nonneg k).trans hb)

private theorem formula (m : ℝ → ℝ) (k : Point) (hk : 0 < Plane.sq k) :
    P m k = m (√(Plane.sq k)) / Plane.sq k := by
  rw [P, potential, ite_eq_right (sqrt_pos.mpr hk).ne', sq_sqrt hk.le]

private theorem upper (hm : good m p) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, Q m p k ≤ C := by
  have hs : Higher.Slowly m := by
    rcases hm.2 with rfl | rfl
    · exact Higher.log_slow (zero_lt_one.trans hp)
    · exact Higher.double_slow (zero_lt_one.trans hp)
  have h₁ := hs.1 1 zero_lt_one
  obtain ⟨hl, _, C, hC, hh⟩ := Pole.ratio_bounds hp hm.2
  refine ⟨2 + C * m 1, by positivity, fun k => ?_⟩
  have hq := (sq_nonneg _).trans (sq_bound k)
  have he : extra p k ≤ 1 := by
    have hd : W k ≤ 1 := (div_le_one (by positivity : 0 < Plane.sq k + 1)).mpr
      (le_add_of_nonneg_left hq)
    exact (decay p k).trans (pow_le_one₀ (W_nonneg k) hd)
  have hv : P m k ≤ 1 + C * m 1 := by
    rcases hq.eq_or_lt with hz | hz
    · rw [P, ← hz, sqrt_zero, potential, ite_eq_left rfl]
      positivity
    rw [formula m k hz]
    rcases le_total (Plane.sq k) 1 with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hC h₁.le))
      rw [div_le_one hz]
      exact (hl _ hz h).trans ((rpow_le_rpow_of_exponent_ge hz h hp.le).trans_eq (rpow_one _))
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [div_le_iff₀ hz]
    have ht := hh _ 1 le_rfl h
    rw [div_one, sqrt_one] at ht
    have hq' : √(Plane.sq k) ≤ Plane.sq k := sqrt_le_iff.mpr ⟨hq, by nlinarith⟩
    calc
      _ ≤ m (√(2 * Plane.sq k)) :=
        hs.2.1 _ _ (sqrt_pos.mpr hz) (sqrt_le_sqrt (by linarith))
      _ ≤ C * √(Plane.sq k) * m 1 := ht
      _ ≤ C * Plane.sq k * m 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hC) h₁.le
      _ = _ := by ring
  unfold Q
  linarith only [hv,he]

private theorem lower (hm : good m p) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, W k ≤ C * Q m p k := by
  have hs : Higher.Slowly m := by
    rcases hm.2 with rfl | rfl
    · exact Higher.log_slow (zero_lt_one.trans hp)
    · exact Higher.double_slow (zero_lt_one.trans hp)
  have h₁ := hs.1 1 zero_lt_one
  refine ⟨3 + (m 1)⁻¹, by positivity, fun k => ?_⟩
  have hq := (sq_nonneg _).trans (sq_bound k)
  have hn := Q_nonneg hm k
  rcases le_total (Plane.sq k) 1 with h | h
  · calc
      _ = (Plane.sq k + 2) * extra p k := by
        rw [W, extra, ite_eq_left hp]
        field_simp
      _ ≤ 3 * Q m p k :=
        mul_le_mul (by linarith) (le_add_of_nonneg_left (P_nonneg hm _))
          (extra_nonneg p k) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hn
  · have hk := zero_lt_one.trans_le h
    have htop : m 1 ≤ m (√(Plane.sq k)) :=
      hs.2.1 _ _ zero_lt_one (by simpa using sqrt_le_sqrt h)
    calc
      _ ≤ 1 / Plane.sq k := one_div_le_one_div_of_le hk (le_add_of_nonneg_right zero_le_one)
      _ ≤ (m 1)⁻¹ * P m k := by
        rw [formula m k hk, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right ((le_inv_mul_iff₀ h₁).mpr (by simpa using htop)) hq
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by norm_num))
        (le_add_of_nonneg_right (extra_nonneg p _)) (P_nonneg hm k) (by positivity)

/-- A common constant for the upper bound and the reciprocal lower
bound, including at frequency zero where the potential is set to zero. -/
theorem comparison (hm : good m p) (hp : 1 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ k, Q m p k ≤ D ∧ W k ≤ D * Q m p k := by
  obtain ⟨C,hC,hc⟩ := upper hm hp
  obtain ⟨B,_,hb⟩ := lower hm hp
  exact ⟨max C B, hC.trans_le (le_max_left _ _), fun k =>
    ⟨(hc k).trans (le_max_left _ _), (hb k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q_nonneg hm k))⟩⟩

end LogEuler.Plane.Rough.Weak.Extra
