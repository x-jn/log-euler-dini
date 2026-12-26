/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakWeightBasic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Integrability of the velocity factors in the weak Fourier formulation. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set
namespace LogEuler.Plane.Rough.Weak

variable {m : ℝ → ℝ} {p : ℝ} {w : Field}

private theorem integrable_low {f : Field} {C a : ℝ}
    (hf : Measurable f) (hC : 0 ≤ C) (ha : a < 2)
    (h : ∀ k : Point, ‖k‖ ≤ 1 → ‖f k‖ ≤ C * ‖k‖ ^ (-a)) :
    IntegrableOn f {k : Point | ‖k‖ ≤ 1} := by
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hdim : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
  have hi : IntegrableOn (fun k : Point => C * ‖k‖ ^ (-a)) (Metric.ball 0 2) := by
    refine integrableOn_ball_of_norm_le_rpow (by rw [hdim]; norm_num)
      (C := C) (α := a) (by rw [hdim]; push_cast; exact ha) ?_ ?_
    · exact Eventually.of_forall fun k => le_of_eq (Real.norm_of_nonneg (by positivity))
    · exact (by fun_prop : Measurable (fun k : Point => C * ‖k‖ ^ (-a))).aestronglyMeasurable
  have hsub : {k : Point | ‖k‖ ≤ 1} ⊆ Metric.ball (0:Point) 2 :=
    fun k hk => mem_ball_zero_iff.mpr (lt_of_le_of_lt hk (by norm_num))
  have hm : MeasurableSet {k : Point | ‖k‖ ≤ 1} :=
    measurableSet_le measurable_norm measurable_const
  refine (hi.mono_set hsub).mono' hf.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hm] with k hk
  exact h k hk

private theorem low_majorant (hm : good m p) (hw : w = P m ∨ w = Q m p)
    {b : ℝ} (hb : 0 ≤ b) (hp : b ≤ p) (hb1 : b ≤ 1) (k : Point) (hk : ‖k‖ ≤ 1) :
    ‖k‖ * w k ≤ ((2 : ℝ)^p + 1) * ‖k‖^(b - 1) := by
  by_cases hz : k = 0
  · rw [hz, norm_zero, zero_mul]
    positivity
  have ht := norm_pos_iff.mpr hz
  rw [rpow_sub_one ht.ne', ← mul_div_assoc, le_div_iff₀ ht,
    show ‖k‖ * w k * ‖k‖ = ‖k‖^2 * w k by ring]
  exact weight_square_low hm hw hb hp hb1 k hk

theorem weight_low_one (hm : good m p) (hw : w = P m ∨ w = Q m p) :
    IntegrableOn (fun k : Point => ‖k‖ * w k) {k | ‖k‖ ≤ 1} := by
  refine integrable_low (measurable_norm.mul (weight_measurable hm hw))
    (C := (2:ℝ)^p + 1) (a := 1) (by positivity) (by norm_num) ?_
  intro k hk
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg k) (weight_nonneg hm hw k))]
  simpa only [zero_sub] using low_majorant hm hw le_rfl hm.1 zero_le_one k hk

/-- A positive logarithmic power removes the low-frequency square divergence. -/
theorem weight_low_two (hm : good m p) (hw : w = P m ∨ w = Q m p) (hp : 0 < p) :
    IntegrableOn (fun k : Point => (‖k‖ * w k)^2) {k | ‖k‖ ≤ 1} := by
  let b := min p 1
  have hb : 0 < b := lt_min hp zero_lt_one
  refine integrable_low ((measurable_norm.mul (weight_measurable hm hw)).pow_const 2)
    (C := ((2:ℝ)^p + 1)^2) (a := 2 - 2*b) (by positivity) (by linarith) ?_
  intro k hk
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hu := low_majorant hm hw hb.le (min_le_left _ _) (min_le_right _ _) k hk
  refine (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (weight_nonneg hm hw k)) hu 2).trans_eq ?_
  rw [mul_pow, ← rpow_natCast (‖k‖^(b-1)) 2, ← rpow_mul (norm_nonneg _),
    show (b-1) * ((2:ℕ):ℝ) = -(2-2*b) by push_cast; ring]

theorem P_vel_low (hm : good m p) :
    IntegrableOn (fun k : Point => ‖k‖ * P m k) (Metric.closedBall (0:Point) 1) := by
  rw [show Metric.closedBall (0:Point) 1 = {k : Point | ‖k‖ ≤ 1} from
    Set.ext fun _ => mem_closedBall_zero_iff]
  exact weight_low_one hm (Or.inl rfl)

theorem P_vel_low_sq (hm : good m p) (hp : 0 < p) :
    IntegrableOn (fun k : Point => (‖k‖ * P m k)^2) (Metric.closedBall (0:Point) 1) := by
  rw [show Metric.closedBall (0:Point) 1 = {k : Point | ‖k‖ ≤ 1} from
    Set.ext fun _ => mem_closedBall_zero_iff]
  exact weight_low_two hm (Or.inl rfl) hp

theorem weight_high_four (hm : good m p) (hw : w = P m ∨ w = Q m p) :
    IntegrableOn (fun k : Point => (‖k‖ * w k)^4) {k | 1 ≤ ‖k‖} := by
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  obtain ⟨C,hC,hd⟩ := hm.weight_decay
  have hi : Integrable (fun k : Point => (1 + ‖k‖)^(-(3:ℝ))) :=
    integrable_one_add_norm (E := Point) (μ := volume) (r := 3)
      (by simp [Point, Module.finrank_prod]; norm_num)
  have hm' : MeasurableSet {k : Point | 1 ≤ ‖k‖} :=
    measurableSet_le measurable_const measurable_norm
  have hf : Measurable (fun k : Point => (‖k‖ * w k)^4) :=
    (measurable_norm.mul (weight_measurable hm hw)).pow_const 4
  refine (hi.const_mul (C^4)).integrableOn.mono' hf.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hm'] with k hk
  have hnon := mul_nonneg (norm_nonneg k) (weight_nonneg hm hw k)
  rw [Real.norm_of_nonneg (pow_nonneg hnon 4)]
  refine (pow_le_pow_left₀ hnon (hd w hw k hk) 4).trans_eq ?_
  rw [mul_pow, ← rpow_natCast ((1 + ‖k‖)^(-(3/4):ℝ)) 4, ← rpow_mul (by positivity),
    show (-(3/4):ℝ) * ((4:ℕ):ℝ) = -3 by norm_num]

/-- Common bounds for the two velocity factors in the trilinear form. -/
theorem good.weight (hm : good m p) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Field, (R = P m ∨ R = Q m p) →
      Measurable R ∧ (∀ k, 0 ≤ R k) ∧ (∀ k, 1 < ‖k‖ → ‖k‖ * R k ≤ C) ∧
      IntegrableOn (fun k => (‖k‖ * R k)^4) {k | 1 < ‖k‖} ∧
      IntegrableOn (fun k => ‖k‖ * R k) {k | ‖k‖ ≤ 1} ∧
      (0 < p → IntegrableOn (fun k => (‖k‖ * R k)^2) {k | ‖k‖ ≤ 1}) := by
  obtain ⟨C,hC,hd⟩ := hm.weight_decay
  have hsub : {k : Point | 1 < ‖k‖} ⊆ {k : Point | 1 ≤ ‖k‖} := by
    intro k hk
    change 1 < ‖k‖ at hk
    change 1 ≤ ‖k‖
    exact hk.le
  refine ⟨C,hC, fun R hR => ⟨weight_measurable hm hR, weight_nonneg hm hR, ?_,
    (weight_high_four hm hR).mono_set hsub,
    weight_low_one hm hR, weight_low_two hm hR⟩⟩
  intro k hk
  exact (hd R hR k hk.le).trans (mul_le_of_le_one_right hC.le
    (rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)))

end LogEuler.Plane.Rough.Weak
