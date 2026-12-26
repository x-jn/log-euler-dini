/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakLowFlux
public import LogEuler.Rough.WeakDynamics
import Mathlib.MeasureTheory.Integral.Prod

/-! Time integration of the low-frequency flux along a weak solution. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Rough.Weak.Low

variable {m : ℝ → ℝ} {p S : ℝ} {f : Field} {g : Path}

private theorem weight_meas (h : Measurable (Function.uncurry g)) :
    Measurable (fun t => weight (g t)) := by
  have hm : Measurable (fun t => squareNorm (g t)) :=
    (((h.norm.pow_const 2).stronglyMeasurable).integral_prod_right').measurable
  exact measurable_const.add ((Real.continuous_sqrt.measurable.comp hm).pow_const 3)

private theorem conv_meas (h : Measurable (Function.uncurry g)) :
    Measurable (fun z : ℝ × Point => conv (g z.1) z.2) := by
  have h₁ : Measurable (fun z : (ℝ × Point) × Point => g z.1.1 z.2) :=
    h.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun z : (ℝ × Point) × Point => g z.1.1 (z.1.2 - z.2)) :=
    h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))
  have hm := (h₂.norm.pow_const 2).mul (h₁.norm.pow_const 2)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The time-null sets in the spatial flux bound can be exchanged with
the frequency-null sets because the zero extension is jointly measurable. -/
private theorem exchange (hm : good m p) (hg : Solution m p S f g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ k ∂volume, ∀ᵐ t ∂volume.restrict (Icc 0 S),
      ‖rhs m (g t) k‖^2 ≤ weight (g t) * (‖k‖^2 * C * density (g t) k) := by
  obtain ⟨C,hC,hc⟩ := flux hm hg
  let G := (Icc 0 S).indicator g
  have hg' : Measurable (Function.uncurry G) := hg.2.1.1
  let R := fun t k => ‖rhs m (G t) k‖^2 ≤ weight (G t) * (‖k‖^2 * C * density (G t) k)
  have hwm : Measurable (fun z : ℝ × Point => weight (G z.1)) :=
    (weight_meas hg').comp measurable_fst
  have hdm : Measurable (fun z : ℝ × Point => density (G z.1) z.2) :=
    hwm.add ((conv_meas hg').div hwm)
  have hs : MeasurableSet {z : ℝ × Point | R z.1 z.2} :=
    measurableSet_le ((joint_rhs hm hg').norm.pow_const 2)
      (hwm.mul (((measurable_snd.norm.pow_const 2).mul measurable_const).mul hdm))
  have he : ∀ᵐ k ∂volume, ∀ᵐ t ∂volume.restrict (Icc 0 S), R t k := by
    apply (Measure.ae_ae_comm hs).mp
    filter_upwards [hc, ae_restrict_mem measurableSet_Icc] with t ht ht'
    simpa only [R, G, indicator_of_mem ht'] using ht
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with k hk
  filter_upwards [hk, ae_restrict_mem measurableSet_Icc] with t ht ht'
  simpa only [R, G, indicator_of_mem ht'] using ht

private theorem row_integral {z : Spec} (hz : L2 z) :
    (∫ k, ‖conv z k / weight z‖) ≤ weight z := by
  simp_rw [Real.norm_of_nonneg (div_nonneg (conv_nonneg z _) (weight_pos z).le)]
  rw [integral_div, (conv_data hz).2.2]
  apply (div_le_iff₀ (weight_pos _)).mpr
  rw [← pow_two]
  exact quartic _

/-- The quotient by the time weight is globally integrable in space-time. -/
private theorem quotient (h : Class p S g) :
    Integrable (fun z : ℝ × Point => conv (((Icc 0 S).indicator g) z.1) z.2 /
      weight (((Icc 0 S).indicator g) z.1)) ((volume.restrict (Icc 0 S)).prod volume) := by
  let G := (Icc 0 S).indicator g
  have hg' : Measurable (Function.uncurry G) := h.1
  have hm := (conv_meas hg').div ((weight_meas hg').comp measurable_fst)
  have hw : Integrable (fun t => weight (g t)) (volume.restrict (Icc 0 S)) :=
    (integrableOn_const (C := (1 : ℝ))).add h.2.2.1
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨?_, hw.mono' hm.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
  · filter_upwards [h.2.1, ae_restrict_mem measurableSet_Icc] with t ht ht'
    change Integrable (fun k => conv (G t) k / weight (G t))
    rw [show G t = g t from indicator_of_mem ht' g]
    exact (conv_data ht.1).2.1.div_const _
  · filter_upwards [h.2.1, ae_restrict_mem measurableSet_Icc] with t ht ht'
    change ‖∫ k, ‖conv (G t) k / weight (G t)‖‖ ≤ weight (g t)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      show G t = g t from indicator_of_mem ht' g]
    exact row_integral ht.1

private theorem quotient_ae (h : Class p S g) :
    (∀ᵐ k ∂volume, IntegrableOn (fun t => conv (g t) k / weight (g t)) (Icc 0 S)) ∧
    Integrable (fun k => ∫ t in Icc 0 S, conv (g t) k / weight (g t)) := by
  have hi := quotient h
  have he (k : Point) : (fun t => conv (((Icc 0 S).indicator g) t) k /
      weight (((Icc 0 S).indicator g) t)) =ᵐ[volume.restrict (Icc 0 S)]
      (fun t => conv (g t) k / weight (g t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [indicator_of_mem ht]
  exact ⟨hi.prod_left_ae.mono fun k hk => hk.congr (he k),
    hi.integral_prod_right.congr (ae_of_all _ fun k => integral_congr_ae (he k))⟩

/-- An L¹ majorant of the squared increment after removing the output
frequency. The exceptional set of frequencies is independent of time. -/
theorem increment (hm : good m p) (hg : Solution m p S f g) :
    ∃ L : Field, Integrable L ∧ (∀ k, 0 ≤ L k) ∧ ∀ᵐ k ∂volume,
      ‖k‖ ≤ 1 → ∀ t ∈ Icc 0 S, ‖g t k - spec f k‖^2 ≤ ‖k‖^2 * L k := by
  obtain ⟨C,hC,hc⟩ := exchange hm hg
  obtain ⟨hi,hj⟩ := quotient_ae hg.2.1
  let W := ∫ t in Icc 0 S, weight (g t)
  let B := fun k => ∫ t in Icc 0 S, conv (g t) k / weight (g t)
  have hw : Integrable (fun t => weight (g t)) (volume.restrict (Icc 0 S)) :=
    (integrableOn_const (C := (1 : ℝ))).add hg.2.1.2.2.1
  have hW : 0 ≤ W := integral_nonneg fun _ => (weight_pos _).le
  have hB (k) : 0 ≤ B k :=
    integral_nonneg fun _ => div_nonneg (conv_nonneg _ _) (weight_pos _).le
  have ha : IntegrableOn (fun _ : Point => W) ball :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine ⟨ball.indicator fun k => C * W * (W + B k), ?_, ?_, ?_⟩
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact (ha.add hj.integrableOn).const_mul _
  · intro k
    exact indicator_nonneg (fun l _ => mul_nonneg (mul_nonneg hC hW) (add_nonneg hW (hB l))) k
  filter_upwards [hi, hc, hg.2.2.2] with k hk hkc hd
  intro hk' t ht
  have ha' : Integrable (fun s => density (g s) k) (volume.restrict (Icc 0 S)) := hw.add hk
  let F := (Ioc 0 t).indicator fun s => rhs m (g s) k
  have hb : ∀ᵐ s ∂volume.restrict (Icc 0 S),
      ‖F s‖^2 ≤ weight (g s) * (‖k‖^2 * C * density (g s) k) := by
    filter_upwards [hkc] with s hs
    by_cases hs' : s ∈ Ioc 0 t
    · simpa only [F, indicator_of_mem hs'] using hs
    rw [show F s = 0 from indicator_of_notMem hs' _, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (weight_pos _).le
      (mul_nonneg (mul_nonneg (sq_nonneg _) hC) (density_nn _ _))
  have hFi : Integrable F (volume.restrict (Icc 0 S)) := hd.1.integrable.indicator measurableSet_Ioc
  have hc' := cauchy hFi hw (ha'.const_mul (‖k‖^2 * C)) (fun s => (weight_pos _).le)
    (fun s => mul_nonneg (mul_nonneg (sq_nonneg _) hC) (density_nn _ _)) hb
  have hsub : Ioc 0 t ⊆ Icc 0 S := fun _ hx => ⟨hx.1.le, hx.2.trans ht.2⟩
  have hF : g t k - spec f k = ∫ s in Icc 0 S, F s := by
    rw [hd.2 t ht, add_sub_cancel_left, intervalIntegral.integral_of_le ht.1]
    unfold F
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub]
  rw [hF, indicator_of_mem ((mem_ball k).2 hk')]
  refine hc'.trans_eq ?_
  rw [integral_const_mul]
  unfold density
  rw [integral_add hw hk]
  unfold W B
  ring

end LogEuler.Plane.Rough.Weak.Low

