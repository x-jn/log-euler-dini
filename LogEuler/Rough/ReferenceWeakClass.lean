/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ReferenceWeakSpec

/-! Space-time measurability and the endpoint Fourier bound of a reference path. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Real Weak
open scoped ComplexConjugate
namespace Reference

variable {S a : ℝ} {θ : History}

theorem spec_joint (h : XCont a (Icc 0 S) θ) :
    ContinuousOn (Function.uncurry (fun t => spec (θ t))) (Icc 0 S ×ˢ univ) := by
  rintro ⟨t,k⟩ ht
  obtain ⟨b,hb⟩ := h.1 t ht.1
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hu := h.2 t ht.1 _ (half_pos hε)
  have hk := Metric.tendsto_nhds.mp
    ((spec_continuous hb.l1.1).continuousAt (x := k)) _ (half_pos hε)
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually hk] with z hz hw
  have he : dist (spec (θ z.1) z.2) (spec (θ t) z.2) ≤ ε / 2 := by
    have hl : Integrable (θ z.1) := by
      simpa only [sub_add_cancel] using hz.l1.1.add hb.l1.1
    rw [dist_eq_norm]
    exact (spec_diff hl hb.l1.1 z.2).trans hz.l1.2
  exact (dist_triangle _ (spec (θ t) z.2) _).trans_lt
    ((add_lt_add_of_le_of_lt he hw).trans_eq (add_halves ε))

private theorem spec_measurable (h : XCont a (Icc 0 S) θ) :
    Measurable (Function.uncurry ((Icc 0 S).indicator (fun t => spec (θ t)))) := by
  classical
  have he : Function.uncurry ((Icc 0 S).indicator (fun t => spec (θ t))) =
      (Icc 0 S ×ˢ (univ : Set Point)).piecewise
        (Function.uncurry (fun t => spec (θ t))) (fun _ => 0) := by
    funext z
    by_cases hz : z.1 ∈ Icc 0 S <;> simp [Function.uncurry, hz, Set.piecewise]
  rw [he]
  exact (spec_joint h).measurable_piecewise continuousOn_const
    (measurableSet_Icc.prod MeasurableSet.univ)

theorem reference_class (p : ℝ) (h : XCont a (Icc 0 S) θ) :
    Weak.Class p S (fun t => spec (θ t)) := by
  obtain ⟨B,hB⟩ := h.compact_xbound isCompact_Icc
  refine ⟨spec_measurable h, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ⟨(spec_L2 (hB t ht)).1, spec_hermitian (hB t ht).l1.1⟩
  · have hm : AEStronglyMeasurable (Function.uncurry (fun t => spec (θ t)))
        ((volume.restrict (Icc 0 S)).prod volume) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure Point)), Measure.prod_restrict]
      exact (spec_joint h).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    have hsq : AEStronglyMeasurable (fun t => squareNorm (spec (θ t)))
        (volume.restrict (Icc 0 S)) := (hm.norm.pow 2).integral_prod_right'
    have hi : IntegrableOn (fun _ => (√((2 * π)^2 * B^2))^3) (Icc 0 S) :=
      integrableOn_const (by simp)
    refine hi.mono' ((Real.continuous_sqrt.comp_aestronglyMeasurable hsq).pow 3) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change ‖(√(squareNorm (spec (θ t))))^3‖ ≤ (√((2 * π)^2 * B^2))^3
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (spec_L2 (hB t ht)).2) _
  · intro _
    refine ⟨B, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro k
    exact (spec_bound (hB t ht).l1.1 k).trans (hB t ht).l1.2

end Reference

end LogEuler.Plane.Rough
