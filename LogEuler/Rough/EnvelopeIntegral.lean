/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.EnvelopeFlow
import LogEuler.Axis
import Mathlib.MeasureTheory.Integral.Prod

/-! Joint continuity of the trajectories, spatial integration of estimates
on time intervals, and the integral form of Gronwall's inequality. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough
open Saddle

variable {T t K b : ℝ} {u : Wind} {Φ : Flow}

/-- Each starting time is fixed while the label and observation time vary. -/
theorem track_joint (hf : Tracks u T Φ) (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun z : ℝ × Point => Φ t z.2 z.1) (Icc 0 T ×ˢ univ) := by
  obtain ⟨L,hL,hl⟩ := hf.2.2
  have hpos := zero_lt_one.trans_le hL
  rintro ⟨s,x⟩ hs
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
    ((hf.1 t ht x).1.1 s hs.1) _ (half_pos hε)
  refine ⟨min δ (ε/2/L), lt_min hδ (div_pos (half_pos hε) hpos), ?_⟩
  rintro ⟨r,y⟩ hr hdist
  rw [Prod.dist_eq] at hdist
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hdist
  have h₁ : dist (Φ t y r) (Φ t x r) < ε/2 := by
    have hlt := (lt_div_iff₀ hpos).mp (hb.trans_le (min_le_right _ _))
    rw [mul_comm, dist_eq_norm] at hlt
    rw [dist_eq_norm]
    exact (hl t ht r hr.1 y x).trans_lt hlt
  have h₂ := hd hr.1 (ha.trans_le (min_le_left _ _))
  exact (dist_triangle _ (Φ t x r) _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

/-- A continuous scalar majorant controls a continuous nonnegative source
even if its spatial support moves or has infinite measure. -/
theorem slab_fubini {F : History} {B : ℝ → ℝ}
    (ht : t ∈ Icc 0 T) (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hn : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ F s x) (hi : ∀ s ∈ Icc 0 T, Integrable (F s))
    (hB : ContinuousOn B (Icc 0 T)) (hb : ∀ s ∈ Icc 0 T, (∫ x, F s x) ≤ B s) :
    Integrable (fun x => ∫ s in (0:ℝ)..t, F s x) ∧
      (∫ x, ∫ s in (0:ℝ)..t, F s x) ≤ ∫ s in (0:ℝ)..t, B s := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hμ : (volume.restrict (Icc 0 t)).prod (volume : Measure Point) =
      ((volume : Measure ℝ).prod volume).restrict (Icc 0 t ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hm : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Icc 0 t)).prod volume) := by
    rw [hμ]
    exact (hc.mono (prod_mono hsub (Subset.refl _))).aestronglyMeasurable
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hbi : Integrable B (volume.restrict (Icc 0 t)) := (hB.mono hsub).integrableOn_Icc
  have hf : Integrable (Function.uncurry F) ((volume.restrict (Icc 0 t)).prod volume) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hi s (hsub hs)
    · refine hbi.mono' hm.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hnn (x : Point) := hn s (hsub hs) x
      change ‖∫ x, ‖F s x‖‖ ≤ B s
      simp_rw [Real.norm_of_nonneg (hnn _)]
      rw [Real.norm_of_nonneg (integral_nonneg hnn)]
      exact hb s (hsub hs)
  simp only [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  refine ⟨hf.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hf]
  refine integral_mono_ae hf.integral_prod_left hbi ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hb s (hsub hs)

/-- The integral hypothesis gives a differentiable majorant. No derivative
of the norm that is being estimated is required. -/
theorem integral_gronwall {Y : ℝ → ℝ} (hc : ContinuousOn Y (Icc 0 T)) (hK : 0 ≤ K)
    (hb : ∀ s ∈ Icc 0 T, Y s ≤ b + ∫ r in (0:ℝ)..s, K * Y r)
    (ht : t ∈ Icc 0 T) : Y t ≤ exp (K*t)*b := by
  let D := fun s => K * Y s
  let G := fun s => b + cumulative D s
  have hD : ContinuousOn D (Icc 0 T) := continuousOn_const.mul hc
  have hi : ContinuousOn (cumulative D) (Icc 0 T) := by
    apply (intervalIntegral.continuousOn_primitive (μ := volume) hD.integrableOn_Icc).congr
    exact fun _ hs => intervalIntegral.integral_of_le hs.1
  have hG : ContinuousOn G (Icc 0 T) := continuousOn_const.add hi
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt G (D s) s := by
    suffices HasDerivAt (cumulative D) (D s) s from this.const_add b
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs.1.le]
      exact hD.mono (Icc_subset_Icc_right hs.2.le)
    · exact (hD.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    · exact hD.continuousAt (Icc_mem_nhds hs.1 hs.2)
  have he (s : ℝ) (hs : s ∈ Ioo 0 T) : D s + -K * G s ≤ 0 := by
    rw [neg_mul, ← sub_eq_add_neg]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hb s (Ioo_subset_Icc_self hs)) hK)
  have h := axis_weighted_comparison hG hd he ht
  have h₀ : G 0 = b := by simp [G]
  rw [h₀, neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)] at h
  exact (hb t ht).trans h

end LogEuler.Plane.Rough
