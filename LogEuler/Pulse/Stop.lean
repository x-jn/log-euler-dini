/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Kernel
public import LogEuler.Zoom.Slab
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# First contact with a velocity-gradient threshold

Compact transport of the scalar gives a uniform far-field estimate for the
velocity gradient. The spacetime superlevel set is therefore compact.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

variable {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point} {B : ℝ}

/-- One exterior radius works on the entire closed Euler time interval. -/
theorem uniform_decay (hf : HasCompactSupport f) (h : Closed (doublePower 0) f T θ u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T, ∀ x, R ≤ ‖x‖ → ‖fderiv ℝ (u t) x‖ < ε := by
  obtain ⟨R, hR, hz⟩ := Zoom.euler_box h hf
  let E := Metric.closedBall (0 : Point) R
  have hE : IsCompact E := isCompact_closedBall _ _
  have hsub (t : ℝ) (ht : t ∈ Icc 0 T) : tsupport (θ t) ⊆ E := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hne
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun hx => hne (hz t ht z hx))
  obtain ⟨C, hC⟩ := h.2.2.2.2.1 0 1
  let A := ∫ _ : Point in E, C
  have ha (t : ℝ) (ht : t ∈ Icc 0 T) : (∫ z, ‖fderiv ℝ (θ t) z‖) ≤ A := by
    have hzero (z : Point) (hz' : z ∉ E) : ‖fderiv ℝ (θ t) z‖ = 0 := by
      apply norm_eq_zero.mpr
      by_contra hn
      exact hz' (hsub t ht (tsupport_fderiv_subset ℝ (subset_tsupport _ hn)))
    have hi : IntegrableOn (fun z => ‖fderiv ℝ (θ t) z‖) E :=
      ContinuousOn.integrableOn_compact hE
        ((h.rapid_at ht).1.continuous_fderiv (by simp)).norm.continuousOn
    have hc : IntegrableOn (fun _ : Point => C) E := integrableOn_const hE.measure_ne_top
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine setIntegral_mono_on hi hc hE.measurableSet (fun z _ => ?_)
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using hC t ht z
  let d := (|A| + 1) / ε
  have hd : 0 < d := by unfold d; positivity
  have hlt : A / d < ε := by
    rw [div_lt_iff₀ hd]
    change A < ε * ((|A|+1) / ε)
    rw [mul_comm ε, div_mul_cancel₀ _ he.ne']
    exact (le_abs_self A).trans_lt (lt_add_one _)
  refine ⟨R+d, add_pos hR hd, fun t ht x hx => ?_⟩
  have hs : HasCompactSupport (θ t) :=
    HasCompactSupport.of_support_subset_isCompact hE
      (fun _ hn => hsub t ht (subset_tsupport _ hn))
  have hb : ∀ z ∈ tsupport (θ t), ‖z‖ ≤ R :=
    fun _ hmem => mem_closedBall_zero_iff.mp (hsub t ht hmem)
  refine (decay_bound (h.rapid_at ht) hs (h.2.2.2.2.2 t ht).2.1 hb hd hx).trans_lt ?_
  exact (div_le_div_of_nonneg_right (ha t ht) hd.le).trans_lt hlt

private theorem continuous_velocity_derivative (h : Closed (doublePower 0) f T θ u) :
    ContinuousOn (fun p : ℝ × Point => fderiv ℝ (u p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have hd := h.2.2.2.1.continuousOn_fderivWithin
    ((uniqueDiffOn_Icc h.1).prod uniqueDiffOn_univ) (by simp)
  refine (hd.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ Point))).congr ?_
  rintro ⟨t, x⟩ hp
  have hs := ((h.2.2.2.1.differentiableOn (by simp)) (t,x) hp).hasFDerivWithinAt
  exact (hs.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    (Eventually.of_forall fun y => ⟨hp.1, mem_univ y⟩)).fderiv

/-- The level is attained at a positive time and a finite spatial point.
All strictly earlier times have strict pointwise inequalities. -/
theorem stop_strict (hf : HasCompactSupport f) (h : Closed (doublePower 0) f T θ u)
    (hb : 0 < B) (h0 : ∀ x, ‖fderiv ℝ (u 0) x‖ < B)
    (hT : ∃ x, B ≤ ‖fderiv ℝ (u T) x‖) :
    ∃ t ∈ Ioc (0:ℝ) T, Cap u t B ∧ (∃ x, B = ‖fderiv ℝ (u t) x‖) ∧
      ∀ s ∈ Ico 0 t, ∀ x, ‖fderiv ℝ (u s) x‖ < B := by
  obtain ⟨R, _, htail⟩ := uniform_decay hf h hb
  let W := fun p : ℝ × Point => ‖fderiv ℝ (u p.1) p.2‖
  let E := Icc 0 T ×ˢ Metric.closedBall (0 : Point) R
  let A := E ∩ W ⁻¹' Ici B
  have hE : IsCompact E := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn W (Icc 0 T ×ˢ univ) := (continuous_velocity_derivative h).norm
  have hc' : ContinuousOn W E := hc.mono (prod_mono (Subset.refl _) (subset_univ _))
  have hA : IsCompact A := hE.of_isClosed_subset
    (hc'.preimage_isClosed_of_isClosed hE.isClosed isClosed_Ici) inter_subset_left
  have hit {s : ℝ} {x : Point} (hs : s ∈ Icc 0 T) (hx : B ≤ W (s,x)) : (s,x) ∈ A := by
    refine ⟨⟨hs, mem_closedBall_zero_iff.mpr (le_of_not_gt fun hR => ?_)⟩, hx⟩
    exact hx.not_gt (htail s hs x hR.le)
  obtain ⟨z, hz⟩ := hT
  obtain ⟨⟨t,y⟩, hty, hmin⟩ := hA.exists_isMinOn
    ⟨(T,z), hit ⟨h.1.le, le_rfl⟩ hz⟩ continuous_fst.continuousOn
  have ht : t ∈ Icc 0 T := hty.1.1
  have hy : B ≤ W (t,y) := hty.2
  have ht' : 0 < t := ht.1.lt_of_ne fun he => by
    rw [← he] at hy
    exact hy.not_gt (h0 y)
  have hprior (s : ℝ) (hs : s ∈ Ico 0 t) (x : Point) : W (s,x) < B := by
    refine lt_of_not_ge fun hx => hs.2.not_ge ?_
    exact hmin (hit ⟨hs.1, hs.2.le.trans ht.2⟩ hx)
  have hcap : Cap u t B := by
    intro s hs x
    apply le_of_not_gt
    intro hbad
    have hcs : ContinuousOn (fun r : ℝ => W (r,x)) (Icc 0 s) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hr => ⟨Icc_subset_Icc_right (hs.2.trans ht.2) hr, mem_univ x⟩)
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc hs.1 hcs
      (show B ∈ Icc (W (0,x)) (W (s,x)) from ⟨(h0 x).le, hbad.le⟩)
    have hrs : r < s := hr.2.lt_of_ne fun e => by
      subst r
      exact hbad.ne he.symm
    exact (hprior r ⟨hr.1, hrs.trans_le hs.2⟩ x).ne he
  exact ⟨t, ⟨ht', ht.2⟩, hcap, ⟨y, le_antisymm hy (hcap t ⟨ht'.le, le_rfl⟩ y)⟩, hprior⟩

theorem stop (hf : Shell f) (h : Closed (doublePower 0) f T θ u)
    (hb : 0 < B) (h0 : ∀ x, ‖fderiv ℝ (u 0) x‖ < B)
    (hT : ∃ x, B < ‖fderiv ℝ (u T) x‖) :
    ∃ t ∈ Ioc (0:ℝ) T, Cap u t B ∧ ∃ x, B = ‖fderiv ℝ (u t) x‖ := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨t, ht, hc, he, _⟩ := stop_strict hf.2.2.1 h hb h0 ⟨x, hx.le⟩
  exact ⟨t, ht, hc, he⟩

end LogEuler.Plane.Pulse
