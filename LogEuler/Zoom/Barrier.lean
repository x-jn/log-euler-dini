/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.MassCore
public import LogEuler.Zoom.Slab

/-! First contact for two evolving scalar profiles in the uniform C¹ norm. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m n : ℝ → ℝ} {f : Field} {T S R C : ℝ}
  {θ η : History} {u v : ℝ → Point → Point}

def discrepancy (η θ : History) (t : ℝ) (x : Point) : ℝ :=
  max ‖η t x - θ t x‖ ‖fderiv ℝ (η t) x - fderiv ℝ (θ t) x‖

theorem Close.discrepancy_le {a : ℝ} {t : ℝ} (h : Close (η t) (θ t) a) (x : Point) :
    discrepancy η θ t x ≤ a := max_le (h x).1 (h x).2

private theorem agree_off {g : Field} (hz : ∀ x, R < ‖x‖ → g x = 0) {x : Point}
    (hx : R < ‖x‖) : fderiv ℝ g x = 0 := by
  have he : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (Ioi_mem_nhds hx)] with y hy
    exact hz y hy
  rw [he.fderiv_eq]
  simp

/-- The comparison surface can move with time. The proof uses only
continuity on a compact ball, since the slopes vanish outside it. -/
theorem below {a : ℝ → ℝ} (h : Closed m f S η v) (h' : Closed n f T θ u)
    (hst : S ≤ T) (ha : Continuous a) (hpos : ∀ t ∈ Icc 0 S, 0 < a t)
    (hz : ∀ t ∈ Icc 0 S, ∀ x, R < ‖x‖ → η t x = 0)
    (hz' : ∀ t ∈ Icc 0 S, ∀ x, R < ‖x‖ → θ t x = 0)
    (hstep : ∀ s ∈ Ioc 0 S, (∀ t ∈ Icc 0 s, Close (η t) (θ t) (a t)) →
       ∀ x, discrepancy η θ s x < a s) :
    ∀ t ∈ Icc 0 S, Close (η t) (θ t) (a t) := by
  let W := fun p : ℝ × Point => discrepancy η θ p.1 p.2 - a p.1
  let E := Icc 0 S ×ˢ Metric.closedBall (0 : Point) R
  have hE : IsCompact E := isCompact_Icc.prod (isCompact_closedBall _ _)
  have he : E ⊆ Icc 0 S ×ˢ (univ : Set Point) :=
    prod_mono (Subset.refl _) (subset_univ _)
  have he' : E ⊆ Icc 0 T ×ˢ (univ : Set Point) :=
    prod_mono (Icc_subset_Icc_right hst) (subset_univ _)
  have hc : ContinuousOn W E :=
    (((h.2.2.1.continuousOn.mono he).sub (h'.2.2.1.continuousOn.mono he')).norm.sup
      ((h.continuous_spatial_derivative.mono he).sub
        (h'.continuous_spatial_derivative.mono he')).norm).sub (ha.comp continuous_fst).continuousOn
  have hzero (x : Point) : W (0,x) < 0 := by
    simpa [W, discrepancy, h.2.1, h'.2.1] using hpos 0 ⟨le_rfl,h.1.le⟩
  have inE {t : ℝ} {x : Point} (ht : t ∈ Icc 0 S) (hw : 0 ≤ W (t,x)) :
      (t,x) ∈ E := by
    refine ⟨ht, mem_closedBall_zero_iff.mpr (le_of_not_gt fun hx => ?_)⟩
    have hneg : W (t,x) < 0 := by
      simpa [W, discrepancy, hz t ht _ hx, hz' t ht _ hx,
        agree_off (hz t ht) hx, agree_off (hz' t ht) hx] using hpos t ht
    exact hw.not_gt hneg
  have neg (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) : W (t,x) < 0 := by
    by_contra! hw
    let A := E ∩ W ⁻¹' Ici 0
    have hA : IsCompact A := hE.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed hE.isClosed isClosed_Ici) inter_subset_left
    obtain ⟨⟨s,y⟩,hs,hmin⟩ := hA.exists_isMinOn ⟨(t,x), inE ht hw, hw⟩
      (continuous_fst.continuousOn)
    have hs' : s ∈ Icc 0 S := hs.1.1
    have hws : 0 ≤ W (s,y) := hs.2
    have hst' : 0 < s := hs'.1.lt_of_ne (fun e => by
      rw [← e] at hws
      exact hws.not_gt (hzero y))
    refine hws.not_gt (sub_neg.mpr (hstep s ⟨hst',hs'.2⟩ ?_ y))
    intro r hr z
    have hle : W (r,z) ≤ 0 := by
      by_contra! hp
      have hr' : r ∈ Icc 0 S := ⟨hr.1,hr.2.trans hs'.2⟩
      have hez := (inE hr' hp.le).2
      have hcz : ContinuousOn (fun q => W (q,z)) (Icc 0 r) :=
        hc.comp (continuousOn_id.prodMk continuousOn_const)
          (fun _ hq => ⟨Icc_subset_Icc_right hr'.2 hq,hez⟩)
      obtain ⟨q,hq,hq'⟩ := intermediate_value_Icc hr.1 hcz
        (show 0 ∈ Icc (W (0,z)) (W (r,z)) from ⟨(hzero z).le, hp.le⟩)
      have hqt : q < r := hq.2.lt_of_ne (fun e => by
        subst q
        exact hp.ne hq'.symm)
      have hq0 : 0 ≤ W (q,z) := hq'.ge
      have hqA : (q,z) ∈ A := ⟨inE (Icc_subset_Icc_right hr'.2 hq) hq0,hq0⟩
      exact (hqt.trans_le hr.2).not_ge (hmin hqA)
    exact max_le_iff.mp (sub_nonpos.mp hle)
  exact fun t ht x => max_le_iff.mp (sub_nonpos.mp (neg t ht x).le)

end LogEuler.Plane.Zoom
