/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Budget
public import LogEuler.Rough.EvolveSingle
public import LogEuler.Saddle.Tracks
public import LogEuler.Saddle.Jacobian
public import LogEuler.Dipole.Pull
import all LogEuler.Saddle.Triangle

/-! Volume preservation on a smooth closed slab. An individual trajectory
and its bounded neighborhood suffice to compute the determinant. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough
open Saddle

variable {m : ℝ → ℝ} {p T t s : ℝ} {f : Field} {θ : History} {u : Wind} {Φ : Flow}

private theorem chord_on_track (h : Closed m f T θ u) {X : ℝ → Point}
    (hX : Characteristic u T X) {q : ℝ} (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ ∀ r ∈ Icc 0 T, ∀ y : Point, ‖y-X r‖ ≤ R →
      ‖u r y - u r (X r) - fderiv ℝ (u r) (X r) (y-X r)‖ ≤ q * ‖y-X r‖ := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hX.1
  have hc := (isCompact_Icc.prod (isCompact_closedBall (0:Point) (B+1))).uniformContinuousOn_of_continuous
    ((smooth_space h.1 h.2.2.2.1).continuousOn.mono (prod_mono (Subset.refl _) (subset_univ _)))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc q hq
  let R := min 1 (δ/2)
  have hR : 0 < R := lt_min zero_lt_one (half_pos hδ)
  refine ⟨R,hR,?_⟩
  intro r hr y hy
  have hx := hB r hr
  have hm (z : Point) (hz : z ∈ Metric.closedBall (X r) R) :
      ‖fderiv ℝ (u r) z - fderiv ℝ (u r) (X r)‖ ≤ q := by
    have hz' : dist z (X r) ≤ R := hz
    have hbx := mem_closedBall_zero_iff.mpr (hx.trans (le_add_of_nonneg_right zero_le_one))
    have hbz : z ∈ Metric.closedBall (0:Point) (B+1) := by
      rw [mem_closedBall_zero_iff]
      rw [dist_eq_norm] at hz'
      linarith only [norm_le_norm_sub_add z (X r), hz'.trans (min_le_left _ _), hx]
    have hd' : dist (r,z) (r,X r) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (hz'.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    rw [← dist_eq_norm]
    exact (hd (r,z) ⟨hr,hbz⟩ (r,X r) ⟨hr,hbx⟩ hd').le
  exact (convex_closedBall (X r) R).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => (smooth_time_slice h.2.2.2.1 hr).differentiable (by simp) z) hm
    (Metric.mem_closedBall_self hR.le) (by simpa only [Metric.mem_closedBall, dist_eq_norm])

/-- The small-triangle argument of Saddle.Triangle with its chord estimate
localized to a compact tube around a single path. -/
private theorem triangle_on_track (h : Closed m f T θ u) (hm : SymbolBound m)
    (hf : Tracks u T Φ) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (x : Point) :
    Tendsto (fun b : ℝ => Tri Φ t x b s / b^2) (𝓝[>] 0) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L,hL,hl⟩ := hf.2.2
  have hpL := zero_lt_one.trans_le hL
  have hpT := h.1
  let q := ε / (8 * L^2 * T)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨R,hR,hr⟩ := chord_on_track h (hf.1 t ht x).1 hq
  filter_upwards [Ioc_mem_nhdsGT (div_pos hR hpL)] with b hb
  rw [Real.dist_eq]
  have hpos : 0 < b := hb.1
  have hbr : L*b ≤ R := by rw [mul_comm]; exact (le_div_iff₀ hpL).mp hb.2
  let X := Φ t x
  let Y := Φ t (x+(b,0))
  let Z := Φ t (x+(0,b))
  have hy (r : ℝ) (hr : r ∈ Icc 0 T) : ‖Y r - X r‖ ≤ L*b := by
    refine (hl t ht r hr (x+(b,0)) x).trans_eq ?_
    rw [add_sub_cancel_left, Prod.norm_def]
    simp [abs_of_pos hpos, hpos.le]
  have hz (r : ℝ) (hr : r ∈ Icc 0 T) : ‖Z r - X r‖ ≤ L*b := by
    refine (hl t ht r hr (x+(0,b)) x).trans_eq ?_
    rw [add_sub_cancel_left, Prod.norm_def]
    simp [abs_of_pos hpos, hpos.le]
  obtain ⟨hX,hXt⟩ := hf.1 t ht x
  obtain ⟨hY,hYt⟩ := hf.1 t ht (x+(b,0))
  obtain ⟨hZ,hZt⟩ := hf.1 t ht (x+(0,b))
  have hstart : panel X Y Z t = b^2 := by
    simp [panel, X, Y, Z, hXt, hYt, hZt, wedge, pow_two]
  have hbnd (r : ℝ) (hr' : r ∈ Ioo 0 T) : |panelRate u X Y Z r| ≤ 4*q*(L*b)^2 := by
    have hi := Ioo_subset_Icc_self hr'
    have hd := (h.2.2.2.2.2 r hi).2.1.divergence_of_bound hm (h.rapid_at hi).moments (X r)
    exact area_rate_bound _ hd hq.le (by positivity) (hy r hi) (hz r hi)
      (hr r hi (Y r) ((hy r hi).trans hbr))
      (hr r hi (Z r) ((hz r hi).trans hbr))
  obtain ⟨hc,hd⟩ := panel_motion hX hY hZ
  have herr : |panel X Y Z s - panel X Y Z t| ≤ 4*q*(L*b)^2*T :=
    time_error (by positivity) hc hd hbnd ht hs
  rw [hstart] at herr
  change |panel X Y Z s / b^2 - 1| < ε
  rw [div_sub_one (by positivity : b^2 ≠ 0), abs_div, abs_of_pos (by positivity : 0 < b^2)]
  calc
    _ ≤ 4*q*(L*b)^2*T / b^2 := div_le_div_of_nonneg_right herr (sq_nonneg _)
    _ = ε/2 := by unfold q; field_simp; norm_num
    _ < ε := half_lt_self hε

/-- The determinant argument uses the symbol bound for the divergence identity.
No global modulus for the spatial derivative of the velocity is needed here. -/
theorem area_of_symbol (hm : SymbolBound m) (h : Closed m f T θ u)
    (hf : Tracks u T Φ) : Area Φ T := by
  refine area_of_det hf ?_
  intro t ht s hs x hx
  exact det_of_tri hx (triangle_on_track h hm hf ht hs x)

theorem double_area (hp : 0 ≤ p) (_hu : p ≤ 1) (h : Closed (doublePower p) f T θ u)
    (hf : Tracks u T Φ) : Area Φ T :=
  area_of_symbol (SymbolBound.doublePower_bound hp) h hf

/-- Every smooth closed slab has a single family of volume-preserving
trajectories, with all time arguments in the same closed interval. -/
theorem double_tracks (hp : 0 ≤ p) (hu : p ≤ 1) (h : Closed (doublePower p) f T θ u) :
    ∃ Φ : Flow, Tracks u T Φ ∧ Area Φ T := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, h.1.le⟩
  obtain ⟨K,hK⟩ := h.2.2.2.2.1 0 0
  have ha (x : Point) : |f x| ≤ K := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs, h.2.1] using hK 0 h0 x
  have hs := (series_on_slab hu h ha).1 0 h0
  rw [h.2.1] at hs
  let b := max K (max (∑' j, parts p f j) (∫ x, |f x|))
  have hb : ModBound p f b :=
    ⟨fun x => (ha x).trans (le_max_left _ _), hs,
      (le_max_left _ _).trans (le_max_right _ _)⟩
  obtain ⟨B,hB,he⟩ := double_budget hp le_rfl hu b T
  have hl : (∫ x, |f x|) ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Φ,hf⟩ := tracks h hB.le (fun r hr => (he h le_rfl hb hl r hr).2.2.1)
  exact ⟨Φ,hf,double_area hp hu h hf⟩

end LogEuler.Plane.Rough
