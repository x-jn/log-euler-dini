/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Carried
public import LogEuler.Pulse.CarryPath
public import LogEuler.Pulse.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Transport of a small perturbation supported in the gap of a fixed shell. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse
namespace Tracking

variable {T B t L R Q c D : ℝ} {f F : Field} {θ η : History} {u v : ℝ → Point → Point}

/-- A single material label for each observation point, with the radial
estimate available both forward and backward at every intermediate time. -/
theorem curve (h : Closed (doublePower 0) f T θ u)
    (ho : OddOdd f) (hb : 1 ≤ B) (hT : B*T ≤ 1) (hu : Cap u T B)
    (ht : t ∈ Icc 0 T) (x : Point) :
    ∃ X : ℝ → Point, Characteristic u T X ∧ X t = x ∧
      ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ‖X s‖ ≤ 3 * ‖X r‖ := by
  have hb' := zero_le_one.trans hb
  have hl (s : ℝ) (hs : s ∈ Icc 0 T) (y z : Point) :
      ‖u s y - u s z‖ ≤ B * ‖y-z‖ := by
    have hsm := (h.2.2.2.2.2 s hs).2.1.smooth_of_bound
      (SymbolBound.doublePower_bound le_rfl) (h.rapid_at hs).moments
    exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hsm.differentiable (by simp) w) (fun w _ => hu s hs w)
      (mem_univ z) (mem_univ y)
  obtain ⟨X,hx,hd⟩ := h.path_deriv hb' hl ht x
  have hzero (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun _ => (0 : Point)) (u s 0) (Icc 0 T) s := by
    rw [h.stagnation euler_theory.1.1 ho hs]
    exact (hasDerivAt_const s 0).hasDerivWithinAt
  refine ⟨X, ⟨HasDerivWithinAt.continuousOn hd, fun s hs =>
    (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩, hx, ?_⟩
  intro s hs r hr
  have hdist := path_distance hl hd hzero hr hs
  simp only [sub_zero] at hdist
  apply hdist.trans
  have hsr : |s-r| ≤ T := abs_le.mpr
    ⟨by linarith [hs.1,hr.2],(sub_le_self _ hr.1).trans hs.2⟩
  exact mul_le_mul_of_nonneg_right
    ((exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hsr hb').trans hT)).trans exp_one_lt_three.le)
    (norm_nonneg _)

private theorem radius_lt {x : Point} (hq : 1 ≤ Q) (hr : 1 ≤ R)
    (hL : 9*Q*R < L) (hx : L*‖x‖ ≤ 3*R) : 3*Q*‖x‖ < 1 := by
  have hp : 0 < 3*Q := by linarith
  have hL₀ : 0 < L := by nlinarith
  apply lt_of_mul_lt_mul_left _ hL₀.le
  calc
    L * (3*Q*‖x‖) = 3*Q*(L*‖x‖) := by ring
    _ ≤ 3*Q*(3*R) := mul_le_mul_of_nonneg_left hx hp.le
    _ = 9*Q*R := by ring
    _ < L*1 := by simpa using hL

private theorem move_outer {x y : Point} (hq : 1 ≤ Q)
    (hy : ‖y‖ ≤ 3 * ‖x‖) (hx : ‖x‖ ≤ 3 * ‖y‖)
    (ha : Annulus f Q) (hf : f y ≠ 0) : 1 ≤ 3*Q*‖x‖ ∧ ‖x‖ ≤ 3*Q := by
  obtain ⟨h₁,h₂⟩ := ha y hf
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hy (zero_le_one.trans hq)).trans_eq
    (by ring)), hx.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))⟩

private theorem scale_move {x y : Point} (hr : 1 ≤ R)
    (hy : ‖y‖ ≤ 3 * (L*‖x‖)) (hx : L*‖x‖ ≤ 3 * ‖y‖)
    (ha : Annulus F R) (hf : F y ≠ 0) : 1 ≤ 3*R*(L*‖x‖) ∧ L*‖x‖ ≤ 3*R := by
  obtain ⟨h₁,h₂⟩ := ha y hf
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hy (zero_le_one.trans hr)).trans_eq
    (by ring)), hx.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))⟩

private theorem scale_label {x y : Point} (hr : 1 ≤ R)
    (hL : 0 < L) (hy : ‖y‖ ≤ 3 * ‖x‖) (hx : ‖x‖ ≤ 3 * ‖y‖)
    (ha : Annulus F R) (hf : F (L • y) ≠ 0) :
    1 ≤ 3*R*(L*‖x‖) ∧ L*‖x‖ ≤ 3*R := by
  refine scale_move hr ?_ ?_ ha hf
  · rw [norm_smul,Real.norm_of_nonneg hL.le,mul_left_comm (3:ℝ) L]
    exact mul_le_mul_of_nonneg_left hy hL.le
  · rw [norm_smul,Real.norm_of_nonneg hL.le,mul_left_comm (3:ℝ) L]
    exact mul_le_mul_of_nonneg_left hx hL.le

private theorem scale_test {x : Point} {a : ℝ} (hr : 1 ≤ R)
    (hL : 0 < L) (ha : |a| ≤ 1) (hF : Annulus F R) (hf : F (stretch a (L • x)) ≠ 0) :
    1 ≤ 3*R*(L*‖x‖) ∧ L*‖x‖ ≤ 3*R := by
  refine scale_move hr ?_ ?_ hF hf
  · simpa only [norm_smul,Real.norm_of_nonneg hL.le] using stretch_norm ha (L • x)
  · simpa only [norm_smul,Real.norm_of_nonneg hL.le] using unstretch_norm ha (L • x)

private theorem fine_value {x : Point} {X : ℝ → Point} (hR : 1 ≤ R)
    (hf : Rapid F) (hB : 1 ≤ B) (hT : B*T ≤ 1) (hu : Cap u T B)
    (hcu : ContinuousOn (fun s => rate (u s)) (Icc 0 T))
    (hc : 0 < c) (hL : 0 < L) (hX : Characteristic v T X)
    (ht : t ∈ Icc 0 T) (hXt : X t = x) (hx : L*‖x‖ ≤ 3*R)
    (hsize : ∀ s ∈ Icc 0 T, ‖X s‖ ≤ 3 * ‖x‖)
    (hv : ∀ s ∈ Icc 0 T, ∀ z, L*‖z‖ ≤ 10*R →
      ‖v s z - driftLin (rate (u s)) z‖ ≤ D*c/L) :
    |c * F (L • X 0) - c * F (stretch (action u t) (L • x))| ≤
      3*D*(1+slope F)*c^2*t := by
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖v s (X s) - driftLin (rate (u s)) (X s)‖ ≤ D*c/L := by
    apply hv s hs
    calc
      _ ≤ L * (3*‖x‖) := mul_le_mul_of_nonneg_left (hsize s hs) hL.le
      _ = 3 * (L*‖x‖) := by ring
      _ ≤ 10*R := by linarith
  have htrack := tracked hB hT hu hcu hX hL ht he
  rw [hXt] at htrack
  have hLip : ‖F (stretch (action u t) (L • x)) - F (L • X 0)‖ ≤
      (1+slope F) * ‖stretch (action u t) (L • x) - L • X 0‖ :=
    (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.1.differentiable (by simp) z)
      (fun z _ => (hf.le_slope z).trans (le_add_of_nonneg_left zero_le_one))
      (mem_univ _) (mem_univ _)
  rw [← mul_sub,abs_mul,abs_of_pos hc,abs_sub_comm,← Real.norm_eq_abs]
  calc
    _ ≤ c * ((1+slope F) * (3*D*c*t)) := by
      exact mul_le_mul_of_nonneg_left
        (hLip.trans (mul_le_mul_of_nonneg_left htrack (add_nonneg zero_le_one hf.slope_nonneg))) hc.le
    _ = _ := by ring

/-- The error coefficient depends only on the inserted field and its
velocity comparison constant. -/
theorem carried_explicit (hf : Shell F) (hr : 1 ≤ R) (ha : Annulus F R)
    (hi : Insertion F R D) : Carried F R (3*D*(1+slope F)) := by
  intro f T θ u B c hfout h hB hT hu hc
  obtain ⟨Q,hq,haf⟩ := hfout.annulus
  refine ⟨3*Q,by linarith,?_⟩
  intro δ hδ
  filter_upwards [eventually_gt_atTop (9*Q*R), eventually_gt_atTop (0 : ℝ),
    hi hfout h hB hT hu hc δ hδ] with L hlarge hL herr
  intro η v h' hv t ht
  have hfoil := hfout.addShell hf hL c
  obtain ⟨S,hS,hAS⟩ := hfoil.annulus
  obtain ⟨htheta,hθ⟩ := transport hfout.2.1 h hB hT hu hq haf t ht
  have heta := (transport hfoil.2.1 h' hB hT hv hS hAS t ht).1
  refine ⟨htheta,heta,?_⟩
  intro x
  obtain ⟨X,hX,hxt,hxs⟩ := curve h' hfoil.2.1 hB hT hv ht x
  have hzero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.1.le⟩
  have hlabel : η t x = f (X 0) + c * F (L • X 0) := by
    rw [← hxt]
    exact h'.conserved hX ht
  have hsize (s : ℝ) (hs : s ∈ Icc 0 T) : ‖X s‖ ≤ 3*‖x‖ := by
    simpa only [hxt] using hxs s hs t ht
  have hback : ‖x‖ ≤ 3 * ‖X 0‖ := by
    simpa only [hxt] using hxs t ht 0 hzero
  have ha' := action_small hB hT hu ht
  have htest := scale_test (x := x) hr hL ha' ha
  have hcomp := scale_label hr hL (hsize 0 hzero) hback ha
  have hfront := move_outer hq (hsize 0 hzero) hback haf
  dsimp only
  intro hn
  rcases le_or_gt (L*‖x‖) (3*R) with hsmall | hbig
  · right
    have hgap := (radius_lt hq hr hlarge hsmall).not_ge
    have hfzero : f (X 0) = 0 := by
      by_contra hne
      exact hgap (hfront hne).1
    have hθzero : θ t x = 0 := by
      by_contra hne
      exact hgap (hθ x hne).1
    have hsimp : η t x - θ t x = c * F (L • X 0) := by
      simp only [hlabel,hfzero,hθzero,sub_zero,zero_add]
    rw [hsimp] at hn ⊢
    refine ⟨?_,hsmall,?_⟩
    · by_cases hne : F (L • X 0) = 0
      · refine (htest ?_).1
        intro he
        exact hn (by simp [hne,he])
      · exact (hcomp hne).1
    · exact fine_value hr hf.1 hB hT hu (cont_rate h) hc hL hX ht hxt hsmall hsize
        (fun s hs => (herr h' hv s hs).2)
  · left
    have hsmalllabel : F (L • X 0) = 0 := by
      by_contra hne
      exact hbig.not_ge (hcomp hne).2
    have hsmalltest : F (stretch (action u t) (L • x)) = 0 := by
      by_contra hne
      exact hbig.not_ge (htest hne).2
    rw [hsmalltest,mul_zero,sub_zero] at hn ⊢
    have hout : 1 ≤ 3*Q*‖x‖ ∧ ‖x‖ ≤ 3*Q := by
      by_cases hθx : θ t x = 0
      · apply hfront
        intro he
        exact hn (by simp [hlabel,hsmalllabel,hθx,he])
      · exact hθ x hθx
    exact ⟨hout.1,hout.2,(herr h' hv t ht).1 x hbig.le⟩

end Tracking

/-- The first correction is computed in the true Euler flow. Every
nonzero discrepancy has a specified radial location and size. -/
theorem carry {F : Field} {R D : ℝ} (hf : Shell F) (hr : 1 ≤ R)
    (ha : Annulus F R) (hd : 0 < D) (hi : Insertion F R D) :
    ∃ C : ℝ, 0 < C ∧ Carried F R C :=
  ⟨3*D*(1+slope F), mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg zero_lt_one hf.1.slope_nonneg),
    Tracking.carried_explicit hf hr ha hi⟩

end LogEuler.Plane.Pulse
