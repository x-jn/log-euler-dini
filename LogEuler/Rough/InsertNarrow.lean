/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertBounds
public import LogEuler.Rough.InsertSymmetry
import LogEuler.Feed.Compare
import LogEuler.Axis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Coordinate ratios along trajectories close to the origin. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S t : ℝ} {f g : Field} {θ ψ : History} {u v : Wind}
  {Φ : Saddle.Flow}

private theorem velocity_jet (h : Closed m f T θ u) :
    ContinuousOn (fun p : ℝ × Point => fderiv ℝ (u p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have hd := h.2.2.2.1.continuousOn_fderivWithin
    ((uniqueDiffOn_Icc h.1).prod uniqueDiffOn_univ) (by simp)
  refine (hd.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ Point))).congr ?_
  rintro ⟨t, x⟩ hp
  have hs := ((h.2.2.2.1.differentiableOn (by simp)) (t,x) hp).hasFDerivWithinAt
  exact (hs.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    (Eventually.of_forall fun y => ⟨hp.1, mem_univ y⟩)).fderiv

theorem Exterior.strain_continuous (he : Exterior m T f θ u) :
    ContinuousOn (strain u) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => fderiv ℝ (u t) 0) (Icc 0 T) :=
    (velocity_jet he.1).comp' (f := fun t => (t,0)) (by fun_prop) (fun _ ht => ⟨ht, mem_univ _⟩)
  exact (hc.clm_apply (continuousOn_const (c := ((0,1) : Point)))).snd

theorem Exterior.action_nonneg (he : Exterior m T f θ u) (ht : t ∈ Icc 0 T) :
    0 ≤ action u t :=
  intervalIntegral.integral_nonneg ht.1 fun z hz => he.sign z (Icc_subset_Icc_right ht.2 hz)

private theorem sub_apply (A B : Point →L[ℝ] Point) (x : Point) : (A-B) x = A x - B x := rfl

private theorem diagonal_abs {A : Point →L[ℝ] Point} {e : ℝ} (hA : ‖A‖ ≤ e) :
    |(A (1,0)).1| ≤ e ∧ |(A (0,1)).2| ≤ e := by
  constructor
  · simpa [Prod.norm_def] using
      (norm_fst_le (A (1,0))).trans (A.le_of_opNorm_le hA (1,0))
  · simpa [Prod.norm_def] using
      (norm_snd_le (A (0,1))).trans (A.le_of_opNorm_le hA (0,1))

/-- Uniformity in time follows from continuity of the spatial differential on
a compact cylinder, including the two time faces. -/
theorem Exterior.closeToAxis (he : Exterior m T f θ u) (hm : Enhanced m)
    {e : ℝ} (he0 : 0 < e) : ∃ r > 0, CloseToAxis u T r e := by
  have hc := (isCompact_Icc.prod (isCompact_closedBall (0:Point) 1)).uniformContinuousOn_of_continuous
    ((velocity_jet he.1).mono (prod_mono (Subset.refl _) (subset_univ _)))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc e he0
  refine ⟨min 1 (δ/2),lt_min zero_lt_one (half_pos hδ),?_⟩
  intro t ht x hx
  have hb : ‖fderiv ℝ (u t) x - fderiv ℝ (u t) 0‖ ≤ e := by
    have hb₀ : (0 : Point) ∈ Metric.closedBall (0:Point) 1 := by simp
    have hbx := mem_closedBall_zero_iff.mpr (hx.trans (min_le_left 1 (δ/2)))
    have hd' : dist (t,x) (t,(0:Point)) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      exact (hx.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    rw [← dist_eq_norm]
    exact (hd (t,x) ⟨ht,hbx⟩ (t,0) ⟨ht,hb₀⟩ hd').le
  have hdiv : (fderiv ℝ (u t) 0 (1,0)).1 = -strain u t :=
    add_eq_zero_iff_eq_neg.mp ((he.1.2.2.2.2.2 t ht).2.1.divergence_of_bound
      hm.symb (he.1.rapid_at ht).moments 0)
  have hh := diagonal_abs hb
  simp only [sub_apply, Prod.fst_sub, Prod.snd_sub, hdiv, sub_neg_eq_add] at hh
  exact hh

private theorem axis_slope {F D : ℝ → ℝ} (hd : ∀ z, HasDerivAt F (D z) z)
    (h₀ : F 0 = 0) {z : ℝ} (hz : z ≠ 0) :
    ∃ c : ℝ, |c| ≤ |z| ∧ F z / z = D c := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  rcases lt_or_gt_of_ne hz with hp | hp
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F D hp hc.continuousOn (fun x _ => hd x)
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_neg hc.2, abs_of_neg hp]
      exact neg_le_neg hc.1.le
    · rw [h₀, zero_sub, zero_sub, neg_div_neg_eq] at he
      exact he.symm
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F D hp hc.continuousOn (fun x _ => hd x)
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_pos hc.1, abs_of_pos hp]
      exact hc.2.le
    · rw [h₀, sub_zero, sub_zero] at he
      exact he.symm

private theorem axis_ratios {w : VectorField} {x : Point} {r A e : ℝ}
    (hd : Differentiable ℝ w) (ha : ∀ y, (w (0,y)).1 = 0 ∧ (w (y,0)).2 = 0)
    (hb : ∀ y, ‖y‖ ≤ r →
      (-3 ≤ (fderiv ℝ w y (1,0)).1 + A ∧ (fderiv ℝ w y (1,0)).1 + A ≤ 2*e) ∧
      (-2*e ≤ (fderiv ℝ w y (0,1)).2 - A ∧ (fderiv ℝ w y (0,1)).2 - A ≤ 3))
    (hx : ‖x‖ ≤ r) (h₁ : x.1 ≠ 0) (h₂ : x.2 ≠ 0) :
    (-3 ≤ (w x).1/x.1 + A ∧ (w x).1/x.1 + A ≤ 2*e) ∧
    (-2*e ≤ (w x).2/x.2 - A ∧ (w x).2/x.2 - A ≤ 3) := by
  have hd₁ (c : ℝ) : HasDerivAt (fun z : ℝ => (w (z,x.2)).1)
      (fderiv ℝ w (c,x.2) (1,0)).1 c := by
    have hh : HasDerivAt (fun z : ℝ => w (z,x.2)) (fderiv ℝ w (c,x.2) (1,0)) c :=
      (hd _).hasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => (z,x.2)) c
        ((hasDerivAt_id' c).prodMk (hasDerivAt_const _ _))
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt c hh
  have hd₂ (c : ℝ) : HasDerivAt (fun z : ℝ => (w (x.1,z)).2)
      (fderiv ℝ w (x.1,c) (0,1)).2 c := by
    have hh : HasDerivAt (fun z : ℝ => w (x.1,z)) (fderiv ℝ w (x.1,c) (0,1)) c :=
      (hd _).hasFDerivAt.comp_hasDerivAt (f := fun z : ℝ => (x.1,z)) c
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' c))
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt c hh
  obtain ⟨a,ha',hα⟩ := axis_slope hd₁ (ha x.2).1 h₁
  obtain ⟨b,hb',hβ⟩ := axis_slope hd₂ (ha x.1).2 h₂
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hx
  have hax : ‖(a,x.2)‖ ≤ r := by simpa [Prod.norm_def] using And.intro (ha'.trans hx.1) hx.2
  have hbx : ‖(x.1,b)‖ ≤ r := by simpa [Prod.norm_def] using And.intro hx.1 (hb'.trans hx.2)
  rw [hα,hβ]
  exact ⟨(hb _ hax).1, (hb _ hbx).2⟩

private theorem Trial.diagonal (ht : Trial m T f g u U S ψ v Φ) (he : Exterior m T f θ u)
    (hm : Enhanced m) {e r : ℝ} (he1 : e ≤ 1) (hr : CloseToAxis u T r e) (hb : Bias u v S e)
    (hts : t ∈ Ioc 0 S) (y : Point) (hy : ‖y‖ ≤ r) :
    (-3 ≤ (fderiv ℝ (v t) y (1,0)).1 + strain u t ∧
      (fderiv ℝ (v t) y (1,0)).1 + strain u t ≤ 2*e) ∧
    (-2*e ≤ (fderiv ℝ (v t) y (0,1)).2 - strain u t ∧
      (fderiv ℝ (v t) y (0,1)).2 - strain u t ≤ 3) := by
  have hU := ht.hU (Ioc_subset_Icc_self hts)
  have hT := ht.hT (Ioc_subset_Icc_self hts)
  have hu := ((he.1.2.2.2.2.2 t hT).2.1.smooth_of_bound hm.symb
    (he.1.rapid_at hT).moments).differentiable (by simp) y
  have hv := ((ht.1.2.2.2.2.2 t hU).2.1.smooth_of_bound hm.symb
    (ht.1.rapid_at hU).moments).differentiable (by simp) y
  have hx := hb t hts y
  have hz := diagonal_abs ((ht.bound t hts).2 y)
  rw [fderiv_sub hv hu] at hx hz
  simp only [sub_apply, Prod.fst_sub, Prod.snd_sub] at hx hz
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hz₁,hz₂⟩ := hz
  obtain ⟨hu₁,hu₂⟩ := hr t hT y hy
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [(abs_le.mp hu₁).1, (abs_le.mp hz₁).1, he1]
  · linarith only [(abs_le.mp hu₁).2, hx₂]
  · linarith only [(abs_le.mp hu₂).1, hx₁]
  · linarith only [(abs_le.mp hu₂).2, (abs_le.mp hz₂).2, he1]

private theorem ratio_pos {a b : ℝ} (ha : a ≠ 0)
    (hp : 0 < b ↔ 0 < a) (hn : b < 0 ↔ a < 0) : 0 < b/a := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact div_pos_of_neg_of_neg (hn.mpr h) h
  · exact div_pos (hp.mpr h) h

/-- The logarithm is taken separately at the two endpoints. Its derivative is
valid on either side of zero, and the ratio is positive by transport of signs. -/
private theorem log_compare {X D A B : ℝ → ℝ} {x l L : ℝ}
    (hS : 0 ≤ S) (hx : x ≠ 0) (h₀ : X 0 = x)
    (hp : ∀ t ∈ Icc 0 S, 0 < X t / x)
    (hc : ContinuousOn X (Icc 0 S)) (hd : ∀ t ∈ Ioo 0 S, HasDerivAt X (D t) t)
    (ha : ContinuousOn A (Icc 0 S)) (ha₀ : A 0 = 0)
    (had : ∀ t ∈ Ioo 0 S, HasDerivAt A (B t) t)
    (hb : ∀ t ∈ Ioo 0 S, l ≤ D t / X t + B t ∧ D t / X t + B t ≤ L) :
    exp (-A S + l*S) ≤ X S/x ∧ X S/x ≤ exp (-A S + L*S) := by
  rcases hS.eq_or_lt with hS | hS
  · rw [← hS]
    simp [h₀, ha₀, hx]
  have hn (t : ℝ) (ht : t ∈ Icc 0 S) : X t ≠ 0 := by
    intro h
    have h' := hp t ht
    rw [h, zero_div] at h'
    exact lt_irrefl _ h'
  let F := fun t => log (X t) + A t
  let d := fun t => D t / X t + B t
  have hF : ContinuousOn F (Icc 0 S) := (hc.log hn).add ha
  have hdF (t : ℝ) (ht : t ∈ Ioo 0 S) : HasDerivAt F (d t) t :=
    ((hd t ht).log (hn t (Ioo_subset_Icc_self ht))).add (had t ht)
  obtain ⟨t,ht,hm⟩ := exists_hasDerivAt_eq_slope F d hS hF hdF
  rw [sub_zero, eq_div_iff hS.ne'] at hm
  unfold F d at hm
  rw [h₀, ha₀] at hm
  have hs : S ∈ Icc 0 S := ⟨hS.le,le_rfl⟩
  rw [← log_le_log_iff (exp_pos _) (hp S hs), ← log_le_log_iff (hp S hs) (exp_pos _),
    log_exp, log_exp, log_div (hn S hs) hx]
  constructor
  · linarith only [hm, mul_le_mul_of_nonneg_right (hb t ht).1 hS.le]
  · linarith only [hm, mul_le_mul_of_nonneg_right (hb t ht).2 hS.le]

/-- Componentwise deformation at the trial endpoint. The perturbation's
one-sided bias yields the small errors in the two favorable directions. -/
theorem Trial.narrow (ht : Trial m T f g u U S ψ v Φ) (he : Exterior m T f θ u)
    (hm : Enhanced m) (ho : OddOdd g) {τ e r : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (he2 : 2*e*T ≤ τ) (hr : CloseToAxis u T r e) (hb : Bias u v S e)
    {x : Point} (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0)
    (hx : ∀ t ∈ Icc 0 S, ‖Φ 0 x t‖ ≤ r) : Narrow u S τ x (Φ 0 x S) := by
  have hS := ht.2.2.1.1
  have hSU := ht.2.2.1.2
  have hST := hSU.trans ht.2.1
  have hτ : 2*e*S ≤ τ :=
    (mul_le_mul_of_nonneg_left hST (by positivity : 0 ≤ 2*e)).trans he2
  have ho' : OddOdd (f+g) := by
    intro a b
    simp only [Pi.add_apply, (he.odd a b).1, (he.odd a b).2, (ho a b).1, (ho a b).2]
    constructor <;> ring
  have h₀ : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl, ht.1.1.le⟩
  obtain ⟨hX,hX₀⟩ := ht.tracks.1 0 h₀ x
  have hsign (t : ℝ) (h : t ∈ Icc 0 S) :=
    flow_sign hm ht.1 ho' ht.tracks h₀ (ht.hU h) x
  have hpos₁ (t : ℝ) (h : t ∈ Icc 0 S) : 0 < (Φ 0 x t).1 / x.1 :=
    ratio_pos h1 (hsign t h).1.1 (hsign t h).1.2.1
  have hpos₂ (t : ℝ) (h : t ∈ Icc 0 S) : 0 < (Φ 0 x t).2 / x.2 :=
    ratio_pos h2 (hsign t h).2.1 (hsign t h).2.2.1
  have hvel (t : ℝ) (h : t ∈ Ioo 0 S) :
      (-3 ≤ (v t (Φ 0 x t)).1 / (Φ 0 x t).1 + strain u t ∧
        (v t (Φ 0 x t)).1 / (Φ 0 x t).1 + strain u t ≤ 2*e) ∧
      (-2*e ≤ (v t (Φ 0 x t)).2 / (Φ 0 x t).2 - strain u t ∧
        (v t (Φ 0 x t)).2 / (Φ 0 x t).2 - strain u t ≤ 3) := by
    have hs := Ioo_subset_Icc_self h
    have hu := ht.hU hs
    have hd := ((ht.1.2.2.2.2.2 t hu).2.1.smooth_of_bound hm.symb
      (ht.1.rapid_at hu).moments).differentiable (by simp)
    exact axis_ratios hd (axes hm ht.1 ho' hu)
      (ht.diagonal he hm he1 hr hb (Ioo_subset_Ioc_self h)) (hx t hs)
      (mt (hsign t hs).1.2.2.mp h1) (mt (hsign t hs).2.2.2.mp h2)
  have hc := hX.1.mono (Icc_subset_Icc_right hSU)
  have hreg : ContinuousOn (action u) (Icc 0 S) ∧
      ∀ t ∈ Ioo 0 S, HasDerivAt (action u) (strain u t) t :=
    Feed.primitive (he.strain_continuous.mono (Icc_subset_Icc_right hST))
  have ha₀ : action u 0 = 0 := by simp [action]
  have hfirst := log_compare (X := fun t => (Φ 0 x t).1)
    (D := fun t => (v t (Φ 0 x t)).1) (l := -3) (L := 2*e) hS h1
    (congrArg Prod.fst hX₀) hpos₁ hc.fst
    (fun t h => hX.first_derivative t ⟨h.1,h.2.trans_le hSU⟩) hreg.1 ha₀ hreg.2
    (fun t h => (hvel t h).1)
  have hsecond := log_compare (X := fun t => (Φ 0 x t).2)
    (D := fun t => (v t (Φ 0 x t)).2) (A := fun t => -action u t)
    (B := fun t => -strain u t) (l := -2*e) (L := 3) hS h2
    (congrArg Prod.snd hX₀) hpos₂ hc.snd
    (fun t h => hX.second_derivative t ⟨h.1,h.2.trans_le hSU⟩)
    hreg.1.neg (by rw [ha₀,neg_zero]) (fun t h => (hreg.2 t h).neg)
    (fun t h => (hvel t h).2)
  rw [neg_neg] at hsecond
  exact ⟨(exp_le_exp.mpr (by linarith)).trans hfirst.1,
    hfirst.2.trans (exp_le_exp.mpr (by linarith only [hτ])),
    (exp_le_exp.mpr (by linarith only [hτ])).trans hsecond.1, hsecond.2⟩

end LogEuler.Plane.Rough.Insert
