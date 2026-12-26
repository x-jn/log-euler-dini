/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertBounds
public import LogEuler.Rough.InsertSymmetry
import all LogEuler.Axis
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform distortion in a smooth perturbation test

The reference velocity is Lipschitz on its entire slab. The perturbation
bound is only used at strictly positive times. Applying the scalar comparison
on the interval between two observations gives the factor exp(B |s-t|) even
when one of these times is zero or the trial has length zero.
-/
@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S t s B : ℝ} {f g : Field} {θ ψ : History}
  {u v : Wind} {Φ : Saddle.Flow}

private theorem wind_diff (h : Closed m f T θ u) (ht : t ∈ Icc 0 T) :
    Differentiable ℝ (u t) := by
  have hd : ContDiff ℝ ∞ (u t) := h.2.2.2.1.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,mem_univ _⟩)
  exact hd.differentiable (by simp)

/-- The bound is independent of the inserted field and of both trial times.
The positive-time condition remains explicit in the conclusion. -/
theorem Exterior.gradient_bound (he : Exterior m T f θ u) (hm : Enhanced m) :
    ∃ B : ℝ, 0 < B ∧ ∀ {g U S ψ v Φ}, Trial m T f g u U S ψ v Φ →
      ∀ t ∈ Ioc 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ B := by
  obtain ⟨L,hL,hl⟩ := hm.separates he.1
  refine ⟨2+L,by positivity,?_⟩
  intro g U S ψ v Φ h t ht x
  have hT := h.hT (Ioc_subset_Icc_self ht)
  have hU := h.hU (Ioc_subset_Icc_self ht)
  have hu : LipschitzWith ⟨L,hL⟩ (u t) := by
    refine LipschitzWith.of_dist_le_mul (fun y z => ?_)
    rw [dist_eq_norm,dist_eq_norm]
    exact hl t hT y z
  have hd := (h.bound t ht).2 x
  rw [fderiv_sub (wind_diff h.1 hU x) (wind_diff he.1 hT x)] at hd
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add hd (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hu))

private theorem between_ordered {Y D : ℝ → ℝ}
    (hc : ContinuousOn Y (Icc 0 S)) (hd : ∀ r ∈ Ioo 0 S, HasDerivAt Y (D r) r)
    (hb : ∀ r ∈ Ioo 0 S, |D r| ≤ B * |Y r|)
    (ht : t ∈ Icc 0 S) (hs : s ∈ Icc 0 S) (hts : t ≤ s) :
    |Y s| ≤ exp (B * (s-t)) * |Y t| ∧ |Y t| ≤ exp (B * (s-t)) * |Y s| := by
  have hc' : ContinuousOn (fun r => Y (t+r)) (Icc 0 (s-t)) := by
    refine hc.comp (continuousOn_const.add continuousOn_id) ?_
    intro r hr
    exact ⟨add_nonneg ht.1 hr.1,by linarith only [hr.2,hs.2]⟩
  have hm (r : ℝ) (hr : r ∈ Ioo 0 (s-t)) : t+r ∈ Ioo 0 S :=
    ⟨add_pos_of_nonneg_of_pos ht.1 hr.1,by linarith only [hr.2,hs.2]⟩
  have hd' (r : ℝ) (hr : r ∈ Ioo 0 (s-t)) :
      HasDerivAt (fun z => Y (t+z)) (D (t+r)) r := by
    simpa only [Function.comp_def,mul_one] using
      (hd _ (hm r hr)).comp r ((hasDerivAt_id' r).const_add t)
  have h := (scalar_distortion (D := fun r => D (t+r)) hc' hd'
    (fun r hr => hb _ (hm r hr)) (right_mem_Icc.mpr (sub_nonneg.mpr hts))).2
  simpa only [add_zero,show t+(s-t) = s by ring] using h

private theorem between {Y D : ℝ → ℝ}
    (hc : ContinuousOn Y (Icc 0 S)) (hd : ∀ r ∈ Ioo 0 S, HasDerivAt Y (D r) r)
    (hb : ∀ r ∈ Ioo 0 S, |D r| ≤ B * |Y r|)
    (ht : t ∈ Icc 0 S) (hs : s ∈ Icc 0 S) :
    |Y s| ≤ exp (B * |s-t|) * |Y t| := by
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (between_ordered hc hd hb ht hs h).1
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact (between_ordered hc hd hb hs ht h).2

/-- The same distortion estimate holds for each distance to an axis.
No velocity derivative estimate is required at the initial time. -/
theorem Trial.coordinate_distortion (h : Trial m T f g u U S ψ v Φ)
    (hm : Enhanced m) (ho : OddOdd (f+g)) (hB : 0 ≤ B)
    (hb : ∀ r ∈ Ioc 0 S, ∀ x, ‖fderiv ℝ (v r) x‖ ≤ B)
    (ht : t ∈ Icc 0 S) (hs : s ∈ Icc 0 S) (x : Point) :
    |(Φ t x s).1| ≤ exp (B * |s-t|) * |x.1| ∧
    |(Φ t x s).2| ≤ exp (B * |s-t|) * |x.2| := by
  obtain ⟨hp,he⟩ := h.tracks.1 t (h.hU ht) x
  have hi (r : ℝ) (hr : r ∈ Ioo 0 S) : r ∈ Ioo 0 U :=
    ⟨hr.1,hr.2.trans_le h.2.2.1.2⟩
  have hx : Characteristic v S (Φ t x) :=
    ⟨hp.1.mono (Icc_subset_Icc_right h.2.2.1.2),fun r hr => hp.2 r (hi r hr)⟩
  have hl (r : ℝ) (hr : r ∈ Ioo 0 S) (y z : Point) : ‖v r y - v r z‖ ≤ B * ‖y-z‖ :=
    (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => wind_diff h.1 (Ioo_subset_Icc_self (hi r hr)) w)
      (fun w _ => hb r ⟨hr.1,hr.2.le⟩ w) (mem_univ z) (mem_univ y)
  have ha (r : ℝ) (hr : r ∈ Ioo 0 S) := axes hm h.1 ho (Ioo_subset_Icc_self (hi r hr))
  have h₁ (r : ℝ) (hr : r ∈ Ioo 0 S) :
      |(v r (Φ t x r)).1| ≤ B * |(Φ t x r).1| := by
    have hd := (norm_fst_le _).trans (hl r hr (Φ t x r) (0,(Φ t x r).2))
    rw [Prod.fst_sub,(ha r hr _).1,sub_zero,Real.norm_eq_abs] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) hB)
  have h₂ (r : ℝ) (hr : r ∈ Ioo 0 S) :
      |(v r (Φ t x r)).2| ≤ B * |(Φ t x r).2| := by
    have hd := (norm_snd_le _).trans (hl r hr (Φ t x r) ((Φ t x r).1,0))
    rw [Prod.snd_sub,(ha r hr _).2,sub_zero,Real.norm_eq_abs] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) hB)
  simpa only [he] using And.intro
    (between hx.1.fst hx.first_derivative h₁ ht hs)
    (between hx.1.snd hx.second_derivative h₂ ht hs)

theorem Exterior.distortion (he : Exterior m T f θ u) (hm : Enhanced m) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {g U S ψ v Φ}, Trial m T f g u U S ψ v Φ →
      OddOdd g → Distort Φ S D := by
  obtain ⟨B,hB,hb⟩ := he.gradient_bound hm
  refine ⟨exp (B*T),one_le_exp (mul_nonneg hB.le he.1.1.le),?_⟩
  intro g U S ψ v Φ h hg t ht s hs x
  have ho : OddOdd (f+g) := by
    intro a b
    constructor <;> simp only [Pi.add_apply,(he.odd a b).1,(he.odd a b).2,(hg a b).1,(hg a b).2,
      neg_add]
  obtain ⟨hx,hy⟩ := h.coordinate_distortion hm ho hB.le (hb h) ht hs x
  have hst : |s-t| ≤ T := abs_le.mpr
    ⟨by linarith [(h.hT ht).2,hs.1],by linarith [(h.hT hs).2,ht.1]⟩
  have hb' := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hB.le)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (hx.trans (mul_le_mul hb' ((Real.norm_eq_abs _).symm.le.trans (norm_fst_le x))
      (abs_nonneg _) (exp_pos _).le))
    (hy.trans (mul_le_mul hb' ((Real.norm_eq_abs _).symm.le.trans (norm_snd_le x))
      (abs_nonneg _) (exp_pos _).le))

end LogEuler.Plane.Rough.Insert
