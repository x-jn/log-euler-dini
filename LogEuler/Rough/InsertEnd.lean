/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCompare

/-! Closing the trial without a positive-time smallness assumption. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S a η τ ε R L A D w e : ℝ} {f g F : Field}
  {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {l N j : ℕ}

theorem net_controls {d : ℝ} (h : Net u v S ε) (hs : ContDiff ℝ ∞ (v S))
    (ht : ContDiff ℝ ∞ (u S)) (hd : ε ≤ d) :
    Gain u v S ε ∧ OneBound (v S - u S) (strain v S - strain u S + d) := by
  have h₁ := h.2.1.1
  rw [center_sub hs ht] at h₁
  exact ⟨h.1,bound_mono h₁ (add_le_add le_rfl hd)⟩

theorem BoundedBands.endpoint (hb : BoundedBands m T f F u R A)
    (hs : Exterior m T f θ u) (hm : Enhanced m) (hw : SmoothAway m a T f F θ u)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (he : 4*d ≤ ε) (h4 : 4*d ≤ 1/4)
    (hlo : ∀ t ∈ Icc 0 T, 4*d ≤ exp (-24*t)*exp (-4*action u t))
    (hc : Cone d η τ) (hτ : 0 < τ) (hη : η ∈ Ioc 0 1) (h : Template η F)
    (hR : 1 ≤ R) (hA : 0 < A) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
      Trial m T f (packet m F l N) u U S ψ v Φ → Net u v S ε := by
  have hT := hs.1.1
  let e := min 1 (τ/(2*T))
  have hep : 0 < e := by unfold e; positivity
  have het : 2*e*T ≤ τ := by
    rw [show 2*e*T = e*(2*T) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2*T)).mp (min_le_right _ _)
  let b := min d (e/3)
  have hbp : 0 < b := by unfold b; positivity
  have hbe : 3*b ≤ e := by linarith [show b ≤ e/3 from min_le_right _ _]
  obtain ⟨_,_,hw'⟩ := hw
  filter_upwards [hb.axes hm hR hA hbp,hw' 0 b hbp,
    hb.total hs hm hc hd hd1 hη h hR hep (min_le_left _ _) het] with l hl hl' hl''
  filter_upwards [hl,hl',hl''] with N hn hn' hn''
  intro U S ψ v Φ ht
  have hS : S ∈ Icc 0 S := ⟨ht.2.2.1.1,le_rfl⟩
  have bi : Bias u v S e := by
    intro t ht' x
    have hts : t ∈ Icc 0 S := ⟨ht'.1.le,ht'.2⟩
    obtain ⟨hr,_,_,hp,_⟩ := hn' ht t hts
    obtain ⟨hg,heq,_⟩ := ht.decompose hs hm hts hr
    have hax := (hn ht t hts).perturb hp (wind_smooth hm hr) (wind_smooth hm hg)
    rw [← heq] at hax
    exact ⟨(neg_le_neg hbe).trans (hax.2 x).1,(hax.2 x).2.trans hbe⟩
  obtain ⟨hr,_,_,hp,_⟩ := hn' ht S hS
  obtain ⟨hg,heq,hcen⟩ := ht.decompose hs hm hS hr
  have hST := ht.hT hS
  exact compare_parts hST.1 (hs.action_nonneg hST) hd hd1 he h4 (hlo S hST)
    (hn'' ht bi) (min_le_left _ _) (wind_smooth hm hr) (wind_smooth hm hg)
    hp (hn ht S hS) heq hcen

theorem axis_of_sign {p q : VectorField} (h : AxisBounds (q-p) ε)
    (hq : ContDiff ℝ ∞ q) (hp : ContDiff ℝ ∞ p) (hz : (q 0).2 = (p 0).2)
    {y : ℝ} (hy : 0 < y) : (p (0,y)).2/y ≤ (q (0,y)).2/y + ε := by
  let G := fun z : ℝ => ((q-p) (0,z)).2
  let D := fun z : ℝ => (fderiv ℝ (q-p) (0,z) (0,1)).2
  have hd (z : ℝ) : HasDerivAt G (D z) z :=
    (((hq.sub hp).differentiable (by simp) (0,z)).hasFDerivAt.snd.comp_hasDerivAt
      (f := fun x => ((0:ℝ),x)) z ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)))
  obtain ⟨z,_,hs⟩ := exists_hasDerivAt_eq_slope G D hy
    (continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)).continuousOn (fun z _ => hd z)
  have hh : -ε ≤ D z := (h.2 (0,z)).1
  have h0 : G 0 = 0 := sub_eq_zero.mpr hz
  rw [hs,h0,sub_zero,sub_zero] at hh
  change -ε ≤ ((q (0,y)).2-(p (0,y)).2)/y at hh
  rw [sub_div] at hh
  linarith

end LogEuler.Plane.Rough.Insert
