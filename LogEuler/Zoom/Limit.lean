/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Compare
public import LogEuler.Zoom.Dilation
public import LogEuler.Zoom.Test
public import LogEuler.Zoom.Speed
public import LogEuler.Zoom.One
public import LogEuler.Powers
public import LogEuler.Tail.Continuation

/-! Smooth Euler motion at high frequencies for the two exact multiplier families. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {f : Field} {T : ℝ}
  {θ : History} {u : ℝ → Point → Point}

/-- A comparison which bounds every shorter solution gives existence up to
the requested endpoint, including the endpoint itself. -/
private theorem reach (ht : 0 < T) (hf : Rapid f) (hth : Local m ∧ Continues m)
    {B : ℝ} (hb : ∀ {S η v}, Closed m f S η v → S ≤ T →
      ∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (η t) x‖ ≤ B) :
    ∃ η v, Closed m f T η v := by
  by_cases h : ∃ η v, ∀ S : ℝ, 0 < S → Closed m f S η v
  · obtain ⟨η,v,hη⟩ := h
    exact ⟨η,v,hη T ht⟩
  obtain ⟨S,hS,η,v,hη,-,hbig⟩ := Continues.maximal hth.2 hth.1 hf h
  rcases lt_or_ge T S with hts | hst
  · exact ⟨η,v,hη T ⟨ht,hts⟩⟩
  obtain ⟨t,ht',x,hx⟩ := hbig B
  obtain ⟨r,htr,hrs⟩ := exists_between ht'.2
  exact (hx.not_ge (hb (hη r ⟨ht'.1.trans_lt htr, hrs⟩) (hrs.le.trans hst)
    t ⟨ht'.1,htr.le⟩ x)).elim

theorem shadow (hm : Higher.Slowly m)
    (hb : ∀ L : ℝ, 0 < L → SymbolBound (normalized m L))
    (hs : Speed m) (hv : MassSpeed m) (hth : Local m ∧ Continues m) : Shadows m := by
  intro f T θ u h hf ε he
  have hOne (R : ℝ) (hr : 0 < R) : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ L : ℝ in atTop, SpeedOneAt (normalized m L) R C := by
    obtain ⟨C,hC,hcover⟩ := hs R hr
    refine ⟨C,hC,?_⟩
    filter_upwards [hcover,eventually_gt_atTop (0:ℝ)] with L hl hL
    exact SpeedAt.one hl (hb L hL)
  have hslab : TestSlab m := test_slab hb hOne
    (fun hg hw _ hε => test_one (Slowly.test hm) hb hg hw hε)
  obtain ⟨R,hr,hz',hbox⟩ := common_box h hf hb hv
  obtain ⟨A,hA,hRef⟩ := reference h
  obtain ⟨C,hC,hctrl⟩ := hOne R hr
  let α := 1/(2*(C+1))
  have hα : 0 < α := by unfold α; positivity
  have ha : α ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*(C+1))).mpr (by linarith)
  have hscale : C*α ≤ 1/2 := by
    unfold α
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  let k := (2*A*exp ((A+1)*T)+1) / α
  have hA' := zero_lt_one.trans_le hA
  have hk : 0 < k := by unfold k; positivity
  have himp : 2*A*exp ((A+1)*T) / k < α := by
    rw [div_lt_iff₀ hk, mul_comm α]
    unfold k
    rw [div_mul_cancel₀ _ hα.ne']
    exact lt_add_one _
  let δ := min 1 ε / exp (k*T)
  have hd : 0 < δ := div_pos (lt_min zero_lt_one he) (exp_pos _)
  have hbound : δ*exp (k*T) = min 1 ε := div_mul_cancel₀ _ (exp_pos _).ne'
  have hsmall := hbound.trans_le (min_le_left _ _)
  have he' := hbound.trans_le (min_le_right _ _)
  have h₀ : Rapid f := h.2.1 ▸ h.rapid_at (t := 0) ⟨le_rfl,h.1.le⟩
  filter_upwards [hbox,hctrl,hslab hf h (δ/2) (half_pos hd),eventually_gt_atTop (0:ℝ)]
    with L hz hc ht hL
  have hM := hm.1 _ hL
  have clos {S η v} (hh : Closed (normalized m L) f S η v) (hle : S ≤ T) :=
    compare hh h hle (hb L hL) hc hA hRef hd hk hsmall hα ha hscale himp (hz hh hle) hz' ht
  have bnd {S η v} (hh : Closed (normalized m L) f S η v) (hle : S ≤ T)
      (t : ℝ) (ht' : t ∈ Icc 0 S) (x : Point) : ‖fderiv ℝ (η t) x‖ ≤ A+1 := by
    have hx := ((clos hh hle t ht').1 x).2.trans hsmall
    have hrx := (hRef t (Icc_subset_Icc_right hle ht')).1 x
    exact le_trans (sub_le_iff_le_add.mp
      ((norm_sub_norm_le _ _).trans hx)) (by linarith)
  obtain ⟨η,v,hh⟩ := reach h.1 h₀ (normalized_theory hL hM hth) bnd
  refine ⟨η,v,(dilation hL hM).mpr hh,fun t hs' x => ?_⟩
  obtain ⟨hf',hu'⟩ := clos hh le_rfl t hs'
  exact ⟨by simpa only [Real.norm_eq_abs] using (hf' x).1.trans he',
    (hu' x).1.trans he',(hf' x).2.trans he',(hu' x).2.trans he'⟩

variable {p : ℝ}

theorem log_bound (hp : 0 < p) (L : ℝ) (hL : 0 < L) :
    SymbolBound (normalized (logPower p) L) := by
  refine Slowly.bound (Higher.log_slow hp) (fun x => ?_) ?_ hL
  · simp only [logPower, single, neg_sq]
  · simp [logPower, single, zero_rpow hp.ne']

theorem double_bound (hp : 0 < p) (L : ℝ) (hL : 0 < L) :
    SymbolBound (normalized (doublePower p) L) := by
  refine Slowly.bound (Higher.double_slow hp) (fun x => ?_) ?_ hL
  · simp only [doublePower, single, neg_sq]
  · simp [doublePower, single, zero_rpow hp.ne']

theorem log_shadow (hp : 0 < p) : Shadows (logPower p) :=
  shadow (Higher.log_slow hp) (log_bound hp) (log_speed hp) (log_mass hp) (logPower_theory hp)

theorem double_shadow (hp : 0 < p) : Shadows (doublePower p) :=
  shadow (Higher.double_slow hp) (double_bound hp) (double_speed hp) (double_mass hp)
    (doublePower_theory hp)

end LogEuler.Plane.Zoom
