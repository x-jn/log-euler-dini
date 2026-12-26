/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertTotals
public import LogEuler.Rough.InsertPieces
public import LogEuler.Rough.CompletionBasic

/-! Signed velocity control and comparison on the expanding axis. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S a η τ ε R L A D w e : ℝ} {f g F : Field}
  {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {l N j : ℕ}

theorem BoundedBands.axes (hb : BoundedBands m T f F u R A)
    (hm : Enhanced m) (hR : 1 ≤ R) (hA : 0 < A) (he : 0 < e) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
      Trial m T f (packet m F l N) u U S ψ v Φ →
      ∀ t ∈ Icc 0 S, AxisBounds (wind m (group m F l N Φ t)) e := by
  filter_upwards [hb,hm.sum_band hR hA he,eventually_gt_atTop 0] with l hbl hsum hl
  filter_upwards [hbl,hsum,effective_scales hm hR one_pos hl] with N hn hp hc
  intro U S ψ v Φ ht t hts
  let b := fun j => band m F l N Φ j t
  have hh := hn ht t hts
  have hr (j : ℕ) (hj : j < N) : Rapid (b j) := (hh j hj).1
  have hvel (j) (hj : j < N) := wind_velocity hm (hr j hj)
  have hpos (j) (hj : j < N) : 0 ≤ center (wind m (b j)) := by
    obtain ⟨hf,ho,ha,hg,_⟩ := hh j hj
    simpa only [sub_self,zero_mul] using ((hc j) hf ho ha hg (hvel j hj)).2.1
  obtain ⟨hu,h1,h2⟩ := hp hr (fun j hj => (hh j hj).2.1)
    (fun j hj => (hh j hj).2.2.2.1) hvel (fun j hj => (hh j hj).2.2.2.2) hpos
  change AxisBounds (wind m (∑ j ∈ Finset.range N, b j)) e
  rw [wind_sum hm hr]
  exact ⟨hu,fun x => ⟨h1 x,h2 x⟩⟩

theorem BoundedBands.small (hb : BoundedBands m T f F u R A)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hs : Strict m a) (hR : 1 ≤ R) (hA : 0 < A)
    (he : 0 < e) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
      Trial m T f (packet m F l N) u U S ψ v Φ →
      ∀ t ∈ Icc 0 S, XBound a (group m F l N Φ t) e := by
  obtain ⟨p,hp⟩ := hs
  filter_upwards [hb,eventually_gt_atTop 0,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_gt_atTop (R^2))] with l hbl hl hgap
  filter_upwards [hbl,small_packet ha ha' hp hA hR he hl hgap] with N hn hx
  intro U S ψ v Φ ht t hts
  have hh := hn ht t hts
  exact hx (fun j hj => (hh j hj).1) (fun j hj => (hh j hj).2.2.2.1)
    (fun j hj => (hh j hj).2.2.2.2)

theorem BoundedBands.outside (hb : BoundedBands m T f F u R A)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
      Trial m T f (packet m F l N) u U S ψ v Φ →
      ∀ t ∈ Icc 0 S, ∀ x : Point, r ≤ ‖x‖ → group m F l N Φ t =ᶠ[𝓝 x] 0 := by
  filter_upwards [hb,eventually_gt_atTop 0] with l hbl hl
  filter_upwards [hbl,(scale_tendsto hl).eventually (eventually_gt_atTop (R/r))] with N hn hN
  intro U S ψ v Φ ht t hts x hx
  have h0 : R < scale l N 0 * ‖x‖ := ((div_lt_iff₀ hr).mp hN).trans_le
    (mul_le_mul_of_nonneg_left hx (scale_pos _ _ _).le)
  filter_upwards [(show Continuous (fun y : Point => scale l N 0 * ‖y‖) by fun_prop).continuousAt
    (x := x) |>.eventually (Ioi_mem_nhds h0)] with y hy
  simp only [group, Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j hj => Classical.byContradiction fun hz => ?_
  exact (not_le.mpr (lt_of_lt_of_le hy
    (mul_le_mul_of_nonneg_right (scale_mono l N (Nat.zero_le j)) (norm_nonneg _))))
    ((hn ht t hts j (Finset.mem_range.mp hj)).2.2.2.1 _ hz).2

section

variable {p q : VectorField}

theorem entries (h : OneBound p e) (x : Point) :
    |(fderiv ℝ p x (1,0)).1| ≤ e ∧ |(fderiv ℝ p x (0,1)).2| ≤ e := by
  have he (z : Point) (hz : ‖z‖ = 1) : ‖fderiv ℝ p x z‖ ≤ e := by
    simpa only [hz,mul_one] using ((fderiv ℝ p x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (h.2 x) (norm_nonneg _))
  simp only [← Real.norm_eq_abs]
  exact ⟨(norm_fst_le _).trans (he _ (by simp [Prod.norm_def])),
    (norm_snd_le _).trans (he _ (by simp [Prod.norm_def]))⟩

theorem center_abs (h : OneBound p e) : |center p| ≤ e := (entries h 0).2

theorem AxisBounds.perturb (hq : AxisBounds q e) (hb : OneBound p e)
    (hp : ContDiff ℝ ∞ p) (hh : ContDiff ℝ ∞ q) :
    AxisBounds (p+q) (3*e) := by
  have hc := (abs_le.mp (center_abs hb)).1
  have he := (abs_nonneg _).trans (center_abs hb)
  have hL : e+(center q+e) ≤ center (p+q) + 3*e := by
    rw [center_add hp hh]
    linarith
  have hd (x : Point) := fderiv_add (hp.differentiable (by simp) x)
    (hh.differentiable (by simp) x)
  refine ⟨⟨fun x => (norm_add_le (p x) (q x)).trans
    ((add_le_add (hb.1 x) (hq.1.1 x)).trans hL),fun x => ?_⟩,fun x => ?_⟩
  · rw [hd]
    exact (norm_add_le _ _).trans ((add_le_add (hb.2 x) (hq.1.2 x)).trans hL)
  · rw [hd]
    change - (3*e) ≤ (fderiv ℝ p x (0,1)).2 + (fderiv ℝ q x (0,1)).2 ∧
      (fderiv ℝ p x (1,0)).1 + (fderiv ℝ q x (1,0)).1 ≤ 3*e
    have h := entries hb x
    constructor
    · linarith only [he,(abs_le.mp h.2).1,(hq.2 x).1]
    · linarith only [he,(abs_le.mp h.1).2,(hq.2 x).2]

end

end LogEuler.Plane.Rough.Insert
