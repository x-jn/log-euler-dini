/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateLimit
public import LogEuler.Rough.RateSlab
public import LogEuler.Rough.TransportClassical
public import LogEuler.Rough.GlobalLimit
public import LogEuler.Rough.SmoothGlobal

/-! From quantitative estimates on smooth solutions to a single reversed solution.
Only the scalar is required to be Cauchy on the full slab. The first derivative
of the velocity is controlled on slabs bounded away from the singular trace. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a T C D : ℝ} {p : ℕ → ℝ → ℝ}
  {f : ℕ → Field} {g : ℕ → History} {v : ℕ → Wind}

private theorem initial_limit (ht : 0 < T) (hs : ∀ n, Solves m a (f n) T (g n) (v n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (g n t-g j t) ε) :
    ∃ F : Field, ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.le⟩
  have hinit (n : ℕ) : InX a (g n 0) := (hs n).2.2.1.1 0 h0
  obtain ⟨F,-,hF⟩ := cauchy_complete a (f := fun n => g n 0) hinit (by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun n hn j hj => hN n hn j hj 0 h0⟩)
  refine ⟨F,fun x => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hF _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← (hs n).2.1,Real.dist_eq]
  exact ((hN n hn).2.1.1 x).trans_lt (half_lt_self hε)

/-- A common bound in the intersection passes to the reversed solution. -/
theorem reverse_xbound {H : History} {B : ℝ}
    (hb : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g n s) B)
    (hh : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (-g n (T-t) - H t) ε) :
    ∀ t ∈ Icc 0 T, XBound a (H t) B := by
  intro t ht
  have hrs : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine XBound.of_convergence (u := fun n => -g n (T-t))
    (Eventually.of_forall fun n => (hb n _ hrs).neg) ?_
  intro ε hε
  obtain ⟨N,hN⟩ := hh ε hε
  exact (eventually_ge_atTop N).mono fun n hn => hN n hn t ht

/-- A conditional passage theorem for the exact multiplier families. All assumptions
other than the Cauchy estimates are finite-level estimates. The limiting history and
its initial trace are constructed here, with no endpoint derivative assumed to exist. -/
theorem Increments.reverse_of_closed
    (h : Increments p T)
    (hm : ∃ r : ℝ, 0 ≤ r ∧ (m = logPower r ∨ m = doublePower r))
    (ha : a ≤ 1)
    (hs : ∀ n, Closed m (f n) T (g n) (v n))
    (hx : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ s ∈ Icc 0 T,
      XBound a (g n s-g j s) ε)
    (hu : ∀ b ∈ Ioc 0 T, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N,
      ∀ s ∈ Icc b T, OneBound (v n s-v j s) ε)
    (hc : ∀ n, ∀ s ∈ Icc 0 T, fderiv ℝ (v n s) 0 (1,0) = (-p n s,0) ∧
      fderiv ℝ (v n s) 0 (0,1) = (0,p n s))
    (hb : ∀ n, ∀ s ∈ Ioc 0 T, ∀ x, ‖fderiv ℝ (v n s) x‖ ≤ p n s + C)
    (hz : ∀ n, (v n 0 0).2 = 0)
    (hmono : ∀ n, ∀ᶠ y in 𝓝[>] 0, ∀ᶠ k in atTop,
      (v n 0 (0,y)).2 / y ≤ (v k 0 (0,y)).2 / y + D) :
    ∃ θ : History, ∃ u : Wind, Solves m a (θ 0) T θ u ∧ OneCont (Ico 0 T) u ∧
      Tendsto (fun t => (T-t) • fderiv ℝ (u t) 0) (𝓝[<] T) (𝓝 ((1/2 : ℝ) • stretch)) ∧
      Tendsto (fun t => (T-t) * peakEuclid (u t)) (𝓝[<] T) (𝓝 (1/2 : ℝ)) ∧
      Tendsto (fun y : ℝ => (u T (0,y)).2 / y) (𝓝[>] 0) atBot ∧
      (¬ ∃ B : ℝ, ∀ᶠ x in 𝓝 (0 : Point), ‖u T x - u T 0‖ ≤ B * ‖x‖) ∧
      (∀ n, Closed m (-g n T) T (fun t => -g n (T-t)) (fun t => -v n (T-t))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
        XBound a (-g n (T-t) - θ t) ε ∧ ZeroBound (-v n (T-t) - u t) ε) ∧
      (∀ S ∈ Ico 0 T, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 S,
        OneBound (-v n (T-t) - u t) ε) ∧
      Tendsto (fun n => opEuclid (fderiv ℝ (-v n (T-T)) 0)) atTop atTop := by
  have hsym : SymbolBound m := by
    obtain ⟨r,hr,he|he⟩ := hm
    · exact he.symm ▸ SymbolBound.logPower_bound hr
    · exact he.symm ▸ SymbolBound.doublePower_bound hr
  have ht := (hs 0).1
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.le⟩
  have hsl (n : ℕ) := (solves_of_closed hsym ha (hs n)).1
  have hov (n : ℕ) := (solves_of_closed hsym ha (hs n)).2
  obtain ⟨F,hF⟩ := initial_limit ht hsl hx
  obtain ⟨H,V,hsol,hclose⟩ := slab_limit_X hm hsl hF hx
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point) :
      Tendsto (fun n => v n t x) atTop (𝓝 (V t x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hclose _ (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dist_eq_norm]
    exact ((hN n hn t ht).2 x).trans_lt (half_lt_self hε)
  obtain ⟨hpos,hd,hlocal⟩ := oneCont_positive_limit hov hu
    (fun s hs => hv s ⟨hs.1.le,hs.2⟩)
  have htr (n : ℕ) (s : ℝ) (hs' : s ∈ Ioc 0 T) (x : Point) :
      (fderiv ℝ (v n s) x (1,0)).1 + (fderiv ℝ (v n s) x (0,1)).2 = 0 := by
    have hst : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2⟩
    exact ((hsl n).2.2.2.2.1 s hst).divergence_of_bound hsym ((hs n).rapid_at hst).moments x
  obtain ⟨hcenter,hpeak⟩ := h.reverse_rate ht hd
    (fun s hs => Eventually.of_forall fun n => hc n s ⟨hs.1.le, hs.2⟩)
    (fun s hs x => Eventually.of_forall fun n => htr n s hs x)
    (fun s hs x => Eventually.of_forall fun n => hb n s hs x)
  obtain ⟨hdiv,hnot⟩ := h.reverse_divergence (u := V) (v := v) ht hz
    (fun n => ((hov n).1 0 h0).1.differentiable_one _)
    (fun n => congrArg Prod.snd (hc n 0 h0).2) hmono (hv 0 h0)
  refine ⟨fun t => -H (T-t), fun t => -V (T-t), ?_, hpos.reverse, hcenter, hpeak,
    hdiv, hnot, fun n => (hs n).reverse, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using hsol.reverse
  · intro ε hε
    obtain ⟨N,hN⟩ := hclose ε hε
    refine ⟨N,fun n hn t ht => ?_⟩
    have hb := hN n hn (T-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    rw [neg_sub_neg, neg_sub_neg, ← neg_sub (g n (T-t)) (H (T-t)),
      ← neg_sub (v n (T-t)) (V (T-t))]
    exact ⟨hb.1.neg,hb.2.neg⟩
  · intro S hS ε hε
    obtain ⟨N,hN⟩ := hlocal (T-S) ⟨sub_pos.mpr hS.2, sub_le_self _ hS.1⟩ ε hε
    refine ⟨N,fun n hn t ht => ?_⟩
    rw [neg_sub_neg, ← neg_sub (v n (T-t)) (V (T-t))]
    exact (hN n hn (T-t) ⟨sub_le_sub_left ht.2 _,sub_le_self _ ht.1⟩).neg
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [(h.unbounded ht).eventually (eventually_ge_atTop b)] with n hn
    rw [sub_self,fderiv_neg,opEuclid_neg]
    refine le_trans ?_ (Euclidean.fst_le_op _)
    rw [(hc n 0 h0).1]
    simpa only [abs_neg] using hn.trans (le_abs_self _)

end LogEuler.Plane.Rough
