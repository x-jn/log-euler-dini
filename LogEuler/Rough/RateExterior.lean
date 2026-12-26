/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateSeed
public import LogEuler.Rough.RateExteriorLimit

/-! Spatial smoothness on the punctured plane at every time of the reversed
evolution, including the trace with non-Lipschitz velocity. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a T ε : ℝ} {p : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
  {f : ℕ → Field} {g : ℕ → History} {v : ℕ → Wind} {θ : History}

theorem smooth_of_reversed_approx
    (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hd : Summable δ)
    (hext : ∀ n : ℕ, ∀ j ≤ n, ∀ s ∈ Icc 0 T, ∀ x : Point, ((n:ℝ)+1)⁻¹ ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (g (n+1) s - g n s) x‖ ≤ δ n)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (-g n (T-t) - θ t) ε) :
    ∀ t ∈ Icc 0 T, ∀ x : Point, x ≠ 0 → ContDiffAt ℝ ∞ (θ t) x := by
  intro t ht x hx
  have ht' : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hl' (y : Point) : Tendsto (fun n => g n (T-t) y) atTop (𝓝 ((-θ t) y)) := by
    simpa only [Pi.neg_apply,neg_neg] using (tendsto_reversed_scalar hl ht y).neg
  have hsm := Exterior.smooth (F := fun n => g n (T-t)) (G := -θ t) hd
    (fun n => ((hs n).rapid_at ht').1) (fun n j hj => hext n j hj _ ht') hl' x hx
  simpa only [Pi.neg_apply,neg_neg] using hsm.neg

/-- All smoothness and failure-of-regularity conclusions concern one and the
same exact solution. Every input estimate is on finite smooth solutions. -/
theorem Increments.reverse_exterior
    (h : Increments p T)
    (hm : ∃ r : ℝ, 0 < r ∧ (m = logPower r ∨ m = doublePower r))
    (ha : a ≤ 1)
    (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hf : f 0 = 0)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n))
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n))
    (ho : ∀ n, ∀ s ∈ Icc 0 T, OddOdd (g n s))
    (hsign : ∀ n, agrees (f n)) {R : ℝ}
    (hsupp : ∀ n, ∀ x : Point, R < ‖x‖ → f n x = 0)
    (hmono : ∀ n x, |f n x| ≤ |f (n+1) x|)
    (hc : ∀ n, ∀ s ∈ Icc 0 T, (fderiv ℝ (v n s) 0 (0,1)).2 = p n s)
    (haxis : ∀ n, ∀ y ∈ Ioc (0:ℝ) 1,
      (v n 0 (0,y)).2 / y ≤ (v (n+1) 0 (0,y)).2 / y + δ n)
    (hext : ∀ n : ℕ, ∀ j ≤ n, ∀ s ∈ Icc 0 T, ∀ x : Point, ((n:ℝ)+1)⁻¹ ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (g (n+1) s - g n s) x‖ ≤ δ n)
    (hε : 0 < ε) (hδ : ∀ n, δ n ≤ stepError ε n) :
    ∃ θ : History, ∃ u : Wind, Solves m a (θ 0) T θ u ∧
      (∃ K : Set Point, IsCompact K ∧ ∀ t ∈ Icc 0 T, tsupport (θ t) ⊆ K) ∧
      (∀ t ∈ Icc 0 T, ∀ x : Point, x ≠ 0 → ContDiffAt ℝ ∞ (θ t) x) ∧
      (∀ t ∈ Icc 0 T, OddOdd (θ t) ∧ (∀ z : Point, z.1*z.2*θ t z ≤ 0) ∧
        NoHolderAtZero (θ t) ∧ u t 0 = 0) ∧
      (∃ B : ℝ, B < ε ∧ ∀ t ∈ Icc 0 T, XBound a (θ t) B) ∧ OneCont (Ico 0 T) u ∧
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

  have ht := (hs 0).1
  have hd := (stepError_budget (fun n => (hx n 0 ⟨le_rfl,ht.le⟩).nonneg) hδ).1
  obtain ⟨θ,u,hsol,hK,hshape,hsmall,hreg,hmat,hpeak,hdiv,hloss,hcl,hclose,hrest⟩ :=
    h.reverse_monotone hm ha hs hf hx hu ho hsign hsupp hmono hc haxis hε hδ
  refine ⟨θ,u,hsol,hK,smooth_of_reversed_approx (a := a) hs hd hext ?_,hshape,hsmall,hreg,hmat,
    hpeak,hdiv,hloss,hcl,hclose,hrest⟩
  intro b hb
  obtain ⟨N,hN⟩ := hclose b hb
  exact ⟨N,fun n hn t ht => (hN n hn t ht).1⟩

end LogEuler.Plane.Rough
