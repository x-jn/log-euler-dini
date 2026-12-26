/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateSteps

/-! Reduction to single insertions of smooth data. The estimates in the hypotheses
only compare consecutive levels and need no assumptions about candidate limits. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a T ε : ℝ} {p : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
  {f : ℕ → Field} {g : ℕ → History} {v : ℕ → Wind}

/-- A geometric allowance with total cost half of the prescribed tolerance. -/
def stepError (ε : ℝ) (n : ℕ) : ℝ := (ε/4) * (1/2:ℝ)^n

theorem stepError_summable (ε : ℝ) : Summable (stepError ε) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (ε/4)

theorem stepError_sum (ε : ℝ) : (∑' n, stepError ε n) = ε/2 := by
  unfold stepError
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

theorem stepError_budget (hd : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ stepError ε n) :
    Summable δ ∧ (∑' n, δ n) ≤ ε/2 := by
  have hs := Summable.of_nonneg_of_le hd hδ (stepError_summable ε)
  exact ⟨hs,(hs.tsum_le_tsum hδ (stepError_summable ε)).trans_eq (stepError_sum ε)⟩

theorem Steps.empty_level (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hf : f 0 = 0) :
    ∀ s ∈ Icc 0 T, g 0 s = 0 ∧ v 0 s = 0 := by
  intro s hs'
  have hg : g 0 s = 0 := by
    funext x
    have hb := ((hs 0).bound_iff hs' (A := 0) le_rfl).mpr (by simp [hf]) x
    exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  refine ⟨hg, ?_⟩
  funext x
  have hv := (((hs 0).2.2.2.2.2 s hs').2.1.2.2 x).2
  rw [hg] at hv
  simpa [wave, transform] using hv

/-- Summable costs suffice in the one-step estimates. The first level has zero initial
data, which gives zero scalar and velocity throughout its slab. -/
theorem Increments.reverse_of_steps
    (h : Increments p T)
    (hm : ∃ r : ℝ, 0 ≤ r ∧ (m = logPower r ∨ m = doublePower r))
    (ha : a ≤ 1)
    (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hf : f 0 = 0)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n))
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n))
    (hc : ∀ n, ∀ s ∈ Icc 0 T, fderiv ℝ (v n s) 0 (1,0) = (-p n s,0) ∧
      fderiv ℝ (v n s) 0 (0,1) = (0,p n s))
    (hz : ∀ n, (v n 0 0).2 = 0)
    (haxis : ∀ n, ∀ y ∈ Ioc (0:ℝ) 1,
      (v n 0 (0,y)).2 / y ≤ (v (n+1) 0 (0,y)).2 / y + δ n)
    (hδ : Summable δ) :
    ∃ θ : History, ∃ u : Wind, Solves m a (θ 0) T θ u ∧
      (∀ t ∈ Icc 0 T, XBound a (θ t) (∑' i, δ i)) ∧ OneCont (Ico 0 T) u ∧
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
  have hd0 (n : ℕ) := (hx n 0 ⟨le_rfl,ht.le⟩).nonneg
  have hsym : SymbolBound m := by
    obtain ⟨r,hr,he|he⟩ := hm
    · exact he.symm ▸ SymbolBound.logPower_bound hr
    · exact he.symm ▸ SymbolBound.doublePower_bound hr
  have hd (n : ℕ) (s : ℝ) (hs' : s ∈ Ioc 0 T) : Differentiable ℝ (v n s) :=
    ((smooth_onecont hsym (hs n)).1 s ⟨hs'.1.le, hs'.2⟩).1.differentiable_one
  have hzero := Steps.empty_level hs hf
  obtain ⟨θ,u,hsol,hpos,hmatrix,hpeak,hdiv,hnot,hcl,hclose,hlocal,hend⟩ :=
    h.reverse_of_closed hm ha hs (Steps.x_cauchy hδ hx)
      (Steps.velocity_cauchy h ht hδ hd hu) hc
      (Steps.velocity_bound h hδ hd0 hd (fun s hs' => (hzero s ⟨hs'.1.le,hs'.2⟩).2) hu)
      hz (Steps.axis_compare hδ hd0 haxis)
  refine ⟨θ,u,hsol,?_,hpos,hmatrix,hpeak,hdiv,hnot,hcl,hclose,hlocal,hend⟩
  refine reverse_xbound (Steps.x_bound ht hδ (fun s hs' => (hzero s hs').1) hx) ?_
  intro η hη
  obtain ⟨N,hN⟩ := hclose η hη
  exact ⟨N,fun n hn t ht => (hN n hn t ht).1⟩

/-- Arbitrarily small geometric allowances. In particular the limit is strictly below
the requested tolerance in the intersection bound on the entire closed slab. -/
theorem Increments.reverse_of_geometric
    (h : Increments p T)
    (hm : ∃ r : ℝ, 0 ≤ r ∧ (m = logPower r ∨ m = doublePower r))
    (ha : a ≤ 1)
    (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hf : f 0 = 0)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n))
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n))
    (hc : ∀ n, ∀ s ∈ Icc 0 T, fderiv ℝ (v n s) 0 (1,0) = (-p n s,0) ∧
      fderiv ℝ (v n s) 0 (0,1) = (0,p n s))
    (hz : ∀ n, (v n 0 0).2 = 0)
    (haxis : ∀ n, ∀ y ∈ Ioc (0:ℝ) 1,
      (v n 0 (0,y)).2 / y ≤ (v (n+1) 0 (0,y)).2 / y + δ n)
    (hε : 0 < ε) (hδ : ∀ n, δ n ≤ stepError ε n) :
    ∃ θ : History, ∃ u : Wind, Solves m a (θ 0) T θ u ∧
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
  have hd0 (n : ℕ) := (hx n 0 ⟨le_rfl,ht.le⟩).nonneg
  obtain ⟨hd,hsum⟩ := stepError_budget hd0 hδ
  obtain ⟨θ,u,hsol,hsmall,rest⟩ := h.reverse_of_steps hm ha hs hf hx hu hc hz haxis hd
  exact ⟨θ,u,hsol,⟨ε/2,half_lt_self hε,fun t ht => (hsmall t ht).mono hsum⟩,rest⟩

end LogEuler.Plane.Rough
