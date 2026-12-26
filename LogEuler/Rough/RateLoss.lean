/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateShape

/-! Conditional passage for odd insertions with compact support. All input
bounds pertain to finite solutions. No regularity of a candidate limit and
no compactness of an infinite sequence of material trajectories are assumed. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a T ε : ℝ} {p : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
  {f : ℕ → Field} {g : ℕ → History} {v : ℕ → Wind}

theorem Increments.reverse_odd_of_geometric
    (h : Increments p T)
    (hm : ∃ r : ℝ, 0 ≤ r ∧ (m = logPower r ∨ m = doublePower r))
    (ha : a ≤ 1)
    (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hf : f 0 = 0)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n))
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n))
    (ho : ∀ n, ∀ s ∈ Icc 0 T, OddOdd (g n s))
    (hsign : ∀ n, agrees (f n)) {R : ℝ}
    (hsupp : ∀ n, ∀ x : Point, R < ‖x‖ → f n x = 0)
    (hseed : SeedQuotients f)
    (hc : ∀ n, ∀ s ∈ Icc 0 T, (fderiv ℝ (v n s) 0 (0,1)).2 = p n s)
    (haxis : ∀ n, ∀ y ∈ Ioc (0:ℝ) 1,
      (v n 0 (0,y)).2 / y ≤ (v (n+1) 0 (0,y)).2 / y + δ n)
    (hε : 0 < ε) (hδ : ∀ n, δ n ≤ stepError ε n) :
    ∃ θ : History, ∃ u : Wind, Solves m a (θ 0) T θ u ∧
      (∃ K : Set Point, IsCompact K ∧ ∀ t ∈ Icc 0 T, tsupport (θ t) ⊆ K) ∧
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
  have hd0 (n : ℕ) := (hx n 0 ⟨le_rfl,ht.le⟩).nonneg
  have hd := (stepError_budget hd0 hδ).1
  have hsym : SymbolBound m := by
    obtain ⟨r,hr,he|he⟩ := hm
    · exact he.symm ▸ SymbolBound.logPower_bound hr
    · exact he.symm ▸ SymbolBound.doublePower_bound hr
  have hc' (n : ℕ) (s : ℝ) (ht : s ∈ Icc 0 T) :=
    ((hs n).2.2.2.2.2 s ht).2.1.central_of_odd (ho n s ht) hsym
      ((hs n).rapid_at ht) (hc n s ht)
  have hz (n : ℕ) : (v n 0 0).2 = 0 :=
    congrArg Prod.snd (((hs n).2.2.2.2.2 0 ⟨le_rfl,ht.le⟩).2.1.stagnation_of_odd
      (ho n 0 ⟨le_rfl,ht.le⟩))
  obtain ⟨θ,u,hsol,hsmall,hreg,hmat,hpeak,hdiv,hloss,hcl,hclose,hrest⟩ :=
    h.reverse_of_geometric hm ha hs hf hx hu hc' hz haxis hε hδ
  have hl (b : ℝ) (hb : 0 < b) : ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (-g n (T-t) - θ t) b := by
    obtain ⟨N,hN⟩ := hclose _ hb
    exact ⟨N,fun n hn t ht => (hN n hn t ht).1⟩
  refine ⟨θ,u,hsol,h.support_of_steps hm hs hf hx hu hd hsupp hl,?_,
    hsmall,hreg,hmat,hpeak,hdiv,hloss,hcl,hclose,hrest⟩
  intro t ht
  have hodd := odd_of_reversed_approx ho hl t ht
  exact ⟨hodd,sign_of_reversed_approx hs ho hsign hl t ht,
    h.no_holder_of_steps hm hs hf hx hu hd ho hseed hl t ht,
    (hsol.2.2.2.2.1 t ht).stagnation_of_odd hodd⟩

end LogEuler.Plane.Rough
