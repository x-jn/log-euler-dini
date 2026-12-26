/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateMoment
public import LogEuler.Rough.RateLoss
import LogEuler.Differentiation
import LogEuler.Moments

/-! For monotone amplitudes the divergent central strain itself supplies all
the scalar witnesses needed for loss of pointwise Hölder regularity. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a T ε : ℝ} {p : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
  {f : ℕ → Field} {g : ℕ → History} {v : ℕ → Wind}

theorem SeedQuotients.of_unbounded_strain {w : ℕ → VectorField} {b : ℝ}
    (hm : ∃ p : ℝ, 0 < p ∧ (m = logPower p ∨ m = doublePower p))
    (hf : ∀ n, Rapid (f n)) (hv : ∀ n, Velocity m (f n) (w n))
    (h0 : ∀ n, f n 0 = 0) (hb : ∀ n, (∫ x, ‖f n x‖) ≤ b)
    (hmono : ∀ n x, |f n x| ≤ |f (n+1) x|)
    (hp : Tendsto (fun n => -(fderiv ℝ (w n) 0 (1,0)).1) atTop atTop) :
    SeedQuotients f := by
  intro α hα M hM r hr
  obtain ⟨K,hK⟩ := strain_of_holder hm hα hM hr b
  obtain ⟨n,hn⟩ := (hp.eventually (eventually_gt_atTop K)).exists
  by_contra hh
  refine not_lt_of_ge ((neg_le_abs _).trans (hK (hf n) (hv n) (h0 n) (hb n) ?_)) hn
  intro x hx hx'
  have hg : Monotone (fun i => |f i x|) := monotone_nat_of_le_succ fun i => hmono i x
  by_contra! hbad
  exact hh ⟨x,hx,hx',(eventually_ge_atTop n).mono fun k hk => hbad.trans_le (hg hk)⟩

theorem Increments.seed_of_monotone (h : Increments p T)
    (hm : ∃ r : ℝ, 0 < r ∧ (m = logPower r ∨ m = doublePower r))
    (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hf : f 0 = 0)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n))
    (ho : ∀ n, ∀ s ∈ Icc 0 T, OddOdd (g n s))
    (hmono : ∀ n x, |f n x| ≤ |f (n+1) x|)
    (hc : ∀ n, (fderiv ℝ (v n 0) 0 (0,1)).2 = p n 0)
    (hδ : Summable δ) : SeedQuotients f := by
  have ht := (hs 0).1
  have hz : 0 ∈ Icc (0:ℝ) T := ⟨le_rfl,ht.le⟩
  have he (n : ℕ) := (hs n).2.1
  have hr (n : ℕ) : Rapid (f n) := he n ▸ (hs n).rapid_at hz
  have hv (n : ℕ) : Velocity m (f n) (v n 0) := he n ▸ ((hs n).2.2.2.2.2 0 hz).2.1
  have hsym : SymbolBound m := by
    obtain ⟨r,hr,he|he⟩ := hm
    · exact he.symm ▸ SymbolBound.logPower_bound hr.le
    · exact he.symm ▸ SymbolBound.doublePower_bound hr.le
  have hb (n : ℕ) : (∫ x, ‖f n x‖) ≤ ∑' i, δ i := by
    rw [← he n]
    exact (Steps.x_bound ht hδ (fun s hs' => (Steps.empty_level hs hf s hs').1) hx n 0 hz).l1.2
  refine SeedQuotients.of_unbounded_strain hm hr hv
    (fun n => by rw [← he n]; exact (ho n 0 hz).vanish (by simp)) hb hmono ?_
  apply (h.unbounded ht).congr'
  filter_upwards with n
  have hdiv := (hv n).divergence_of_bound hsym (hr n).moments 0
  rw [hc n] at hdiv
  exact add_eq_zero_iff_eq_neg'.mp hdiv

/-- Monotone amplitudes of the initial truncations replace all lower bounds
on scalar samples. The strain bounds and the axial comparison still have to
be verified for the actual finite solutions. -/
theorem Increments.reverse_monotone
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
  have hd := (stepError_budget (fun n => (hx n 0 ⟨le_rfl,ht.le⟩).nonneg) hδ).1
  have hseed := h.seed_of_monotone hm hs hf hx ho hmono
    (fun n => hc n 0 ⟨le_rfl,ht.le⟩) hd
  obtain ⟨r,hr,he⟩ := hm
  exact h.reverse_odd_of_geometric ⟨r,hr.le,he⟩ ha hs hf hx hu ho hsign hsupp hseed hc haxis hε hδ

end LogEuler.Plane.Rough
