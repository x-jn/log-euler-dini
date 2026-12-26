/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.UniquePhysical
public import LogEuler.Rough.RateWitness
public import LogEuler.Rough.RateNorm

/-! The positive-time loss and its smooth approximation. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

def Approximated (m : ℝ → ℝ) (a T : ℝ) (θ : History) (u : Wind) : Prop :=
  ∃ (g : ℕ → Field) (ψ : ℕ → History) (v : ℕ → Wind),
    (∀ n, HasCompactSupport (g n) ∧ Closed m (g n) T (ψ n) (v n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (ψ n t - θ t) ε ∧ ZeroBound (v n t - u t) ε) ∧
    (∀ S ∈ Ico 0 T, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 S,
      OneBound (v n t - u t) ε) ∧
    Tendsto (fun n => opEuclid (fderiv ℝ (v n T) 0)) atTop atTop

def Identified (m : ℝ → ℝ) (p T : ℝ) (θ : History) (u : Wind) : Prop :=
  ∀ S ∈ Ioc 0 T, Weak.UniqueTrace m p S (θ 0) θ ∧
    ∀ {b : ℝ} {ψ : History} {v : Wind}, Solves m b (θ 0) S ψ v →
      ∀ t ∈ Icc 0 S, ψ t = θ t ∧ v t = u t

def Loss (m : ℝ → ℝ) (p a : ℝ) : Prop :=
  ∀ T ε : ℝ, 0 < T → 0 < ε →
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
      Identified m p T θ u ∧ Approximated m a T θ u

variable {m : ℝ → ℝ} {a p T : ℝ} {θ : History} {u : Wind}

theorem identified (hm : Weak.good m p) (hs : Solves m a (θ 0) T θ u)
    (hu : OneCont (Ico 0 T) u) : Identified m p T θ u := by
  intro S hS
  have hsub : Icc (0:ℝ) S ⊆ Icc 0 T := Icc_subset_Icc_right hS.2
  have hr := hu.restrict_set (show Ico (0:ℝ) S ⊆ Ico 0 T from
    fun _ ht => ⟨ht.1,ht.2.trans_le hS.2⟩)
  obtain ⟨_,_,hθ,hv,hh,ht⟩ := hs
  have h : Solves m a (θ 0) S θ u := by
    refine ⟨hS.1,rfl,⟨fun s h => hθ.1 s (hsub h),?_⟩,
      ⟨fun s h => hv.1 s (hsub h),?_⟩, fun s h => hh s (hsub h),?_⟩
    · exact fun s h ε hε =>
        (hθ.2 s (hsub h) ε hε).filter_mono (nhdsWithin_mono _ hsub)
    · exact fun s h ε hε =>
        (hv.2 s (hsub h) ε hε).filter_mono (nhdsWithin_mono _ hsub)
    · intro φ hφ
      obtain ⟨hi,hc,he⟩ := ht φ hφ
      exact ⟨fun s h => hi s (hsub h),hc.mono hsub,fun s h => he s (hsub h)⟩
  exact ⟨Weak.uniqueTrace hm h hr, fun h' => h.unique hm hr h'⟩

end LogEuler.Plane.Rough
