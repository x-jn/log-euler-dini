/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertBounds

/-! Bounds at a fixed stage of the smooth insertion construction. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

def SmoothAway (m : ℝ → ℝ) (a T : ℝ) (f F : Field) (θ : History) (u : Wind) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
  ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
    Trial m T f (packet m F l N) u U S ψ v Φ →
    ∀ t ∈ Icc 0 S,
      Rapid (error f θ Φ t) ∧ XBound a (error f θ Φ t) ε ∧
      Jets k 1 ε (error f θ Φ t) ∧ OneBound (wind m (error f θ Φ t)) ε ∧
      Jets 2 1 B (wind m (carry Φ f t))

def BoundedBands (m : ℝ → ℝ) (T : ℝ) (f F : Field) (u : Wind) (R A : ℝ) : Prop :=
  ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
    Trial m T f (packet m F l N) u U S ψ v Φ →
    ∀ t ∈ Icc 0 S, ∀ j < N,
      let g := band m F l N Φ j t
      Rapid g ∧ OddOdd g ∧ agrees g ∧ Ring R (scale l N j) g ∧
        Jets 2 (scale l N j) (cost m (A*(N:ℝ)⁻¹) (scale l N j)) g

def Strict (m : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ p, (m = logPower p ∧ 0 < p) ∨ (m = doublePower p ∧ a < p)

theorem Strict.enhanced {m : ℝ → ℝ} {a : ℝ} (hs : Strict m a) (ha : 0 ≤ a) : Enhanced m := by
  obtain ⟨p,⟨h,hp⟩|⟨h,hp⟩⟩ := hs
  · exact ⟨p,hp,Or.inl h⟩
  · exact ⟨p,ha.trans_lt hp,Or.inr h⟩

def Gain (u v : Wind) (t ε : ℝ) : Prop :=
  0 ≤ strain v t - strain u t ∧
  exp (-24*t)*exp (-4*action u t)-ε ≤ strain v t - strain u t ∧
  strain v t - strain u t ≤ exp (-4*action u t)+ε

def Good (m : ℝ → ℝ) (a T : ℝ) (f : Field) (θ : History) (u : Wind)
    (k : ℕ) (ε : ℝ) (g : Field) (ψ : History) (v : Wind) : Prop :=
  Exterior m T g ψ v ∧ (∀ x, |f x| ≤ |g x|) ∧
    (∀ x, 1 < ‖x‖ → g x = f x) ∧
    (∀ y ∈ Ioc (0:ℝ) 1, (u 0 (0,y)).2/y ≤ (v 0 (0,y)).2/y + ε) ∧
    ∀ t ∈ Icc 0 T, Gain u v t ε ∧ OneBound (v t - u t) (strain v t - strain u t + ε) ∧
      XBound a (ψ t - θ t) ε ∧
      ∀ j ≤ k, ∀ x, ((k:ℝ)+1)⁻¹ ≤ ‖x‖ → ‖iteratedFDeriv ℝ j (ψ t - θ t) x‖ ≤ ε

end LogEuler.Plane.Rough.Insert
