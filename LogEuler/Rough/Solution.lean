/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm

/-! Solutions in the intersection space for the exact Fourier law. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

abbrev VectorField := Point → Point
abbrev Wind := ℝ → VectorField

def XCont (a : ℝ) (s : Set ℝ) (θ : History) : Prop :=
  (∀ t ∈ s, InX a (θ t)) ∧
    ∀ t ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[s] t, XBound a (θ r - θ t) ε

def ZeroBound (v : VectorField) (b : ℝ) : Prop := ∀ x, ‖v x‖ ≤ b

def OneBound (v : VectorField) (b : ℝ) : Prop :=
  ZeroBound v b ∧ ∀ x, ‖fderiv ℝ v x‖ ≤ b

def BCont (s : Set ℝ) (u : Wind) : Prop :=
  (∀ t ∈ s, Continuous (u t) ∧ ∃ b, ZeroBound (u t) b) ∧
  ∀ t ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[s] t, ZeroBound (u r - u t) ε

def OneCont (s : Set ℝ) (u : Wind) : Prop :=
  (∀ t ∈ s, ContDiff ℝ 1 (u t) ∧ ∃ b, OneBound (u t) b) ∧
  ∀ t ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[s] t, OneBound (u r - u t) ε

def flux (θ : History) (u : Wind) (φ : Field) (s : ℝ) (x : Point) : ℝ :=
  θ s x * (fderiv ℝ φ x (u s x))

def Test (φ : Field) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def Transport (T : ℝ) (θ : History) (u : Wind) : Prop :=
  ∀ φ, Test φ → (∀ s ∈ Icc 0 T, Integrable (flux θ u φ s)) ∧
    ContinuousOn (fun s => ∫ x, flux θ u φ s x) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, (∫ x, θ t x * φ x) = (∫ x, θ 0 x * φ x) +
      ∫ s in (0:ℝ)..t, ∫ x, flux θ u φ s x

/-- A continuous scalar and velocity with the exact symbol and the weak transport equation. -/
def Solves (m : ℝ → ℝ) (a : ℝ) (f : Field) (T : ℝ) (θ : History) (u : Wind) : Prop :=
  0 < T ∧ θ 0 = f ∧ XCont a (Icc 0 T) θ ∧ BCont (Icc 0 T) u ∧
  (∀ t ∈ Icc 0 T, Velocity m (θ t) (u t)) ∧ Transport T θ u

def Global (m : ℝ → ℝ) (a : ℝ) (f : Field) (θ : History) (u : Wind) : Prop :=
  ∀ T : ℝ, 0 < T → Solves m a f T θ u ∧ OneCont (Icc 0 T) u

def Persists (m : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (H : Field → History) (V : Field → Wind), (∀ f, InX a f → Global m a f (H f) (V f)) ∧
    ∀ f, InX a f → ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, InX a g → XBound a (g-f) δ →
      ∀ t ∈ Icc 0 T, XBound a (H g t - H f t) ε ∧ OneBound (V g t - V f t) ε

end LogEuler.Plane.Rough
