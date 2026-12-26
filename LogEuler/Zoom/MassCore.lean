/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Core

/-! Uniform bounds for a normalized multiplier. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

def MassSpeed (m : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
    ∀ {f : Field} {u : Point → Point}, Velocity (normalized m L) f u → Rapid f →
      (∀ z, |f z| ≤ A) → (∫ z, |f z|) ≤ A → ∀ x, ‖u x‖ ≤ C

/-- A common spatial Lipschitz bound for the value and the differential of
the smooth reference scalar, and for its velocity. -/
def Reference (θ : History) (u : ℝ → Point → Point) (T A : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, (∀ x, ‖fderiv ℝ (θ t) x‖ ≤ A) ∧
    (∀ x y, ‖fderiv ℝ (θ t) x - fderiv ℝ (θ t) y‖ ≤ A*‖x-y‖) ∧
    ∀ x y, ‖u t x - u t y‖ ≤ A*‖x-y‖

def Close {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : Point → E) (a : ℝ) : Prop :=
  ∀ x, ‖f x - g x‖ ≤ a ∧ ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ a

end LogEuler.Plane.Zoom
