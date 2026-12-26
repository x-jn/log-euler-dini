/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Core

/-! Separate bounds for a small component and the surrounding material. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

/-- The first source error is small on a fixed box, the second is bounded
and confined to a much smaller box. Both bounds are global in space. -/
def KernelControl : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ D : ℝ, 1 ≤ D ∧
  ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {g : Field} {w : Point → Point} {a b L : ℝ}, Rapid g →
      Velocity (doublePower 0) g w → 0 ≤ a → 0 ≤ b → 6*M*R ≤ L →
      (∀ z, M < ‖z‖ → g z = 0) →
      (∀ z, |g z| ≤ a + b) → (∀ z, 3*R ≤ L*‖z‖ → |g z| ≤ a) →
      (∀ x, ‖w x‖ ≤ C*a + D*b/L) ∧
      ∀ x, 1 ≤ M * ‖x‖ → ‖w x‖ ≤ C*(a + b/L^2)

/-- Derivative of an odd-by-odd reference velocity at its stationary origin. -/
def Tangent : Prop :=
  ∀ {f T θ u}, Shell f → Closed (doublePower 0) f T θ u →
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Icc 0 T, ∀ x, ‖x‖ ≤ r → ‖u t x - driftLin (rate (u t)) x‖ ≤ ε*‖x‖

/-- A finite common region of occupancy for the passive scalar. -/
def ShellTransport : Prop :=
  ∀ {f T θ u B R}, OddOdd f → Closed (doublePower 0) f T θ u →
    1 ≤ B → B*T ≤ 1 → Cap u T B → 1 ≤ R → Annulus f R →
    ∀ t ∈ Icc 0 T, Shell (θ t) ∧ Annulus (θ t) (3*R)

end LogEuler.Plane.Pulse
