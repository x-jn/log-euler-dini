/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Tools

/-! Uniform estimate for the error against a transported test shell. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

/-- Each nonzero error belongs to either a fixed outer annulus or a
shrinking inner annulus. The constant in the latter bound is independent
of the outer reference and of the size of the common strain cap. -/
def Carried (F : Field) (R C : ℝ) : Prop :=
  ∀ {f T θ u B c}, Shell f → Closed (doublePower 0) f T θ u →
    1 ≤ B → B*T ≤ 1 → Cap u T B → 0 < c →
    ∃ M : ℝ, 1 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℝ in atTop,
    ∀ {η v}, Closed (doublePower 0) (addShell f F c L) T η v → Cap v T B →
      ∀ t ∈ Icc 0 T, Shell (θ t) ∧ Shell (η t) ∧
        ∀ z, let w := η t z - θ t z - c * F (stretch (action u t) (L • z))
             w ≠ 0 →
             (1 ≤ M*‖z‖ ∧ ‖z‖ ≤ M ∧ |w| ≤ δ*t) ∨
             (1 ≤ 3*R*(L*‖z‖) ∧ L*‖z‖ ≤ 3*R ∧ |w| ≤ C*c^2*t)

end LogEuler.Plane.Pulse
