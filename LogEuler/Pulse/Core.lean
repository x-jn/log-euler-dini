/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Core
public import LogEuler.Stability.Compare
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Insertion of a compact Euler profile at the hyperbolic point. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

/-- Smooth fields with two odd symmetries, supported on a compact set off zero. -/
def Shell (f : Field) : Prop :=
  Rapid f ∧ OddOdd f ∧ HasCompactSupport f ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ ≤ r → f x = 0

/-- Euler kernel in the Fourier convention of the project. -/
def K (z : Point) : Point := (1 / (2*π*sq z)) • (z.2,-z.1)

def H (z : Point) : ℝ := z.1 * z.2 / (π * (sq z)^2)

def moment (g : Field) : ℝ := ∫ z, g z * H z

def rate (v : Point → Point) : ℝ := -(fderiv ℝ v 0 (1,0)).1

def stretch (s : ℝ) (z : Point) : Point := (exp s * z.1, exp (-s) * z.2)

def addShell (f F : Field) (c L : ℝ) : Field := fun x => f x + c * F (L • x)

def action (u : ℝ → Point → Point) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, rate (u s)

def Cap (v : ℝ → Point → Point) (T B : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ B

def Response (F : Field) (d : ℝ) : Prop :=
  Shell F ∧ moment F = 0 ∧ 0 < d ∧
    ∀ s ∈ Icc (0:ℝ) 1, d*s ≤ moment (F ∘ stretch s)

def Annulus (f : Field) (R : ℝ) : Prop :=
  ∀ z, f z ≠ 0 → 1 ≤ R * ‖z‖ ∧ ‖z‖ ≤ R

def driftLin (a : ℝ) (x : Point) : Point := (-a * x.1, a * x.2)

/-- For a fixed compact reference, on bounded-strain slabs the new velocity
is near the reference linear field at the inner length. The outer scalar
error tends to zero, with an extra factor of time. -/
def Insertion (F : Field) (R D : ℝ) : Prop :=
  ∀ {f T θ u B c}, Shell f → Closed (doublePower 0) f T θ u →
    1 ≤ B → B*T ≤ 1 → Cap u T B → 0 < c →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℝ in atTop,
    ∀ {η v}, Closed (doublePower 0) (addShell f F c L) T η v → Cap v T B →
      ∀ t ∈ Icc 0 T,
        (∀ x, 3*R ≤ L*‖x‖ → |η t x - θ t x| ≤ δ*t) ∧
        ∀ x, L*‖x‖ ≤ 10*R → ‖v t x - driftLin (rate (u t)) x‖ ≤ D*c/L

/-- Under a common strain cap every sufficiently small spatial scale gives
a definite increase, uniform in the outer reference solution. -/
def Increase (F : Field) (C : ℝ) : Prop :=
  ∀ {f T θ u B c}, Shell f → Closed (doublePower 0) f T θ u →
    1 ≤ B → B*T ≤ 1 → Cap u T B → 0 < c →
    ∀ᶠ L : ℝ in atTop, ∀ {η v},
      Closed (doublePower 0) (addShell f F c L) T η v → Cap v T B →
      ∀ t ∈ Icc 0 T, rate (u t) + c * moment (F ∘ stretch (action u t)) -
        C*c^2*t ≤ rate (v t)

end LogEuler.Plane.Pulse
