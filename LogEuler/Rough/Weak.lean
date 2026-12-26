/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
public import LogEuler.Rough.ParseFourier

/-! Fourier formulation of distributional transport in the comparison class. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Weak

open scoped ComplexConjugate

abbrev Spec := Point → ℂ
abbrev Path := ℝ → Spec

def spec (f : Field) (k : Point) : ℂ :=
  (transform f k).1 + (transform f k).2 * Complex.I

def cross (l k : Point) : ℝ := l.1 * k.2 - l.2 * k.1

def P (m : ℝ → ℝ) (k : Point) : ℝ := potential m (√(Plane.sq k))

def extra (p : ℝ) (k : Point) : ℝ :=
  if 1 < p then 1 / ((Plane.sq k+1)*(Plane.sq k+2)) else 0

def Q (m : ℝ → ℝ) (p : ℝ) (k : Point) : ℝ := P m k + extra p k

def squareNorm (g : Spec) : ℝ := ∫ k, ‖g k‖^2

def size (g : Spec) : ℝ := √(squareNorm g)

def L2 (g : Spec) : Prop := Measurable g ∧ Integrable (fun k => ‖g k‖^2)

def Hermitian (g : Spec) : Prop := ∀ k, g (-k) = conj (g k)

def advect (m : ℝ → ℝ) (g h : Spec) (k l : Point) : ℂ :=
  ↑(cross l k * P m l) * g l * h (k-l)

def fac : ℝ := ((2*π)^2)⁻¹

def rhs (m : ℝ → ℝ) (g : Spec) (k : Point) : ℂ :=
  (fac:ℂ) * ∫ l, advect m g g k l

def dynamics (m : ℝ → ℝ) (S : ℝ) (g : Path) (f : Spec) : Prop :=
  ∀ᵐ k ∂volume, IntegrableOn (fun t => rhs m (g t) k) (Icc 0 S) ∧
    ∀ t ∈ Icc 0 S, g t k = f k + ∫ s in (0:ℝ)..t, rhs m (g s) k

/-- For the Euler endpoint a uniform Fourier bound replaces the
usual stronger assumption of uniformly integrable physical data. -/
def Class (p S : ℝ) (g : Path) : Prop :=
  Measurable (Function.uncurry ((Icc 0 S).indicator g)) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 S), L2 (g t) ∧ Hermitian (g t)) ∧
  IntegrableOn (fun t => size (g t)^3) (Icc 0 S) ∧
  (p = 0 → ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ k, ‖g t k‖ ≤ B)

/-- The Fourier equation uses angular frequencies. Each integral is
required to exist, including both levels of the time-integrated flux. -/
def Solution (m : ℝ → ℝ) (p S : ℝ) (f : Field) (g : Path) : Prop :=
  0 < S ∧ Class p S g ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ᵐ k ∂volume, Integrable (advect m (g t) (g t) k)) ∧
  dynamics m S g (spec f)

def UniqueTrace (m : ℝ → ℝ) (p S : ℝ) (f : Field) (θ : History) : Prop :=
  Solution m p S f (fun t => spec (θ t)) ∧
  ∀ g : Path, Solution m p S f g → ∀ t ∈ Icc 0 S, g t =ᵐ[volume] spec (θ t)

end LogEuler.Plane.Rough.Weak
