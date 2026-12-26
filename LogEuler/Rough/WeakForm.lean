/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Weak

/-! Relative energy, trilinear form and physical strain seminorm. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Weak

open scoped ComplexConjugate

def band (l u : ℝ) (g : Spec) : Prop :=
  ∀ k, g k ≠ 0 → Plane.sq k ∈ Icc l u

def cut (l u : ℝ) (g : Spec) : Spec :=
  {k | Plane.sq k ∈ Icc l u}.indicator g

def form (A f g : Spec) (k l : Point) : ℂ :=
  ↑(cross l k) * A l * f (k-l) * conj (g k)

def mul (w : Point → ℝ) (g : Spec) : Spec := fun k => (w k : ℂ) * g k

def trilinear (A f g : Spec) : ℂ := ∫ k, ∫ l, form A f g k l

def energy (w : Point → ℝ) (g : Spec) : ℝ := ∫ k, w k * ‖g k‖^2

def finite (w : Point → ℝ) (g : Spec) : Prop :=
  Integrable (fun k => w k * ‖g k‖^2)

def Vel (w : Point → ℝ) (g : Spec) (k : Point) : ℝ := ‖k‖ * w k * ‖g k‖

def regular (w : Point → ℝ) (g : Spec) : Prop :=
  Integrable (fun k => Vel w g k ^ 2)

def good (m : ℝ → ℝ) (p : ℝ) : Prop :=
  0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)

def ConvolutionBound (b : Spec) (B : ℝ) : Prop :=
  ∀ f g : Spec, L2 f → L2 g →
    ∀ l u : ℝ, 0 < l → l ≤ u → band l u f → band l u g →
    ‖∫ k, ∫ r, b r * f (k-r) * conj (g k)‖ ≤ B * size f * size g

def Strain (A : Spec) (B : ℝ) : Prop :=
  0 ≤ B ∧ Measurable A ∧ Hermitian A ∧
  Integrable (fun k => ‖k‖ * ‖A k‖) ∧
  ∀ i j : Point → ℝ, (i = Prod.fst ∨ i = Prod.snd) → (j = Prod.fst ∨ j = Prod.snd) →
    ConvolutionBound (mul (fun k => i k * j k) A) B

end LogEuler.Plane.Rough.Weak
