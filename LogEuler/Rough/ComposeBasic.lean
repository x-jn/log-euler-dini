/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm

/-! Uniform-in-time criteria for spatial composition in L¹.
The index set may be an arbitrary time slab or a family of parameters. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough

variable {ι E : Type*} [NormedAddCommGroup E] {s : Set ι}
  {F : ι → Point → E} {f : ℕ → ι → Point → E} {X : ℕ → ι → Point → Point}

/-- Integrability is required separately in the composition theorems. -/
def UniL1Cauchy (s : Set ι) (f : ℕ → ι → Point → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s,
    (∫ x, ‖f n t x - f m t x‖) ≤ ε

def UniMapCauchy (s : Set ι) (X : ℕ → ι → Point → Point) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s,
    ∀ x, ‖X n t x - X m t x‖ ≤ ε

def LocalUniformOn (s : Set ι) (F : ι → Point → E) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t ∈ s, ∀ x y : Point, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x-y‖ ≤ δ → ‖F t x - F t y‖ ≤ ε

def TightL1On (s : Set ι) (F : ι → Point → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ t ∈ s,
    (∫ x in {x : Point | R < ‖x‖}, ‖F t x‖) ≤ ε

end LogEuler.Plane.Rough
