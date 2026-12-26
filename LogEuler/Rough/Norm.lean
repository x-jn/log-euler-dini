/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Modulus

/-! The dyadic weighted Dini seminorm and smooth approximation in the Sobolev norm. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

def wt (a : ℝ) (j : ℕ) : ℝ := (log (exp 1 + (j:ℝ))) ^ a

def parts (a : ℝ) (f : Field) (j : ℕ) : ℝ := wt a j * Zoom.osc f j

def ModBound (a : ℝ) (f : Field) (b : ℝ) : Prop :=
  (∀ x, |f x| ≤ b) ∧ Summable (parts a f) ∧ (∑' j, parts a f j) ≤ b

def SobBound (f : Field) (b : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ 2 → Integrable (iteratedFDeriv ℝ i f) ∧
    (∫ x, ‖iteratedFDeriv ℝ i f x‖) ≤ b

def ApproxSob (f : Field) (g : ℕ → Field) : Prop :=
  (∀ n, Rapid (g n)) ∧ (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, SobBound (g n - g m) ε

def XBound (a : ℝ) (f : Field) (b : ℝ) : Prop :=
  Continuous f ∧ ModBound a f b ∧
  ∃ g, ApproxSob f g ∧ ∀ n, SobBound (g n) b

def InX (a : ℝ) (f : Field) : Prop := ∃ b, XBound a f b

def SmallX (a : ℝ) (f : Field) (b : ℝ) : Prop := ∃ c < b, XBound a f c

end LogEuler.Plane.Rough
