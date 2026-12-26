/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateOdd
public import LogEuler.Accumulation
public import LogEuler.All.Angular
public import LogEuler.Saddle.Core

/-! Physical scales and Lagrangian pieces of a finite insertion. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

/-- The two enhanced families, excluding ordinary Euler. -/
def Enhanced (m : ℝ → ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ (m = logPower p ∨ m = doublePower p)

/-- Inverse physical radius. The first scale moves together with the block. -/
def scale (l N j : ℕ) : ℝ := (2:ℝ)^(l*(N+j))

def ringAt (R L : ℝ) (x : Point) : Prop := R⁻¹ ≤ L*‖x‖ ∧ L*‖x‖ ≤ R

def Ring (R L : ℝ) (f : Field) : Prop := ∀ x, f x ≠ 0 → ringAt R L x

def cost (m : ℝ → ℝ) (w L : ℝ) : ℝ := w / m L

def scaled (L c : ℝ) (f : Field) : Field := fun x => c * f (L • x)

def produce (m : ℝ → ℝ) (F : Field) (w L : ℝ) : Field :=
  scaled L (cost m w L) F

def patch (m : ℝ → ℝ) (F : Field) (l N : ℕ) (j : ℕ) : Field :=
  produce m F (N:ℝ)⁻¹ (scale l N j)

def packet (m : ℝ → ℝ) (F : Field) (l N : ℕ) : Field :=
  ∑ j ∈ Finset.range N, patch m F l N j

def carry (Φ : Saddle.Flow) (f : Field) : History := fun t x => f (Φ t x 0)

def center (v : VectorField) : ℝ := (fderiv ℝ v 0 (0,1)).2

def moment (x : Point) : ℝ := x.1*x.2 / (π * Plane.sq x ^ 2)

def Template (η : ℝ) (F : Field) : Prop :=
  Rapid F ∧ OddOdd F ∧ agrees F ∧
    (∀ x, F x ≠ 0 → |x.1| ∈ Icc (η/4) η ∧ |x.2| ∈ Icc (1:ℝ) 2) ∧
    Integrable (fun x => F x * moment x) ∧ (∫ x, F x * moment x) = 1

def Jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (L A : ℝ) (f : Point → E) : Prop :=
  ∀ i : ℕ, i ≤ k → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ A * L^i

def Dead (r : ℝ) (f : Field) : Prop := ∀ x, ‖x‖ ≤ r → f x = 0

def Exterior (m : ℝ → ℝ) (T : ℝ) (f : Field) (θ : History) (u : Wind) : Prop :=
  Closed m f T θ u ∧ HasCompactSupport f ∧ OddOdd f ∧ agrees f ∧
    (∃ r : ℝ, 0 < r ∧ Dead r f) ∧ (∀ t ∈ Icc 0 T, 0 ≤ center (u t))

variable {m : ℝ → ℝ}

theorem Enhanced.slow (hm : Enhanced m) : Higher.Slowly m := by
  obtain ⟨p,hp,rfl|rfl⟩ := hm
  · exact Higher.log_slow hp
  · exact Higher.double_slow hp

theorem Enhanced.symb (hm : Enhanced m) : SymbolBound m := by
  obtain ⟨p,hp,rfl|rfl⟩ := hm
  · exact SymbolBound.logPower_bound hp.le
  · exact SymbolBound.doublePower_bound hp.le

theorem Enhanced.mixed (hm : Enhanced m) : MixedEstimate m := by
  obtain ⟨p,hp,rfl|rfl⟩ := hm
  · exact logPower_mixed hp
  · exact doublePower_mixed hp

theorem scale_pos (l N j : ℕ) : 0 < scale l N j := by unfold scale; positivity

theorem cost_pos (hm : Enhanced m) {w L : ℝ} (hw : 0 < w) (hL : 0 < L) :
    0 < cost m w L := div_pos hw (hm.slow.1 L hL)

end LogEuler.Plane.Rough.Insert
