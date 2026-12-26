/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Common flow and fixed exterior in a smooth perturbation test. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

def wind (m : ℝ → ℝ) (f : Field) : VectorField := fun x =>
  ((2*π)^2)⁻¹ • ∫ k, wave m f x k

def strain (u : Wind) (s : ℝ) := center (u s)
def action (u : Wind) (s : ℝ) := ∫ r in (0:ℝ)..s, strain u r

/-- The bound applies at positive times up to S.
The zero length test contains no a priori norm hypothesis. -/
def Trial (m : ℝ → ℝ) (T : ℝ) (f g : Field) (u : Wind) (U S : ℝ)
    (ψ : History) (v : Wind) (Φ : Saddle.Flow) : Prop :=
  Closed m (f+g) U ψ v ∧ U ≤ T ∧ S ∈ Icc 0 U ∧ Saddle.Tracks v U Φ ∧
    Saddle.Area Φ U ∧ ∀ s ∈ Ioc 0 S, OneBound (v s - u s) 2

def band (m : ℝ → ℝ) (F : Field) (l N : ℕ) (Φ : Saddle.Flow) (j : ℕ) :
    History := carry Φ (patch m F l N j)

def group (m : ℝ → ℝ) (F : Field) (l N : ℕ) (Φ : Saddle.Flow) (s : ℝ) : Field :=
  ∑ j ∈ Finset.range N, band m F l N Φ j s

def error (f : Field) (θ : History) (Φ : Saddle.Flow) : History :=
  fun s => carry Φ f s - θ s

def piece (f g : Field) : Prop := ∀ x : Point, g =ᶠ[𝓝 x] 0 ∨ g =ᶠ[𝓝 x] f

variable {m : ℝ → ℝ} {T U S t : ℝ} {f g : Field} {θ ψ : History} {u v : Wind}
  {Φ : Saddle.Flow}

theorem Trial.hU (h : Trial m T f g u U S ψ v Φ) (ht : t ∈ Icc 0 S) : t ∈ Icc 0 U :=
  ⟨ht.1,ht.2.trans h.2.2.1.2⟩

theorem Trial.hT (h : Trial m T f g u U S ψ v Φ) (ht : t ∈ Icc 0 S) : t ∈ Icc 0 T :=
  ⟨ht.1,(h.hU ht).2.trans h.2.1⟩

theorem Trial.tracks (h : Trial m T f g u U S ψ v Φ) : Saddle.Tracks v U Φ :=
  h.2.2.2.1

theorem Trial.area (h : Trial m T f g u U S ψ v Φ) : Saddle.Area Φ U :=
  h.2.2.2.2.1

theorem Trial.bound (h : Trial m T f g u U S ψ v Φ) : ∀ s ∈ Ioc 0 S, OneBound (v s - u s) 2 :=
  h.2.2.2.2.2

theorem Trial.shrink (h : Trial m T f g u U S ψ v Φ) (ht : t ∈ Icc 0 S) :
    Trial m T f g u U t ψ v Φ :=
  ⟨h.1,h.2.1,h.hU ht,h.tracks,h.area,fun r hr => h.bound r ⟨hr.1,hr.2.trans ht.2⟩⟩

theorem Exterior.odd (h : Exterior m T f θ u) : OddOdd f := h.2.2.1
theorem Exterior.agree (h : Exterior m T f θ u) : agrees f := h.2.2.2.1

theorem Exterior.dead (h : Exterior m T f θ u) : ∃ r : ℝ, 0 < r ∧ Dead r f := h.2.2.2.2.1
theorem Exterior.sign (h : Exterior m T f θ u) : ∀ t ∈ Icc 0 T, 0 ≤ strain u t :=
  h.2.2.2.2.2

end LogEuler.Plane.Rough.Insert
