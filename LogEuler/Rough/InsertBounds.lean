/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertTrial

/-! Geometric bounds. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

def CloseToAxis (u : Wind) (S r e : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ x : Point, ‖x‖ ≤ r →
    |(fderiv ℝ (u t) x (1,0)).1 + strain u t| ≤ e ∧
    |(fderiv ℝ (u t) x (0,1)).2 - strain u t| ≤ e

def Bias (u v : Wind) (S e : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 S, ∀ x : Point,
    -e ≤ (fderiv ℝ (v t - u t) x (0,1)).2 ∧
    (fderiv ℝ (v t - u t) x (1,0)).1 ≤ e

def Distort (Φ : Saddle.Flow) (S D : ℝ) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ s ∈ Icc 0 S, ∀ x : Point, ‖Φ t x s‖ ≤ D*‖x‖

def Narrow (u : Wind) (t τ : ℝ) (x y : Point) : Prop :=
  exp (-action u t - 3*t) ≤ y.1/x.1 ∧ y.1/x.1 ≤ exp (-action u t + τ) ∧
  exp (action u t - τ) ≤ y.2/x.2 ∧ y.2/x.2 ≤ exp (action u t + 3*t)

def AxisBounds (v : VectorField) (e : ℝ) : Prop :=
  OneBound v (center v + e) ∧ ∀ x, -e ≤ (fderiv ℝ v x (0,1)).2 ∧
    (fderiv ℝ v x (1,0)).1 ≤ e

end LogEuler.Plane.Rough.Insert
