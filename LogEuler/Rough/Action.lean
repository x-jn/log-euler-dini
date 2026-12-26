/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Problem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Cumulative central strain in the increasing sequence of smooth approximations. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

def weight (p : ℕ → ℝ → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  exp (-4 * ∫ t in (0:ℝ)..s, p i t)

def model (p : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, weight p i s

def Increments (p : ℕ → ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ n, ContinuousOn (p n) (Icc 0 T)) ∧
  (∀ s ∈ Icc 0 T, p 0 s = 0) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ s ∈ Icc 0 T,
    0 ≤ p (n+1) s - p n s ∧
    exp (-C*s) * weight p n s - (1/2:ℝ)^(n+1) ≤ p (n+1) s - p n s ∧
    p (n+1) s - p n s ≤ exp (C*s) * weight p n s + (1/2:ℝ)^(n+1)

def peak (p : ℕ → ℝ → ℝ) (s : ℝ) : ℝ := ⨆ n, p n s

end LogEuler.Plane.Rough
