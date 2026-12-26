/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm
public import LogEuler.Zoom.EnergyUniformMoment
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! A frequency moment controlled by the amplitude and the Hessian in L¹. -/
@[expose] public section
noncomputable section
open Real MeasureTheory
namespace LogEuler.Plane.Rough

open Zoom

variable {f : Field} {b A : ℝ}

/-- One integration by parts on the whole plane. Rapid decay is sufficient,
without any support bound. -/
private theorem direction_l2 (hf : Rapid f) (hb : ∀ x, |f x| ≤ b) (ha : SobBound f A)
    {d : Point} (hd : ‖d‖ = 1) :
    (∫ x, (fderiv ℝ f x d)^2) ≤ b * A := by
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  let g := fun x => fderiv ℝ f x d
  have hg : Rapid g := rapid_direction hf d
  have hp : (∫ x, g x * g x) = -∫ x, fderiv ℝ g x d * f x :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume)
      hg.schwartz hf.schwartz d
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  obtain ⟨hi, hA⟩ := ha 2 le_rfl
  simp only [pow_two]
  rw [hp]
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const b) ?_).trans ?_
  · filter_upwards with x
    have h : ‖fderiv ℝ g x d‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
      refine ((fderiv ℝ g x).le_opNorm d).trans ?_
      rw [hd, mul_one]
      exact direction_gradient_le hf hd x
    rw [norm_mul, Real.norm_eq_abs (f x)]
    exact mul_le_mul h (hb x) (abs_nonneg _) (norm_nonneg _)
  · rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left hA hb'

/-- The two diagonals are unit directions in the maximum norm. Averaging
their energies gives the sum of the two squared coordinate derivatives. -/
theorem sob_energy_diag (hf : Rapid f) (hb : ∀ x, |f x| ≤ b) (ha : SobBound f A) :
    (∫ k, sq k * sq (transform f k)) ≤ (2*π)^2 * b * A := by
  let u : Point := (1,0) + (0,1)
  let v : Point := (1,0) - (0,1)
  have hu : ‖u‖ = 1 := by simp [u, Prod.norm_def]
  have hv : ‖v‖ = 1 := by simp [v, Prod.norm_def]
  have he : (fun x => sq (fderiv ℝ f x (1,0), fderiv ℝ f x (0,1))) =
      fun x => ((fderiv ℝ f x u)^2 + (fderiv ℝ f x v)^2) / 2 := by
    funext x
    dsimp only [u, v, sq]
    rw [map_add, map_sub]
    ring
  rw [(gradient_plancherel hf).2.2, he, integral_div,
    integral_add (angular_plancherel (rapid_direction hf u)).1
      (angular_plancherel (rapid_direction hf v)).1, mul_assoc _ b A]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith only [direction_l2 hf hb ha hu, direction_l2 hf hb ha hv]

theorem sob_energy (hf : Rapid f) (hb : ∀ x, |f x| ≤ b) (ha : SobBound f A) :
    (∫ k, sq k * sq (transform f k)) ≤ 2 * (2*π)^2 * b * A := by
  have h := sob_energy_diag hf hb ha
  have hn : 0 ≤ (∫ k, sq k * sq (transform f k)) := by
    apply integral_nonneg
    intro k
    unfold sq
    positivity
  linarith only [h, hn]

end LogEuler.Plane.Rough
