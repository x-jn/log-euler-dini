/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.InitialEnergy
public import LogEuler.Zoom.FrequencyEnergy
public import LogEuler.Zoom.PlancherelPair

/-! The Euler Fourier energy and the physical gradient cost of an insertion. -/
@[expose] public section
noncomputable section
open MeasureTheory Real
namespace LogEuler.Plane.Zoom

variable {f : Field}

/-- In angular frequency the only normalization is the planar Jacobian. -/
theorem euler_energy_eq (hf : Rapid f) :
    gradEnergy (doublePower 0) f =
      (2*π)^2 * ∫ x, sq (fderiv ℝ f x (1,0), fderiv ℝ f x (0,1)) := by
  simpa only [gradEnergy, doublePower, Real.rpow_zero, one_pow, mul_one]
    using (gradient_plancherel hf).2.2

/-- The Euler energy is bounded by the squared cost in the product norm. -/
theorem energy_control_rapid (hf : Rapid f) :
    gradEnergy (doublePower 0) f ≤ (2*π)^2 * Pulse.initialEnergy f := by
  rw [euler_energy_eq hf, Pulse.initialEnergy]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (gradient_plancherel hf).2.1 (gradient_norm_integrable hf)
      (fun x => coord_sq_le_opNorm_sq (fderiv ℝ f x))) (sq_nonneg _)

/-- In the reverse direction the product norm costs at most a factor two. -/
theorem energy_reverse_rapid (hf : Rapid f) :
    (2*π)^2 * Pulse.initialEnergy f ≤ 2 * gradEnergy (doublePower 0) f := by
  rw [euler_energy_eq hf, Pulse.initialEnergy, mul_left_comm (2:ℝ) ((2*π)^2),
    ← integral_const_mul (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (gradient_norm_integrable hf) ((gradient_plancherel hf).2.1.const_mul 2)
      (fun x => opNorm_sq_le_twice_coord_sq (fderiv ℝ f x))) (sq_nonneg _)

theorem energy_control (hf : Pulse.Shell f) :
    gradEnergy (doublePower 0) f ≤ (2*π)^2 * Pulse.initialEnergy f :=
  energy_control_rapid hf.1

end LogEuler.Plane.Zoom
