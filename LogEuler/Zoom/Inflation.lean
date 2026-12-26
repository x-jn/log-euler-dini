/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Limit
public import LogEuler.Zoom.Burst
public import LogEuler.Pulse.EnergyPulse

/-! Norm inflation for every positive exponent of both exact multipliers. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

private theorem log_grows {g : ℝ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun r => log (1 + g r)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_mono
    (show ∀ r, g r ≤ 1 + g r from fun _ => le_add_of_nonneg_left zero_le_one) hg)

theorem single_infty : Tendsto single atTop atTop :=
  log_grows (g := fun r => r^2) (tendsto_pow_atTop (by decide))

variable {p : ℝ}

theorem log_infty (hp : 0 < p) : Tendsto (logPower p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp single_infty

theorem double_infty (hp : 0 < p) : Tendsto (doublePower p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp (log_grows single_infty)

theorem log_burst (hp : 0 < p) : Burst (logPower p) :=
  Shadows.burst (log_shadow hp) (log_infty hp) (log_bound hp) Pulse.euler_pulse

theorem double_burst (hp : 0 < p) : Burst (doublePower p) :=
  Shadows.burst (double_shadow hp) (double_infty hp) (double_bound hp) Pulse.euler_pulse

theorem single_burst : Burst single := by
  simpa only [show logPower 1 = single by ext x; exact rpow_one _] using log_burst zero_lt_one

end LogEuler.Plane.Zoom
