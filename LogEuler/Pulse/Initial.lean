/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.InitialBounds
public import LogEuler.Pulse.InitialEnergy
public import LogEuler.Pulse.Basic
public import LogEuler.Pulse.Template
public import LogEuler.Pulse.Kernel

/-! The starting Euler datum and the strict velocity gradient bound after
adding one new profile. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

/-- Smooth seed with positive compressive rate at the origin and an
arbitrarily small full initial velocity derivative. -/
theorem seed (ε : ℝ) (he : 0 < ε) :
    ∃ f θ u, Shell f ∧ Closed (doublePower 0) f 1 θ u ∧
      (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧ 0 < rate (u 0) := by
  obtain ⟨G,hG,hpos⟩ := exists_positive
  exact seed_from hG hpos (fun h => (kernel_rate hG h).2) ε he

/-- The seed can also have arbitrarily small scalar gradient energy. -/
theorem seed_energy (ε a : ℝ) (he : 0 < ε) (ha : 0 < a) :
    ∃ f θ u, Shell f ∧ Closed (doublePower 0) f 1 θ u ∧
      (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧ 0 < rate (u 0) ∧ initialEnergy f ≤ a := by
  obtain ⟨f,θ,u,hf,h,hu,hp⟩ := seed ε he
  exact lower_seed hf h hu hp a ha

/-- A fixed range of positive amplitudes is admissible at every step.
Only the inner length scale needs to be adjusted to the previous datum. -/
theorem init_step {F : Field} (hF : Shell F) (h0 : moment F = 0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {f T θ u σ c},
      Shell f → Closed (doublePower 0) f T θ u →
      (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ σ) → σ < ε → |rate (u 0)| ≤ ε/4 →
      0 < c → c ≤ c₀ → ∀ᶠ L : ℝ in atTop, ∀ {η v},
      Closed (doublePower 0) (addShell f F c L) T η v →
      (∃ τ : ℝ, τ < ε ∧ ∀ x, ‖fderiv ℝ (v 0) x‖ ≤ τ) ∧ rate (v 0) = rate (u 0) :=
  init_step_of hF h0 (fun h => (kernel_rate hF h).2) (fun h => decay hF h)
    (fun ho h => diag ho h (t := 0) ⟨le_rfl, h.1.le⟩) ε he

end LogEuler.Plane.Pulse
