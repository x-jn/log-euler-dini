/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Iteration

/-! Smooth Euler norm inflation with simultaneous initial gradient energy smallness. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

/-- Initial energy and initial velocity gradient can both be arbitrarily
small. The scalar is smooth with compact support disjoint from zero. -/
def EnergyPulse : Prop :=
  ∀ ε B : ℝ, 0 < ε → 0 < B → ∃ f T θ u, Shell f ∧
    Closed (doublePower 0) f T θ u ∧ T < ε ∧
    (∀ x, ‖fderiv ℝ (u 0) x‖ < ε) ∧
    Integrable (fun x => ‖fderiv ℝ f x‖^2) ∧ initialEnergy f ≤ ε ∧
    ∃ x, B < ‖fderiv ℝ (u T) x‖

/-- Every sufficiently short horizon admits a suitable datum reaching
the target no later than that horizon. The datum may depend on it. -/
theorem short_escape {ε B : ℝ} (he : 0 < ε) (hb : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T ∈ Ioc (0:ℝ) δ,
      ∃ f θ u, Shell f ∧ Closed (doublePower 0) f T θ u ∧
        (∀ x, ‖fderiv ℝ (u 0) x‖ < ε) ∧ initialEnergy f ≤ ε ∧ ¬ Cap u T B := by
  have hB := zero_lt_one.trans_le hb
  obtain ⟨f,θ,u,hf,h,hu,hp,hE⟩ := seed_energy (ε/4) (ε/4) (by positivity) (by positivity)
  obtain ⟨r,hr,hclose⟩ := Metric.continuousWithinAt_iff.mp
    (cont_rate h 0 (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)) _ (half_pos hp)
  refine ⟨min 1 (min (r/2) (1/B)),by positivity,?_⟩
  intro T hT
  obtain ⟨hT₁,hTr,hTB⟩ := (show T ≤ 1 ∧ T ≤ r/2 ∧ T ≤ 1/B by
    simpa only [le_min_iff] using hT.2)
  refine escape hf (h.restrict hT.1 hT₁) he hu hE (half_pos hp) ?_ hb ?_
  · intro t ht
    have hd : dist t 0 < r := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans_lt (hTr.trans_lt (half_lt_self hr))
    have hc : |rate (u t) - rate (u 0)| < rate (u 0)/2 := by
      simpa only [Real.dist_eq] using hclose (Icc_subset_Icc_right hT₁ ht) hd
    linarith only [(abs_lt.mp hc).1]
  · rw [mul_comm]
    exact (le_div_iff₀ hB).mp hTB

theorem energy_pulse : EnergyPulse := by
  intro ε B he hB
  let M := max 1 (max B ε)
  have hBM : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have heM : ε ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨δ,hd,hs⟩ := short_escape he (show 1 ≤ M from le_max_left _ _)
  obtain ⟨f,θ,u,hf,h,hu,hE,hc⟩ :=
    hs (min (ε/2) δ) ⟨lt_min (half_pos he) hd,min_le_right _ _⟩
  unfold Cap at hc
  push Not at hc
  obtain ⟨t,ht,x,hx⟩ := hc
  have hp : 0 < t := ht.1.lt_of_ne (by
    intro ht'
    subst t
    exact hx.not_ge ((hu x).le.trans heM))
  exact ⟨f,t,θ,u,hf,h.restrict hp ht.2,
    (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self he),hu,
    hf.energyIntegrable,hE,x,hBM.trans_lt hx⟩

theorem euler_pulse : Zoom.EulerPulse := by
  intro ε B he hB
  obtain ⟨f,T,θ,u,⟨hf,hodd,hc,hgap⟩,h,ht,hu,-,-,hh⟩ := energy_pulse ε B he hB
  exact ⟨f,T,θ,u,hf,hodd,hc,hgap,h,ht,fun x => (hu x).le,hh⟩

end LogEuler.Plane.Pulse
