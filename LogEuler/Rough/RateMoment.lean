/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateAngular
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! A uniform bound on the central strain from a pointwise Hölder
condition at the origin, with no uniform smoothness assumption elsewhere. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {α M r : ℝ}

private theorem local_integrable (hα : 0 < α) (K r : ℝ) :
    Integrable ((Metric.ball (0:Point) r).indicator
      (fun x => K * ‖x‖^(-(2-α/2)))) := by
  have hd : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
  rw [Measure.volume_eq_prod ℝ ℝ,integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (by rw [hd]; decide)
    (α := 2-α/2) (C := |K|) ?_ ?_ ?_
  · rw [hd]; push_cast; linarith
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  · apply Measurable.aestronglyMeasurable
    fun_prop

/-- A local, one-point power modulus bounds the central strain for an
arbitrary positive logarithmic or iterated logarithmic power. The bound is
uniform over all smooth data with the same local constants and L¹ bound. -/
theorem strain_of_holder
    (hm : ∃ p : ℝ, 0 < p ∧ (m = logPower p ∨ m = doublePower p))
    (hα : 0 < α) (hM : 0 < M) (hr : 0 < r) (b : ℝ) :
    ∃ K : ℝ, ∀ {f : Field} {u : Point → Point}, Rapid f → Velocity m f u →
      f 0 = 0 → (∫ x, ‖f x‖) ≤ b →
      (∀ x : Point, 0 < ‖x‖ → ‖x‖ < r → |f x| ≤ M * ‖x‖^α) →
      |(fderiv ℝ u 0 (1,0)).1| ≤ K := by
  have hmix : MixedEstimate m := by
    obtain ⟨p,hp,he|he⟩ := hm
    · exact he.symm ▸ logPower_mixed hp
    · exact he.symm ▸ doublePower_mixed hp
  obtain ⟨d,_,⟨B,hB,hd⟩,hrep⟩ := hmix
  obtain ⟨C,hC,hbound⟩ := angular_majorant hm hα hB hd
  let ρ := min r 1
  have hρ : 0 < ρ := lt_min hr zero_lt_one
  let L := C * radialMajorant α ρ
  have hL : 0 ≤ L := mul_nonneg hC.le (radialMajorant_nonneg _ _)
  let A := M * C * 5^(α/4)
  have hA : 0 < A := by unfold A; positivity
  let F := (Metric.ball (0:Point) ρ).indicator (fun x => A * ‖x‖^(-(2-α/2)))
  have hi : Integrable F := local_integrable hα A ρ
  have hF (x : Point) : 0 ≤ F x :=
    indicator_nonneg (fun _ _ => by positivity) _
  refine ⟨(∫ x, F x) + L*b, ?_⟩
  intro f u hf hv h0 hb hh
  have hpair := (hrep hv hf h0).2
  rw [← abs_neg, hpair, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, F x + L * ‖f x‖ := by
      refine norm_integral_le_of_norm_le (hi.add (hf.integrable.norm.const_mul L)) ?_
      filter_upwards with x
      have hnn := mul_nonneg hL (norm_nonneg (f x))
      rw [Real.norm_eq_abs,abs_mul]
      rcases (norm_nonneg x).eq_or_lt with hx|hx
      · rw [norm_eq_zero.mp hx.symm,h0,abs_zero,zero_mul]
        exact add_nonneg (hF 0) (mul_nonneg hL (norm_nonneg _))
      rcases lt_or_ge ‖x‖ ρ with hs|hs
      · apply le_add_of_le_of_nonneg _ hnn
        have hin : x ∈ Metric.ball (0:Point) ρ := by simpa using hs
        rw [show F x = A * ‖x‖^(-(2-α/2)) from indicator_of_mem hin _]
        calc
          _ ≤ M * ‖x‖^α * (C * radialMajorant α ‖x‖) :=
            mul_le_mul (hh x hx (hs.trans_le (min_le_left _ _))) (hbound x hx)
              (abs_nonneg _) (by positivity)
          _ = M*C * (‖x‖^α * radialMajorant α ‖x‖) := by ring
          _ ≤ M*C * (5^(α/4) * ‖x‖^(-(2-α/2))) :=
            mul_le_mul_of_nonneg_left
              (radialMajorant_near hα hx (hs.le.trans (min_le_right _ _))) (by positivity)
          _ = _ := by unfold A; ring
      · apply le_add_of_nonneg_of_le (hF x)
        rw [Real.norm_eq_abs,mul_comm L]
        exact mul_le_mul_of_nonneg_left ((hbound x hx).trans
          (mul_le_mul_of_nonneg_left (radialMajorant_anti hα hρ hs) hC.le)) (abs_nonneg _)
    _ ≤ (∫ x, F x) + L*b := by
      rw [integral_add hi (hf.integrable.norm.const_mul _),integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hL)

end LogEuler.Plane.Rough
