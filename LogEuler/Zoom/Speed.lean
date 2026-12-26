/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.MassCore
public import LogEuler.Zoom.SpeedMoment

/-!
# Uniform velocity estimates in the Euler scaling limit

The constants are independent of the zoom factor and of all derivatives
of the scalar. The estimate with an absolute mass bound needs no support
assumption. Both statements hold for every increasing slowly varying
multiplier with a positive polynomial heat law of fixed order.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
namespace LogEuler.Plane.Zoom
open Higher

variable {m : ℝ → ℝ} {μ : Measure ℝ} {n : ℕ} {f : Field}

private theorem bound_slice {A B C t : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hs : Size (profile n t) t C) (hb : ∀ z, ‖profile n t z‖ ≤ B / (t * √t))
    (hf : Rapid f) (hA : 0 ≤ A) (ha : ∀ z, |f z| ≤ A) (x : Point) :
    ‖slice n f t x‖ ≤ ((B + 2*C) * (A + ∫ z, |f z|)) * speedWeight t := by
  have hM : 0 ≤ ∫ z, |f z| := integral_nonneg fun _ => abs_nonneg _
  have h1 : ‖slice n f t x‖ ≤ A*C / √t := by
    have hi := hs.1.norm
    have he : Integrable (fun z => ‖profile n t (x-z)‖) ∧
        (∫ z, ‖profile n t (x-z)‖) = ∫ z, ‖profile n t z‖ := by
      rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
      exact ⟨hi.comp_sub_left x, integral_sub_left_eq_self (fun z => ‖profile n t z‖) _ x⟩
    calc
      _ ≤ ∫ z, A * ‖profile n t (x-z)‖ := by
        refine norm_integral_le_of_norm_le (he.1.const_mul A) (Eventually.of_forall fun z => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul, he.2, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hs.2.1 hA
  have h2 : ‖slice n f t x‖ ≤ (∫ z, |f z|) * B / (t * √t) := by
    calc
      _ ≤ ∫ z, |f z| * (B / (t * √t)) := by
        refine norm_integral_le_of_norm_le (hf.integrable.abs.mul_const _)
          (Eventually.of_forall fun z => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
      _ = _ := by rw [integral_mul_const, mul_div_assoc]
  rw [le_div_iff₀ (by positivity)] at h1 h2
  rw [speedWeight, mul_one_div, le_div_iff₀ (by positivity)]
  linarith only [h1, h2, mul_nonneg hB hA, mul_nonneg hC hM]

/-- One constant and one dilation threshold suffice for the whole class,
with linear dependence on the amplitude plus the absolute mass. -/
theorem linear_speed [SFinite μ] (hm : Law n m μ) (hs : Slowly m) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {f : Field} {u : Point → Point}, Velocity (normalized m L) f u → Rapid f →
        ∀ A : ℝ, 0 ≤ A → (∀ z, |f z| ≤ A) → ∀ x,
          ‖u x‖ ≤ K * (A + ∫ z, |f z|) := by
  obtain ⟨B, hB, hb⟩ := profile_sup n
  obtain ⟨C, hC', hc⟩ := size n
  have hC := zero_lt_one.trans_le hC'
  obtain ⟨D, hD, hd⟩ := uniform_speed_moment hm hs
  refine ⟨(B + 2*C) * D, by positivity, ?_⟩
  filter_upwards [hd] with L hL
  obtain ⟨ν, _, hl, hi, he⟩ := hL
  intro f u hv hf A hA ha x
  have hM : 0 ≤ ∫ z, |f z| := integral_nonneg fun _ => abs_nonneg _
  rw [(velocity hv hf hl x).2]
  calc
    _ ≤ ∫ t, ((B + 2*C) * (A + ∫ z, |f z|)) * speedWeight t ∂ν := by
      refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
      filter_upwards [hl.1] with t ht
      exact bound_slice ht hB hC.le (hc t ht) (hb t ht) hf hA ha x
    _ ≤ _ := by
      rw [integral_const_mul, mul_right_comm (B + 2*C) D]
      exact mul_le_mul_of_nonneg_left he (by positivity)

theorem mass_of_law [SFinite μ] (hm : Law n m μ) (hs : Slowly m) : MassSpeed m := by
  obtain ⟨K, hK, hk⟩ := linear_speed hm hs
  intro A hA
  refine ⟨K * (A+A), by positivity, ?_⟩
  filter_upwards [hk] with L hL
  intro f u hv hf ha hb x
  exact (hL hv hf A hA.le ha x).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hb A) hK.le)

private theorem support_mass {R A : ℝ} (hf : Rapid f) (hs : ∀ z, R < ‖z‖ → f z = 0)
    (ha : ∀ z, |f z| ≤ A) :
    (∫ z, |f z|) ≤ volume.real (Metric.closedBall (0 : Point) R) * A := by
  let D := Metric.closedBall (0 : Point) R
  have hD : IsCompact D := isCompact_closedBall _ _
  have hz (z : Point) (hz : z ∉ D) : |f z| = 0 := by
    apply abs_eq_zero.mpr
    apply hs
    simpa only [D, Metric.mem_closedBall, dist_zero_right, not_le] using hz
  have hi : IntegrableOn (fun z => |f z|) D := hf.integrable.abs.integrableOn
  have hc : IntegrableOn (fun _ : Point => A) D := integrableOn_const hD.measure_ne_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (setIntegral_mono_on hi hc hD.measurableSet (fun z _ => ha z)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

theorem speed_of_law [SFinite μ] (hm : Law n m μ) (hs : Slowly m) : Speed m := by
  obtain ⟨K, hK, hk⟩ := linear_speed hm hs
  intro R _
  let V := volume.real (Metric.closedBall (0 : Point) R)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨K * (1+V), by positivity, ?_⟩
  filter_upwards [hk] with L hL
  intro f u hv hf hR A hA ha x
  rw [mul_assoc, add_mul, one_mul]
  exact (hL hv hf A hA.le ha x).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (support_mass hf hR ha) A) hK.le)

theorem log_mass {p : ℝ} (hp : 0 < p) : MassSpeed (logPower p) := by
  obtain ⟨n, μ, _, hm⟩ := log_law hp
  exact mass_of_law hm (log_slow hp)

theorem double_mass {p : ℝ} (hp : 0 < p) : MassSpeed (doublePower p) := by
  obtain ⟨n, μ, _, hm⟩ := double_law hp
  exact mass_of_law hm (double_slow hp)

theorem log_speed {p : ℝ} (hp : 0 < p) : Speed (logPower p) := by
  obtain ⟨n, μ, _, hm⟩ := log_law hp
  exact speed_of_law hm (log_slow hp)

theorem double_speed {p : ℝ} (hp : 0 < p) : Speed (doublePower p) := by
  obtain ⟨n, μ, _, hm⟩ := double_law hp
  exact speed_of_law hm (double_slow hp)

end LogEuler.Plane.Zoom
