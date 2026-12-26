/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
public import LogEuler.Rough.WeakCubicBasic

/-! A finite frequency-ball volume for the regular input and a separate
low-frequency estimate for the endpoint without a square-integrable multiplier. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Rough.Weak.Cubic

def small : Set Point := {x | ‖x‖ ≤ 1}
def large : Set Point := {x | 1 < ‖x‖}

theorem small_meas : MeasurableSet small :=
  measurableSet_le continuous_norm.measurable measurable_const

theorem large_meas : MeasurableSet large :=
  measurableSet_lt measurable_const continuous_norm.measurable

def near (R : Field) : Field := small.indicator fun x => ‖x‖ * R x
def far (R : Field) : Field := large.indicator fun x => ‖x‖ * R x
def flag : Field := small.indicator fun _ => 1

variable {R : Field} {p b : ℝ} {g h : Spec}

theorem near_meas (hm : Measurable R) : Measurable (near R) :=
  (continuous_norm.measurable.mul hm).indicator small_meas

theorem far_meas (hm : Measurable R) : Measurable (far R) :=
  (continuous_norm.measurable.mul hm).indicator large_meas

theorem near_nn (hn : ∀ x, 0 ≤ R x) (x : Point) : 0 ≤ near R x :=
  indicator_nonneg (fun t _ => mul_nonneg (norm_nonneg _) (hn t)) x

theorem far_nn (hn : ∀ x, 0 ≤ R x) (x : Point) : 0 ≤ far R x :=
  indicator_nonneg (fun t _ => mul_nonneg (norm_nonneg _) (hn t)) x

theorem far_le {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, 1 < ‖x‖ → ‖x‖ * R x ≤ C)
    (x : Point) : far R x ≤ C := by
  by_cases hx : x ∈ large
  · rw [far, indicator_of_mem hx]
    exact hb x hx
  · rw [far, indicator_of_notMem hx]
    exact hc

theorem near_far (R : Field) (g : Spec) (x : Point) :
    Vel R g x = near R x * ‖g x‖ + far R x * ‖g x‖ := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [near, far, indicator_of_mem (show x ∈ small from hx),
      indicator_of_notMem (show x ∉ large from not_lt.mpr hx), zero_mul, add_zero]
    rfl
  · rw [near, far, indicator_of_notMem (show x ∉ small from hx),
      indicator_of_mem (show x ∈ large from lt_of_not_ge hx), zero_mul, zero_add]
    rfl

private theorem power_cut {D : Set Point} (hm : MeasurableSet D)
    {n : ℕ} (hn : n ≠ 0) (hi : IntegrableOn (fun x => (‖x‖ * R x)^n) D) :
    Integrable (fun x => (D.indicator (fun x => ‖x‖ * R x) x)^n) := by
  have he : (fun x => (D.indicator (fun x => ‖x‖ * R x) x)^n) =
      D.indicator (fun x => (‖x‖ * R x)^n) := by
    funext x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_pow hn]
  rw [he]
  exact (integrable_indicator_iff hm).mpr hi

theorem far_four (hi : IntegrableOn (fun x => (‖x‖ * R x)^4) large) :
    Integrable (fun x => far R x ^ 4) := power_cut large_meas (by norm_num) hi

theorem vel_meas (hm : Measurable R) (hg : L2 g) : Measurable (Vel R g) :=
  (continuous_norm.measurable.mul hm).mul hg.1.norm

theorem vel_nn (hn : ∀ x, 0 ≤ R x) (g : Spec) (x : Point) : 0 ≤ Vel R g x :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (hn x)) (norm_nonneg _)

private theorem flag_sq : Integrable (fun x => flag x ^ 2) := by
  have hs : small = Metric.closedBall (0:Point) 1 :=
    Set.ext fun _ => mem_closedBall_zero_iff.symm
  have hi : IntegrableOn (fun _ : Point => (1:ℝ)) small :=
    integrableOn_const (by rw [hs]; exact (isCompact_closedBall _ _).measure_lt_top.ne)
  have he : (fun x => flag x ^ 2) = flag := by
    funext x
    unfold flag
    by_cases hx : x ∈ small
    · rw [indicator_of_mem hx, one_pow]
    · rw [indicator_of_notMem hx, zero_pow (by norm_num : 2 ≠ 0)]
  rw [he]
  exact (integrable_indicator_iff small_meas).mpr hi

def radiusCost := √(∫ x, flag x ^ 2)

theorem near_regular (hn : ∀ x, 0 ≤ R x) (hi : regular R g) :
    Integrable (fun x => near R x * ‖g x‖) ∧
    (∫ x, near R x * ‖g x‖) ≤ radiusCost * √(∫ x, Vel R g x ^ 2) := by
  have he : (fun x => near R x * ‖g x‖) = fun x => flag x * Vel R g x := by
    funext x
    unfold near flag Vel
    by_cases hx : x ∈ small
    · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul, zero_mul]
  rw [he]
  exact cauchy (X := flag) (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (vel_nn hn g) flag_sq hi

/-- The extra Fourier supremum is used only when p = 0. -/
theorem near_input (hp : 0 ≤ p) (hm : Measurable R) (hn : ∀ x, 0 ≤ R x)
    (hi : IntegrableOn (fun x => ‖x‖ * R x) small)
    (hj : 0 < p → IntegrableOn (fun x => (‖x‖ * R x)^2) small) :
    ∃ L : ℝ, 0 < L ∧ ∀ {h : Spec} {b : ℝ}, L2 h → 0 ≤ b →
      (p = 0 → ∀ k, ‖h k‖ ≤ b) →
      Integrable (fun x => near R x * ‖h x‖) ∧
      (∫ x, near R x * ‖h x‖) ≤ L * (size h + b) := by
  rcases hp.eq_or_lt with he|he
  · have hL : 0 ≤ (∫ x, near R x) := integral_nonneg (near_nn hn)
    refine ⟨1 + (∫ x, near R x), by positivity, ?_⟩
    intro h b hh hb hh'
    have hv : Integrable (near R) := (integrable_indicator_iff small_meas).mpr hi
    have h₁ := hv.mul_const b
    have hl (x : Point) : near R x * ‖h x‖ ≤ near R x * b :=
      mul_le_mul_of_nonneg_left (hh' he.symm x) (near_nn hn x)
    have h₂ : Integrable (fun x => near R x * ‖h x‖) := by
      refine h₁.mono' ((near_meas hm).mul hh.1.norm).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (near_nn hn x) (norm_nonneg _))]
      exact hl x
    refine ⟨h₂, (integral_mono h₂ h₁ hl).trans ?_⟩
    rw [integral_mul_const]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hb (by positivity)
  · have hfi : Integrable (fun x => near R x ^ 2) :=
      power_cut small_meas (by norm_num) (hj he)
    refine ⟨1 + √(∫ x, near R x ^ 2), by positivity, ?_⟩
    intro h b hh hb _
    have hc := cauchy (near_nn hn) (fun x => norm_nonneg (h x)) hfi hh.2
    exact ⟨hc.1, hc.2.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_right hb) (Real.sqrt_nonneg _) (by positivity))⟩

end LogEuler.Plane.Rough.Weak.Cubic
