/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.EnergyUniformMoment
public import LogEuler.Zoom.SpeedRatio

/-!
# Uniform convergence of the critical energy

The scalar can vary with the zoom parameter. A common support radius and
a uniform spatial Hessian bound suffice. Small and large frequencies cost
the zeroth and fourth moments respectively. On the remaining annulus,
slow variation at just two radii and monotonicity give uniform control.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ}

/-- A weighted uniform estimate. The value of the symbol at zero is free. -/
theorem normalized_square_error (hm : Higher.Slowly m) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℝ, 0 ≤ r →
      r^2 * |(normalized m L r)^2 - 1| ≤ a * (1+(r^2)^2) := by
  have ht {r : ℝ} (hr : 0 < r) :
      Tendsto (fun L => (normalized m L r)^2) atTop (𝓝 1) := by
    simpa only [one_pow] using (Slowly.ratio hm hr).pow 2
  filter_upwards [eventually_gt_atTop (0:ℝ), normalized_potter hm,
    (ht ha).eventually (lt_mem_nhds (show 1-a < 1 by linarith)),
    (ht (by positivity : 0 < 4/a)).eventually (gt_mem_nhds (show 1 < 1+a by linarith))]
      with L hL hu hlow hhigh
  have hpos (r : ℝ) (hr : 0 < r) : 0 < normalized m L r :=
    div_pos (hm.1 _ (mul_pos hL hr)) (hm.1 _ hL)
  have hmono (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) :
      (normalized m L r)^2 ≤ (normalized m L s)^2 := by
    refine pow_le_pow_left₀ (hpos r hr).le ?_ 2
    exact div_le_div_of_nonneg_right
      (hm.2.1 _ _ (mul_pos hL hr) (mul_le_mul_of_nonneg_left hrs hL.le)) (hm.1 _ hL).le
  intro r hr
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0]
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, mul_one] using ha.le
  rcases le_total r a with hs | hs
  · have hb : (normalized m L r)^2 ≤ 1 := by
      refine (hmono r 1 h0 (hs.trans ha1)).trans_eq ?_
      simp [normalized, (hm.1 _ hL).ne']
    have h : |(normalized m L r)^2 - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (normalized m L r)]
    calc
      _ ≤ r^2 := mul_le_of_le_one_right (sq_nonneg _) h
      _ ≤ a := (pow_le_pow_left₀ hr hs 2).trans (by nlinarith)
      _ ≤ _ := le_mul_of_one_le_right ha.le (le_add_of_nonneg_right (sq_nonneg _))
  rcases le_total r (4/a) with hb | hb
  · have h : |(normalized m L r)^2 - 1| ≤ a := by
      rw [abs_le]
      exact ⟨by linarith only [hlow, hmono a r ha hs],
        by linarith only [hhigh, hmono r _ h0 hb]⟩
    calc
      _ ≤ r^2 * a := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_comm (r^2)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r^2-1)]) ha.le
  have hb' : 4 ≤ r*a := (div_le_iff₀ ha).mp hb
  have h1 : 1 ≤ r := by nlinarith
  have hp := pow_le_pow_left₀ (hpos r h0).le (hu r h1) 2
  rw [mul_pow, sq_sqrt hr] at hp
  have h2 : 4*r ≤ a * r^2 := by nlinarith only [mul_le_mul_of_nonneg_right hb' hr]
  have h : |(normalized m L r)^2 - 1| ≤ a * r^2 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (normalized m L r)]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by linarith only [ha])

/-- Uniform convergence to the actual Euler energy, including a lower bound.
The scalar is quantified after the threshold for the dilation. -/
theorem energy_uniform_limit (hm : Higher.Slowly m) {R H ε : ℝ}
    (hr : 0 < R) (hh : 0 < H) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Field}, Rapid g → (∀ x, R < ‖x‖ → g x = 0) →
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ H) →
      |gradEnergy (normalized m L) g - gradEnergy (doublePower 0) g| ≤ ε := by
  obtain ⟨M, hM, hmb⟩ := uniform_fourier_moment hr hh
  let a := min 1 (ε / M)
  have ha : 0 < a := lt_min zero_lt_one (div_pos he hM)
  have hε : a*M ≤ ε := (le_div_iff₀ hM).mp (min_le_right _ _)
  filter_upwards [eventually_gt_atTop (0:ℝ), normalized_square_error hm ha (min_le_left _ _)]
    with L hL h
  intro g hg hs hb
  obtain ⟨hi, hi'⟩ := hmb hg hs hb
  rw [gradEnergy, gradEnergy, ← integral_sub (gradFinite_normalized hm hg hL)
    (gradFinite_euler hg), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ k, a * ((1+(sq k)^2) * sq (transform g k)) := by
      refine norm_integral_le_of_norm_le (hi.const_mul a) ?_
      filter_upwards with k
      have hk := h (√(sq k)) (sqrt_nonneg _)
      rw [sq_sqrt (sq_nn k)] at hk
      rw [doublePower, Real.rpow_zero, one_pow, mul_one, ← sub_mul,
        ← mul_sub_one, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nn k),
        Real.norm_of_nonneg (sq_nn (transform g k)), Real.norm_eq_abs, ← mul_assoc a]
      exact mul_le_mul_of_nonneg_right hk (sq_nn _)
    _ ≤ a*M := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hi' ha.le
    _ ≤ ε := hε

/-- Bound in terms of the spatial operator norm used for shell insertions. -/
theorem energy_uniform (hm : Higher.Slowly m) {R H ε : ℝ}
    (hr : 0 < R) (hh : 0 < H) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Field}, Rapid g → (∀ x, R < ‖x‖ → g x = 0) →
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ H) →
      gradEnergy (normalized m L) g ≤ 4*(2*π)^2 * Pulse.initialEnergy g + ε := by
  filter_upwards [energy_uniform_limit hm hr hh he] with L hL
  intro g hg hs hb
  have h := (abs_le.mp (hL hg hs hb)).2
  linarith only [h, energy_control_rapid hg,
    mul_nonneg (sq_nonneg (2*π)) (Pulse.initialEnergy_nonneg g)]

end LogEuler.Plane.Zoom
