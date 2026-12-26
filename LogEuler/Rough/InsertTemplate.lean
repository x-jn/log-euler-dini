/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertTemplateScale
import LogEuler.Plateau

/-! Odd templates with prescribed transverse width and unit hyperbolic moment. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane.Rough.Insert

private def window (a b t : ℝ) : ℝ :=
  smoothTransition (t ^ 2 - a ^ 2) * smoothTransition (b ^ 2 - t ^ 2)

private theorem window_nonneg (a b t : ℝ) : 0 ≤ window a b t :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

private theorem window_pos {a b t : ℝ} (ha : 0 ≤ a) (hl : a < t) (hr : t < b) :
    0 < window a b t :=
  mul_pos (smoothTransition.pos_of_pos (sub_pos.mpr ((sq_lt_sq₀ ha (ha.trans hl.le)).mpr hl)))
    (smoothTransition.pos_of_pos (sub_pos.mpr
      ((sq_lt_sq₀ (ha.trans hl.le) (ha.trans (hl.trans hr).le)).mpr hr)))

private theorem window_range {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : window a b t ≠ 0) : |t| ∈ Icc a b := by
  have h₁ : a ^ 2 < t ^ 2 := by
    by_contra! ht
    exact h (by rw [window, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), zero_mul])
  have h₂ : t ^ 2 < b ^ 2 := by
    by_contra! ht
    exact h (by rw [window, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), mul_zero])
  exact ⟨(sq_le_sq₀ ha (abs_nonneg t)).mp (by rw [sq_abs]; exact h₁.le),
    (sq_le_sq₀ (abs_nonneg t) hb).mp (by rw [sq_abs]; exact h₂.le)⟩

private def raw (η : ℝ) (x : Point) : ℝ :=
  x.1 * x.2 * (window (η / 4) η x.1 * window 1 2 x.2)

private theorem raw_range {η : ℝ} (hη : 0 < η) {x : Point} (hx : raw η x ≠ 0) :
    |x.1| ∈ Icc (η / 4) η ∧ |x.2| ∈ Icc (1:ℝ) 2 := by
  unfold raw at hx
  have hw := right_ne_zero_of_mul hx
  exact ⟨window_range (by positivity) hη.le (left_ne_zero_of_mul hw),
    window_range zero_le_one zero_le_two (right_ne_zero_of_mul hw)⟩

private theorem raw_compact {η : ℝ} (hη : 0 < η) (hle : η ≤ 1) :
    HasCompactSupport (raw η) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_Icc (a := (-2:ℝ)) (b := 2))) ?_
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := raw_range hη (x := x) hx
  exact ⟨abs_le.mp (hx₁.2.trans hle), abs_le.mp hx₂.2⟩

private theorem raw_smooth (η : ℝ) : ContDiff ℝ ∞ (raw η) := by
  unfold raw window
  fun_prop

private theorem raw_agrees (η : ℝ) : agrees (raw η) := by
  intro x
  rw [raw, ← mul_assoc, ← pow_two]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (window_nonneg _ _ _) (window_nonneg _ _ _))

/-- On the support the denominator can be truncated below at one. -/
private theorem raw_continuous {η : ℝ} (hη : 0 < η) :
    Continuous (fun x => raw η x * moment x) := by
  have he : (fun x => raw η x * moment x) =
      fun x => raw η x * (x.1 * x.2 / (π * (max (Plane.sq x) 1) ^ 2)) := by
    funext x
    by_cases hx : raw η x = 0
    · simp [hx]
    have hs : 1 ≤ Plane.sq x := by
      have hh := one_le_pow₀ (raw_range hη hx).2.1 (n := 2)
      rw [sq_abs] at hh
      exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
    rw [moment, max_eq_left hs]
  rw [he]
  refine (raw_smooth η).continuous.mul (Continuous.div (by fun_prop)
    (by unfold Plane.sq; fun_prop) ?_)
  intro x
  have hp : 0 < max (Plane.sq x) 1 := zero_lt_one.trans_le (le_max_right _ _)
  exact (mul_pos pi_pos (pow_pos hp 2)).ne'

private theorem raw_mass {η : ℝ} (hη : 0 < η) (hle : η ≤ 1) :
    Integrable (fun x => raw η x * moment x) ∧ 0 < ∫ x, raw η x * moment x := by
  have hc := raw_continuous hη
  have hi : Integrable (fun x => raw η x * moment x) :=
    hc.integrable_of_hasCompactSupport ((raw_compact hη hle).mul_right (f' := moment))
  refine ⟨hi, integral_pos_of_integrable_nonneg_ne_zero (x := (η / 2, 3 / 2)) hc hi ?_ ?_⟩
  · intro x
    change 0 ≤ raw η x * moment x
    rw [moment, ← mul_div_assoc, mul_comm (raw η x)]
    exact div_nonneg (raw_agrees η x) (by positivity)
  · have h₁ : 0 < window (η/4) η (η/2) := window_pos (by positivity) (by linarith) (by linarith)
    have h₂ : 0 < window 1 2 (3/2) := window_pos (by norm_num) (by norm_num) (by norm_num)
    simp only [raw, moment, Plane.sq]
    positivity

/-- A single smooth sign-compatible template in the four prescribed rectangles. -/
theorem exists_template {η : ℝ} (hη : 0 < η) (hle : η ≤ 1) :
    ∃ F, Template η F := by
  obtain ⟨hi, hd⟩ := raw_mass hη hle
  let d := ∫ x, raw η x * moment x
  have hp : 0 < d := hd
  refine ⟨fun x => d⁻¹ * raw η x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rapid_of_smooth_compact (contDiff_const.mul (raw_smooth η))
      ((raw_compact hη hle).mul_left (f := fun _ => d⁻¹))
  · intro x y
    simp [raw, window]
  · intro x
    rw [mul_left_comm (x.1 * x.2)]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (raw_agrees η x)
  · exact fun _ hx => raw_range hη (right_ne_zero_of_mul hx)
  · simp_rw [mul_assoc d⁻¹]
    exact hi.const_mul _
  · simp_rw [mul_assoc d⁻¹]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hp.ne'

end LogEuler.Plane.Rough.Insert
