/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertFar
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform estimates on the central hole of a transported annulus. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ}

private theorem separated_from_ring {R L : ℝ} {x : Point} {f : Field} (hR : 1 ≤ R)
    (hL : 0 < L) (hx : L * ‖x‖ ≤ (2 * R)⁻¹) (hs : Ring R L f) :
    ∀ y, f y ≠ 0 → 2 ≤ L * (4 * R) * ‖x - y‖ := by
  intro y hy
  have hR' := zero_lt_one.trans_le hR
  have hlow := (hs _ hy).1
  rw [← one_div, div_le_iff₀ hR'] at hlow
  rw [← one_div, le_div_iff₀ (by positivity)] at hx
  have htri := norm_add_le (y - x) x
  rw [sub_add_cancel, norm_sub_rev] at htri
  linarith only [hx, hlow, mul_le_mul_of_nonneg_left htri (mul_pos hL hR').le]

/-- Inside half of the empty radius the annulus gives uniform control
of every velocity jet at its own scale. -/
theorem Enhanced.inner (hm : Enhanced m) (j : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {w : ℝ} {f : Field} {u : VectorField} {x : Point},
        L * ‖x‖ ≤ (2 * R)⁻¹ → Rapid f → Ring R L f →
        (∀ y, |f y| ≤ cost m w L) → Velocity m f u →
        ‖iteratedFDeriv ℝ j u x‖ ≤ C * w * L^j / L := by
  obtain ⟨C, hC, hb⟩ := hm.far j
  obtain ⟨a, ha⟩ := eventually_atTop.mp hb
  let V := 1 + volume.real (Metric.closedBall (0 : Point) R)
  have hV : 0 < V := add_pos_of_pos_of_nonneg zero_lt_one measureReal_nonneg
  have hR' := zero_lt_one.trans_le hR
  have h4 : 1 ≤ 4 * R := by linarith
  refine ⟨C * (2 * √(4 * R)) * (4 * R)^(1+j) * V, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop a,
    Zoom.normalized_potter hm.slow] with L hL haL hpot
  intro w f u x hx hf hs ha' hv
  have hp := hm.slow.1 L hL
  have hmass : 0 ≤ ∫ y, |f y| := integral_nonneg fun _ => abs_nonneg _
  have hratio := (div_le_iff₀ hp).mp (hpot (4 * R) h4)
  have he := ha _ (haL.trans (le_mul_of_one_le_right hL.le h4)) hf hv
    (separated_from_ring hR hL hx hs)
  calc
    _ ≤ C * (2 * √(4 * R) * m L) * (L * (4 * R))^(1+j) * (∫ y, |f y|) :=
      he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio hC.le) (by positivity)) hmass)
    _ ≤ C * (2 * √(4 * R) * m L) * (L * (4 * R))^(1+j) * (V * cost m w L / L^2) :=
      mul_le_mul_of_nonneg_left (hs.mass_bound hL hf ha') (by positivity)
    _ = _ := by
      rw [cost, mul_pow, pow_add L 1 j, pow_one]
      field_simp

/-- The departure from the linearization at the origin gains a factor
of the distance expressed in the annulus coordinates. -/
theorem Enhanced.linear_inner (hm : Enhanced m) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {w : ℝ} {f : Field} {u : VectorField} {x : Point},
        L * ‖x‖ ≤ (2 * R)⁻¹ → Rapid f → Ring R L f →
        (∀ y, |f y| ≤ cost m w L) → Velocity m f u →
        ‖fderiv ℝ u x - fderiv ℝ u 0‖ ≤ C * w * (L * ‖x‖) := by
  obtain ⟨C, hC, hb⟩ := hm.inner 2 hR
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hb] with L hL hinner
  intro w f u x hx hf hs ha hv
  have hu := hv.smooth_of_bound hm.symb hf.moments
  have hd := (hu.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hB : ∀ z ∈ Metric.closedBall (0 : Point) ‖x‖,
      ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C * w * L^2 / L := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hinner ((mul_le_mul_of_nonneg_left hz hL.le).trans hx) hf hs ha hv
  have he := (convex_closedBall (0 : Point) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) hB (Metric.mem_closedBall_self (norm_nonneg x))
    (show x ∈ Metric.closedBall (0 : Point) ‖x‖ by simp)
  rw [sub_zero] at he
  refine he.trans_eq ?_
  field_simp

end LogEuler.Plane.Rough.Insert
