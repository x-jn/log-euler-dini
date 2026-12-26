/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Core
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The scalar amplitude and spatial dilation in the real Fourier convention.
Keeping the two parameters independent permits the inverse transformation
without imposing any normalization at unit frequency. -/
@[expose] public section
noncomputable section
open MeasureTheory Real
namespace LogEuler.Plane.Zoom

variable {L c : ℝ} {m p : ℝ → ℝ} {f : Field}

/-- Jacobian formula for spatial dilation in two dimensions. -/
theorem int_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hL : 0 < L) (g : Point → E) :
    (∫ k : Point, g (L • k)) = (L^2)⁻¹ • ∫ k, g k := by
  rw [Measure.volume_eq_prod ℝ ℝ,
    Measure.integral_comp_smul_of_nonneg _ g L (hR := hL.le),
    show Module.finrank ℝ Point = 2 by simp [Point, Module.finrank_prod]]

/-- Dilation preserves and reflects Bochner integrability. -/
theorem integrable_scale {E : Type} [NormedAddCommGroup E]
    (hL : 0 < L) (g : Point → E) :
    Integrable (fun k : Point => g (L • k)) ↔ Integrable g := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact integrable_comp_smul_iff _ g hL.ne'

private theorem dot_scale (L : ℝ) (k x : Point) : dot (L • k) x = dot k (L • x) := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem transform_scale (hL : 0 < L) (c : ℝ) (f : Field) (k : Point) :
    transform (fun x => c • f (L • x)) (L • k) =
      (c * (L^2)⁻¹) • transform f k := by
  apply Prod.ext
  · change (∫ x : Point, c * f (L • x) * cos (dot (L • k) x)) =
      c * (L^2)⁻¹ * (∫ x, f x * cos (dot k x))
    simp_rw [dot_scale, mul_assoc c]
    rw [integral_const_mul, int_scale hL (fun x => f x * cos (dot k x)), smul_eq_mul]
  · change (∫ x : Point, -(c * f (L • x) * sin (dot (L • k) x))) =
      c * (L^2)⁻¹ * (∫ x, -(f x * sin (dot k x)))
    simp_rw [dot_scale, mul_assoc c, ← mul_neg c]
    rw [integral_const_mul, int_scale hL (fun x => -(f x * sin (dot k x))), smul_eq_mul]

private theorem drift_scale (hL : 0 < L) (hm : ∀ r, p r = c * m (L*r)) (k : Point) :
    c • drift m (L • k) = L⁻¹ • drift p k := by
  have hp (r : ℝ) : c * potential m (L*r) * L = L⁻¹ * potential p r := by
    by_cases hr : r = 0
    · simp [hr, potential]
    rw [potential, ite_eq_right (mul_ne_zero hL.ne' hr), potential, ite_eq_right hr, hm]
    field_simp
  have hs : √((L • k).1 ^ 2 + (L • k).2 ^ 2) = L * √(k.1 ^ 2 + k.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow]
    rw [← mul_add, sqrt_mul (sq_nonneg L), sqrt_sq hL.le]
  have hr : (-((L • k).2), (L • k).1) = L • (-k.2, k.1) := by simp [Prod.smul_mk]
  rw [drift, drift, hs, hr, smul_smul, smul_smul, hp, smul_smul]

private theorem wave_scale (hL : 0 < L) (hm : ∀ r, p r = c * m (L*r))
    (f : Field) (x k : Point) :
    wave m (fun y => c • f (L • y)) x (L • k) =
      (L^2)⁻¹ • (L⁻¹ • wave p f (L • x) k) := by
  have hs : -sineFactor (fun y => c • f (L • y)) x (L • k) =
      ((L^2)⁻¹ * -sineFactor f (L • x) k) * c := by
    unfold sineFactor
    rw [transform_scale hL, dot_scale]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  change (-sineFactor _ _ _) • drift m (L • k) =
    (L^2)⁻¹ • (L⁻¹ • ((-sineFactor f (L • x) k) • drift p k))
  rw [hs, mul_smul, drift_scale hL hm, mul_smul, smul_comm (-sineFactor _ _ _)]

/-- Covariance of the full Fourier velocity law, including convergence of
both transforms and the inverse integral. -/
theorem velocity_rescale {v : Point → Point} (hL : 0 < L)
    (hm : ∀ r, p r = c * m (L*r)) (hv : Velocity p f v) :
    Velocity m (fun x => c • f (L • x)) (reduceV L v) := by
  have hi : Integrable (fun x : Point => c • f (L • x)) :=
    ((integrable_scale hL f).mpr hv.1).smul c
  refine ⟨hi, ?_, fun x => ?_⟩
  · intro k
    have hc := hi.mul_bdd (g := fun y => cos (dot k y)) (c := 1)
      (by unfold dot; fun_prop) (ae_of_all _ fun y => by
        simpa only [Real.norm_eq_abs] using abs_cos_le_one (dot k y))
    have hs := hi.mul_bdd (g := fun y => sin (dot k y)) (c := 1)
      (by unfold dot; fun_prop) (ae_of_all _ fun y => by
        simpa only [Real.norm_eq_abs] using abs_sin_le_one (dot k y))
    exact ⟨hc, hs.neg⟩
  · obtain ⟨hw,hv'⟩ := hv.2.2 (L • x)
    let g := wave m (fun y => c • f (L • y)) x
    have he : (fun k : Point => g (L • k)) =
        fun k => (L^2)⁻¹ • (L⁻¹ • wave p f (L • x) k) := funext (wave_scale hL hm f x)
    have hj : (∫ k, g k) = L⁻¹ • ∫ k, wave p f (L • x) k := by
      apply (smul_right_inj (inv_ne_zero (pow_ne_zero 2 hL.ne'))).mp
      rw [← int_scale hL g, he, integral_smul, integral_smul]
    refine ⟨(integrable_scale hL g).mp ?_, ?_⟩
    · rw [he]
      exact (hw.smul L⁻¹).smul (L^2)⁻¹
    · change L⁻¹ • v (L • x) = ((2*π)^2)⁻¹ • ∫ k, g k
      rw [hv', hj, smul_comm L⁻¹]

end LogEuler.Plane.Zoom
