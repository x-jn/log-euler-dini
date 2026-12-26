/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakCubicBasic

/-! The part with both frequencies outside the unit ball. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Rough.Weak.Cubic

variable {f g h : Spec} {U V : Field}

theorem square_nn (f : Spec) : 0 ≤ squareNorm f := integral_nonneg fun _ => sq_nonneg _

theorem size_nn (f : Spec) : 0 ≤ size f := Real.sqrt_nonneg _

private theorem weighted_square (hf : L2 f) (hu : Measurable U) (hv : Measurable V)
    (hi : Integrable (fun t => U t ^ 4)) (hj : Integrable (fun t => V t ^ 4)) :
    Bound (fun z => (U z.1 * V z.2 * ‖f (z.1-z.2)‖)^2)
      (((∫ x, U x ^ 4) + (∫ x, V x ^ 4)) * squareNorm f) := by
  have h₁ := shifted left hf (U := fun x => U x ^ 4) (hu.pow_const 4)
    (fun x => by positivity) hi
  have h₂ := shifted right hf (U := fun x => V x ^ 4) (hv.pow_const 4)
    (fun x => by positivity) hj
  rw [add_mul]
  refine (h₁.add h₂.swap).mono ?_ (fun z => sq_nonneg _) ?_
  · exact (((hu.comp measurable_fst).mul (hv.comp measurable_snd)).mul
      (hf.1.comp left.1).norm).pow_const 2
  intro z
  change (U z.1 * V z.2 * ‖f (z.1-z.2)‖)^2 ≤
    U z.1 ^ 4 * ‖f (z.1-z.2)‖^2 + V z.2 ^ 4 * ‖f (z.1-z.2)‖^2
  rw [mul_pow, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith only [sq_nonneg (U z.1 ^ 2 - V z.2 ^ 2), sq_nonneg (U z.1 * V z.2)]

/-- This estimate uses separate fourth powers, so the two factors
can come from different multipliers. -/
theorem high (hf : L2 f) (hg : L2 g) (hh : L2 h)
    (hu : Measurable U) (hv : Measurable V) (hn : ∀ x, 0 ≤ U x) (hm : ∀ x, 0 ≤ V x)
    (hi : Integrable (fun t => U t ^ 4)) (hj : Integrable (fun t => V t ^ 4)) :
    Bound (fun z => U z.1 * ‖g z.1‖ * (V z.2 * ‖h z.2‖) * ‖f (z.1-z.2)‖)
      (√((∫ x, U x ^ 4) + (∫ x, V x ^ 4)) * size g * size h * size f) := by
  let X : Pair → ℝ := fun z => ‖g z.1‖ * ‖h z.2‖
  let Y : Pair → ℝ := fun z => U z.1 * V z.2 * ‖f (z.1-z.2)‖
  have hx : Integrable (fun z => X z^2) μ := by
    simp only [X, mul_pow]
    exact hg.2.mul_prod hh.2
  have he : (∫ z, X z^2 ∂μ) = squareNorm g * squareNorm h := by
    simp only [X, mul_pow, squareNorm]
    exact integral_prod_mul (μ := volume) (ν := volume)
      (fun x => ‖g x‖^2) (fun x => ‖h x‖^2)
  have hy := weighted_square hf hu hv hi hj
  have hxy := cauchy (X := X) (Y := Y) (fun z => by unfold X; positivity)
    (fun z => mul_nonneg (mul_nonneg (hn _) (hm _)) (norm_nonneg _)) hx hy.1
  have eq : (fun z : Pair => U z.1 * ‖g z.1‖ * (V z.2 * ‖h z.2‖) * ‖f (z.1-z.2)‖) =
      fun z => X z * Y z := by
    funext z
    unfold X Y
    ring
  rw [eq]
  refine ⟨hxy.1, hxy.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.2) (Real.sqrt_nonneg _)).trans_eq ?_
  have hu₀ : 0 ≤ (∫ x, U x ^ 4) := integral_nonneg (fun x => by positivity)
  have hv₀ : 0 ≤ (∫ x, V x ^ 4) := integral_nonneg (fun x => by positivity)
  rw [he, Real.sqrt_mul (square_nn g), Real.sqrt_mul (add_nonneg hu₀ hv₀)]
  unfold size
  ring

end LogEuler.Plane.Rough.Weak.Cubic
