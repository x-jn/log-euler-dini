/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakResolventBasic
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrable commutator kernels and their variation on a spectral band. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak.ResolventSum

abbrev Pair := Point × Point
abbrev μ : Measure Pair := (volume : Measure Point).prod volume

def pair (A g : Spec) (w : Field) (x : Pair) : ℂ :=
  ((w (x.1 - x.2) : ℂ) - w x.1) * form A g g x.1 x.2

variable {A g : Spec} {B l u δ : ℝ} {v w : Field}

theorem pair_integral (hA : Strain A B) (hg : L2 g) (hb : band l u g)
    (hw : L2 (mul w g)) :
    Integrable (pair A g w) μ ∧
      (∫ x, pair A g w x ∂μ) =
        trilinear A (mul w g) g - trilinear A g (mul w g) := by
  have h₁ := form_integrable hA hw hg hb
  have h₂ := form_integrable hA hg hw (hb.mul _)
  have he : pair A g w =
      Function.uncurry (form A (mul w g) g) - Function.uncurry (form A g (mul w g)) := by
    funext x
    simp only [pair, Pi.sub_apply, Function.uncurry,
      form, mul, map_mul, Complex.conj_ofReal]
    ring
  rw [he]
  refine ⟨h₁.sub h₂, ?_⟩
  exact (integral_sub' h₁ h₂).trans
    (congrArg₂ (· - ·) (integral_prod _ h₁) (integral_prod _ h₂))

private theorem pair_error_point (hb : band l u g)
    (he : ∀ k, Plane.sq k ∈ Icc l u → |v k - w k| ≤ δ) (x : Pair) :
    ‖pair A g v x - pair A g w x‖ ≤ 2 * δ * ‖form A g g x.1 x.2‖ := by
  by_cases h₁ : g (x.1-x.2) = 0
  · simp [pair, form, h₁]
  by_cases h₂ : g x.1 = 0
  · simp [pair, form, h₂]
  rw [pair, pair, ← sub_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [he _ (hb _ h₁), he _ (hb _ h₂)])

theorem pair_error (hA : Strain A B) (hg : L2 g) (hb : band l u g)
    (hv : Integrable (pair A g v) μ) (hw : Integrable (pair A g w) μ)
    (he : ∀ k, Plane.sq k ∈ Icc l u → |v k - w k| ≤ δ) :
    ‖(∫ x, pair A g v x ∂μ) - ∫ x, pair A g w x ∂μ‖ ≤
      2 * δ * ∫ x : Pair, ‖form A g g x.1 x.2‖ ∂μ := by
  rw [← integral_sub hv hw, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono (hv.sub hw).norm ((form_integrable hA hg hg hb).norm.const_mul _)
    (pair_error_point hb he)

end LogEuler.Plane.Rough.Weak.ResolventSum
