/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakWindow
public import LogEuler.Rough.WeakSwap
public import LogEuler.Rough.WeakWeightBasic

/-! The unrestricted strain estimate from spectral windows. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Weak

open scoped ComplexConjugate

variable {A g : Spec} {w : Field} {B C : ℝ}

/-- The test functions are cut, with the advecting field left unchanged.
The skew-adjoint identity accounts for the factor two. -/
theorem diagonal_of_windows (hw : ∀ k, 0 ≤ w k) (hC : 0 ≤ C)
    (hA : Strain A B) (hg : L2 g) (he : finite w g)
    (hi : Integrable (Function.uncurry (form A g (mul w g))) (volume.prod volume))
    (hf : ∀ (f : Spec) (l u : ℝ), L2 f → 0 < l → l ≤ u → band l u f →
      ‖trilinear A (mul w f) f - trilinear A f (mul w f)‖ ≤ C * B * energy w f) :
    2 * |(trilinear A g (mul w g)).re| ≤ C * B * energy w g := by
  have hm := Window.form_limit hi
  apply le_of_tendsto ((tendsto_const_nhds (x := (2:ℝ))).mul
    (Complex.continuous_re.continuousAt.tendsto.comp hm).abs)
  refine Eventually.of_forall fun n => ?_
  let f := Window.part g n
  have hfi : Integrable (Function.uncurry (form A f (mul w f))) (volume.prod volume) := by
    dsimp only [f]
    rw [Window.restrict_form]
    exact hi.indicator (Window.measurable_both n)
  have hs := (trilinear_swap hA.2.2.1 hfi).2
  have hk := hf f _ _ (Window.l2 hg n) (Window.pos n) (Window.ordered n)
    (Window.support g n)
  have hr := congrArg Complex.re hs
  simp only [Complex.neg_re, Complex.conj_re] at hr
  have hreal := Complex.abs_re_le_norm (trilinear A (mul w f) f - trilinear A f (mul w f))
  rw [Complex.sub_re, show (trilinear A (mul w f) f).re = -(trilinear A f (mul w f)).re by linarith] at hreal
  have heq : -(trilinear A f (mul w f)).re - (trilinear A f (mul w f)).re =
      -(2 * (trilinear A f (mul w f)).re) := by ring
  rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hreal
  exact (hreal.trans hk).trans
    (mul_le_mul_of_nonneg_left (Window.energy_le hw he n) (mul_nonneg hC hA.1))

end LogEuler.Plane.Rough.Weak
