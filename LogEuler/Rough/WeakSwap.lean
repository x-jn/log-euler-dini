/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Two measure-preserving changes of the Fourier variables for the trilinear form. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

variable {A f g : Spec}

private theorem neg_preserving :
    MeasurePreserving (fun k : Point => -k) volume volume := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  exact hn.prod hn

private theorem negSwap_preserving :
    MeasurePreserving (fun z : Point × Point => (-z.2, -z.1))
      (volume.prod volume) (volume.prod volume) := by
  exact (neg_preserving.prod neg_preserving).comp Measure.measurePreserving_swap

private theorem shear_preserving :
    MeasurePreserving (fun z : Point × Point => (z.1 - z.2, -z.2))
      (volume.prod volume) (volume.prod volume) := by
  let _ : (volume : Measure Point).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  exact ((MeasurePreserving.id (volume : Measure Point)).prod neg_preserving).comp
    (measurePreserving_sub_prod volume volume)

private theorem trilinear_change
    (hi : Integrable (Function.uncurry (form A f g)) (volume.prod volume))
    {σ : Point × Point → Point × Point}
    (hp : MeasurePreserving σ (volume.prod volume) (volume.prod volume)) :
    trilinear A f g = ∫ z, form A f g (σ z).1 (σ z).2 ∂(volume.prod volume) := by
  let F := Function.uncurry (form A f g)
  calc
    trilinear A f g = ∫ z, F z ∂(volume.prod volume) := (integral_prod F hi).symm
    _ = ∫ z, F z ∂Measure.map σ (volume.prod volume) := by rw [hp.map_eq]
    _ = _ := integral_map hp.measurable.aemeasurable
      (show AEStronglyMeasurable F (Measure.map σ (volume.prod volume)) by
        rw [hp.map_eq]
        exact hi.aestronglyMeasurable)

private theorem form_cancel_change (hA : Hermitian A) (k l : Point) :
    form A f A (-l) (-k) = -form A f A k l := by
  have hx : cross (-k) (-l) = -cross l k := by
    simp only [cross, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [form, hx, neg_sub_neg, hA k, hA l, form]
  simp only [Complex.ofReal_neg, starRingEnd_self_apply]
  ring

private theorem form_swap_change (hA : Hermitian A) (k l : Point) :
    form A f g (k-l) (-l) = -conj (form A g f k l) := by
  have hx : cross (-l) (k-l) = -cross l k := by
    simp only [cross, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [form, hx, sub_neg_eq_add, sub_add_cancel, hA l, form]
  simp only [Complex.ofReal_neg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- Reflection and interchange preserve the middle argument and reverse the cross product. -/
theorem trilinear_cancel (hA : Hermitian A)
    (hi : Integrable (Function.uncurry (form A f A)) (volume.prod volume)) :
    trilinear A f A = 0 := by
  have he : trilinear A f A = -trilinear A f A := by
    calc
      trilinear A f A = ∫ z : Point × Point, form A f A (-z.2) (-z.1) ∂(volume.prod volume) :=
        trilinear_change hi negSwap_preserving
      _ = -∫ z, Function.uncurry (form A f A) z ∂(volume.prod volume) := by
        simp only [form_cancel_change hA, Function.uncurry, integral_neg]
      _ = -trilinear A f A := congrArg Neg.neg (integral_prod _ hi)
  exact CharZero.eq_neg_self_iff.mp he

/-- The measure-preserving shear gives skew-adjointness in the last two slots,
including integrability after the exchange. -/
theorem trilinear_swap (hA : Hermitian A)
    (hi : Integrable (Function.uncurry (form A f g)) (volume.prod volume)) :
    Integrable (Function.uncurry (form A g f)) (volume.prod volume) ∧
      trilinear A f g = -conj (trilinear A g f) := by
  have h₁ : Integrable (fun z : Point × Point => -conj (form A g f z.1 z.2))
      (volume.prod volume) := by
    have h := shear_preserving.integrable_comp_of_integrable hi
    simpa only [Function.comp_def, Function.uncurry, form_swap_change hA] using h
  have h₂ : Integrable (Function.uncurry (form A g f)) (volume.prod volume) := by
    apply Complex.conjCLE.integrable_comp_iff.mp
    apply integrable_neg_iff.mp
    exact h₁
  refine ⟨h₂, ?_⟩
  calc
    trilinear A f g = ∫ z : Point × Point, form A f g (z.1-z.2) (-z.2) ∂(volume.prod volume) :=
      trilinear_change hi shear_preserving
    _ = -conj (∫ z, Function.uncurry (form A g f) z ∂(volume.prod volume)) := by
      simp only [form_swap_change hA, Function.uncurry, integral_neg, integral_conj]
    _ = -conj (trilinear A g f) := congrArg (fun z : ℂ => -conj z) (integral_prod _ h₂)


end LogEuler.Plane.Rough.Weak
