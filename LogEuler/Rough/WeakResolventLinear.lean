/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakResolventBasic

/-! Additivity of transport and of the real multiplier slots on a bounded spectral band. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

variable {A f g : Spec} {B C l u b : ℝ} {k : Point} {w : Point → ℝ}

theorem trilinear_eq_prod (hA : Strain A B) (hf : L2 f) (hg : L2 g) (hg' : band l u g) :
    trilinear A f g = ∫ p : Point × Point, form A f g p.1 p.2 ∂volume.prod volume :=
  (integral_prod _ (form_integrable hA hf hg hg')).symm

private theorem add_of_eq {f₁ g₁ f₂ g₂ : Spec}
    (h₁ : Integrable (Function.uncurry (form A f₁ g₁)) (volume.prod volume))
    (h₂ : Integrable (Function.uncurry (form A f₂ g₂)) (volume.prod volume))
    (he : ∀ k r, form A f g k r = form A f₁ g₁ k r + form A f₂ g₂ k r) :
    trilinear A f g = trilinear A f₁ g₁ + trilinear A f₂ g₂ := by
  have h : Function.uncurry (form A f g) =
      (fun p => Function.uncurry (form A f₁ g₁) p + Function.uncurry (form A f₂ g₂) p) :=
    funext fun p => he p.1 p.2
  have hi : Integrable (Function.uncurry (form A f g)) (volume.prod volume) := by
    rw [h]
    exact h₁.add h₂
  calc
    _ = ∫ p, Function.uncurry (form A f g) p ∂volume.prod volume :=
      (integral_prod _ hi).symm
    _ = _ := by
      rw [h, integral_add h₁ h₂, integral_prod _ h₁, integral_prod _ h₂]
      rfl

theorem trilinear_add_left {f' : Spec} (hA : Strain A B) (hf : L2 f) (hf' : L2 f')
    (hg : L2 g) (hg' : band l u g) :
    trilinear A (f+f') g = trilinear A f g + trilinear A f' g := by
  refine add_of_eq (form_integrable hA hf hg hg') (form_integrable hA hf' hg hg') ?_
  intro k r
  simp only [form, Pi.add_apply, mul_add, add_mul]

theorem trilinear_add_right {g' : Spec} (hA : Strain A B) (hf : L2 f)
    (hg : L2 g) (hg' : L2 g') (h₁ : band l u g) (h₂ : band l u g') :
    trilinear A f (g+g') = trilinear A f g + trilinear A f g' := by
  refine add_of_eq (form_integrable hA hf hg h₁) (form_integrable hA hf hg' h₂) ?_
  intro k r
  simp only [form, Pi.add_apply, map_add, mul_add]

theorem mul_weight_add (w v : Point → ℝ) (f : Spec) :
    mul (w+v) f = mul w f + mul v f := by
  funext k
  simp only [mul, Pi.add_apply, Complex.ofReal_add, add_mul]

theorem trilinear_mul_add_left {v : Point → ℝ}
    (hA : Strain A B) (hw : L2 (mul w f)) (hv : L2 (mul v f))
    (hg : L2 g) (hg' : band l u g) :
    trilinear A (mul (w+v) f) g = trilinear A (mul w f) g + trilinear A (mul v f) g := by
  rw [mul_weight_add, trilinear_add_left hA hw hv hg hg']

theorem trilinear_mul_add_right {v : Point → ℝ}
    (hA : Strain A B) (hf : L2 f) (hw : L2 (mul w g)) (hv : L2 (mul v g))
    (hg' : band l u g) :
    trilinear A f (mul (w+v) g) = trilinear A f (mul w g) + trilinear A f (mul v g) := by
  rw [mul_weight_add, trilinear_add_right hA hf hw hv (hg'.mul w) (hg'.mul v)]

end LogEuler.Plane.Rough.Weak
