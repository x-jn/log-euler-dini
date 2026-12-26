/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakProductWeight

/-! Commutator identities on compact frequency bands. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak.Product

variable {A f g : Spec} {B l u t : ℝ} {w : Point → ℝ}

def bracket (A : Spec) (w : Point → ℝ) (f g : Spec) : ℂ :=
  trilinear A (mul w f) g - trilinear A f (mul w g)

private theorem tri (hA : Strain A B) (hf : L2 f) (hg : L2 g) (hg' : band l u g) :
    trilinear A f g = ∫ p : Point × Point, Function.uncurry (form A f g) p ∂volume.prod volume :=
  (integral_prod _ (form_integrable hA hf hg hg')).symm

private theorem bracket_integral (hA : Strain A B) (hf : L2 f) (hg : L2 g) (hg' : band l u g)
    (hwf : L2 (mul w f)) (hwg : L2 (mul w g)) :
    bracket A w f g = ∫ p : Point × Point,
      ((w (p.1-p.2) - w p.1 : ℝ) : ℂ) * form A f g p.1 p.2 ∂volume.prod volume := by
  rw [bracket, tri hA hwf hg hg',tri hA hf hwg (hg'.mul w),
    ← integral_sub (form_integrable hA hwf hg hg') (form_integrable hA hf hwg (hg'.mul w))]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Function.uncurry, form, mul, map_mul, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

theorem atom_bracket (hA : Strain A B) (hf : L2 f) (hg : L2 g)
    (hl : 0 < l) (hf' : band l u f) (hg' : band l u g) (ht : 0 ≤ t) :
    bracket A (atomWeight t) f g = -(t:ℂ) * bracket A (R t) f g := by
  rw [bracket_integral hA hf hg hg' (l2_atom hf hf' hl ht) (l2_atom hg hg' hl ht),
      bracket_integral hA hf hg hg' (l2_R hf hf' hl ht) (l2_R hg hg' hl ht),
      ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hf0 : f (p.1-p.2) = 0
  · simp [form,hf0]
  by_cases hg0 : g p.1 = 0
  · simp [form,hg0]
  have hk := hl.trans_le (hg' _ hg0).1
  have hr := hl.trans_le (hf' _ hf0).1
  simp only [atomWeight, R, atom_id hk ht, atom_id hr ht, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_one]
  ring

theorem product_bracket (A : Spec) (b t : ℝ) (L : List ℝ) (f g : Spec) :
    bracket A (productWeight b (t :: L)) f g =
      bracket A (productWeight b L) f (mul (atomWeight t) g) +
      bracket A (atomWeight t) (mul (productWeight b L) f) g := by
  have hleft : mul (productWeight b (t :: L)) f = mul (atomWeight t) (mul (productWeight b L) f) := by
    funext k
    simp only [mul, productWeight, atomWeight, Pole.factors_cons, Complex.ofReal_mul]
    ring
  have hright : mul (productWeight b (t :: L)) g = mul (productWeight b L) (mul (atomWeight t) g) := by
    funext k
    simp only [mul, productWeight, atomWeight, Pole.factors_cons, Complex.ofReal_mul]
    ring
  rw [bracket, hleft, hright, bracket, bracket]
  ring

end LogEuler.Plane.Rough.Weak.Product
