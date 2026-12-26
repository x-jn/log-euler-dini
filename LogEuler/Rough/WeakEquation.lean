/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakTime
public import LogEuler.Rough.WeakFormBound
public import LogEuler.Rough.WeakSwap

/-! Exact cancellation of the nonlinear term in the Fourier energy. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Weak

open scoped ComplexConjugate

namespace Pairing

variable {m : ℝ → ℝ} {p b : ℝ} {g h d : Spec}

/-- The unmodified advecting velocity corresponds to the uncorrected P. -/
def block (m : ℝ → ℝ) (p : ℝ) (g d : Spec) (k l : Point) : ℂ :=
  form (mul (P m) g) g (mul (Q m p) d) k l

theorem pointwise (m : ℝ → ℝ) (p : ℝ) (g d : Spec) (k : Point) :
    ↑(Q m p k) * rhs m g k * conj (d k) =
      (fac:ℂ) * ∫ l, block m p g d k l := by
  have e : block m p g d k = fun l => ↑(Q m p k) * advect m g g k l * conj (d k) := by
    funext l
    simp only [block, form, mul, advect, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [e,integral_mul_const, integral_const_mul,rhs]
  ring

def work (m : ℝ → ℝ) (p : ℝ) (g h d : Spec) (k : Point) : ℂ :=
  ↑(Q m p k) * (rhs m g k - rhs m h k) * conj (d k)

theorem work_eq (m : ℝ → ℝ) (p : ℝ) (g h d : Spec) (k : Point) :
    work m p g h d k =
      (fac:ℂ) * ((∫ l, block m p g d k l) - ∫ l, block m p h d k l) := by
  rw [work, mul_sub, sub_mul, pointwise, pointwise, mul_sub]

theorem work_norm (hm : good m p) (g h d : Spec) (k : Point) :
    ‖work m p g h d k‖ = Q m p k * ‖rhs m g k - rhs m h k‖ * ‖d k‖ := by
  simp only [work, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Q_nonneg hm k)]

theorem work_integrable
    (hi : Integrable (Function.uncurry (block m p g d)) (volume.prod volume))
    (hj : Integrable (Function.uncurry (block m p h d)) (volume.prod volume)) :
    Integrable (work m p g h d) ∧
      (∫ k, ‖work m p g h d k‖) ≤
        fac * ((∫ k, ‖∫ l, block m p g d k l‖) + ∫ k, ‖∫ l, block m p h d k l‖) := by
  have e := funext (work_eq m p g h d)
  rw [e]
  have ha := hi.integral_prod_left
  have hb := hj.integral_prod_left
  have hu := (ha.sub hb).const_mul (fac:ℂ)
  have hp : 0 ≤ fac := by unfold fac; positivity
  refine ⟨hu, ?_⟩
  have hab := (ha.norm.add hb.norm).const_mul fac
  apply le_trans (integral_mono hu.norm hab ?_)
  · simp only [integral_const_mul, Pi.add_apply]
    rw [integral_add ha.norm hb.norm]
    exact le_rfl
  · intro k
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, Pi.sub_apply,
      Pi.add_apply]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp

theorem work_identity
    (hi : Integrable (Function.uncurry (block m p g d)) (volume.prod volume))
    (hj : Integrable (Function.uncurry (block m p h d)) (volume.prod volume)) :
    (∫ k, work m p g h d k) =
      (fac:ℂ) * (trilinear (mul (P m) g) g (mul (Q m p) d) -
        trilinear (mul (P m) h) h (mul (Q m p) d)) := by
  simp_rw [work_eq]
  rw [integral_const_mul]
  exact congrArg ((fac:ℂ) * ·) (integral_sub hi.integral_prod_left hj.integral_prod_left)

theorem subtract (m : ℝ → ℝ) (p : ℝ) (h d : Spec) (k l : Point) :
    block m p (h+d) d k l - block m p h d k l =
      form (mul (P m) h) d (mul (Q m p) d) k l +
      form (mul (Q m p) d) (h+d) (mul (Q m p) d) k l -
      form (mul (extra p) d) d (mul (Q m p) d) k l -
      form (mul (extra p) d) h (mul (Q m p) d) k l := by
  simp only [block, form, mul, Q, Complex.ofReal_add, Pi.add_apply]
  ring

theorem cancel (hH : Hermitian d)
    (hi : Integrable (Function.uncurry (block m p (h+d) d)) (volume.prod volume))
    (hj : Integrable (Function.uncurry (block m p h d)) (volume.prod volume))
    (ha : Integrable (Function.uncurry (form (mul (P m) h) d (mul (Q m p) d))) (volume.prod volume))
    (hb : Integrable (Function.uncurry (form (mul (Q m p) d) (h+d) (mul (Q m p) d))) (volume.prod volume))
    (hc : Integrable (Function.uncurry (form (mul (extra p) d) d (mul (Q m p) d))) (volume.prod volume))
    (hd : Integrable (Function.uncurry (form (mul (extra p) d) h (mul (Q m p) d))) (volume.prod volume)) :
    (∫ k, work m p (h+d) h d k) = (fac:ℂ) *
      (trilinear (mul (P m) h) d (mul (Q m p) d) -
       trilinear (mul (extra p) d) d (mul (Q m p) d) -
       trilinear (mul (extra p) d) h (mul (Q m p) d)) := by
  have hQ : Hermitian (mul (Q m p) d) := by
    intro k
    simp [mul, Q, extra, P, Plane.sq, hH k]
  have hb0 := trilinear_cancel hQ hb
  rw [work_identity hi hj]
  congr 1
  have he : Function.uncurry (block m p (h+d) d) - Function.uncurry (block m p h d) =
      Function.uncurry (form (mul (P m) h) d (mul (Q m p) d)) +
      Function.uncurry (form (mul (Q m p) d) (h+d) (mul (Q m p) d)) -
      Function.uncurry (form (mul (extra p) d) d (mul (Q m p) d)) -
      Function.uncurry (form (mul (extra p) d) h (mul (Q m p) d)) :=
    funext fun z => subtract _ _ _ _ z.1 z.2
  have H := congrArg (fun F : Point × Point → ℂ => ∫ z, F z ∂volume.prod volume) he
  rw [integral_sub' hi hj, integral_sub' ((ha.add hb).sub hc) hd,
    integral_sub' (ha.add hb) hc, integral_add' ha hb, integral_prod _ hi, integral_prod _ hj,
    integral_prod _ ha, integral_prod _ hb, integral_prod _ hc, integral_prod _ hd] at H
  unfold trilinear at hb0 ⊢
  simp only [Function.uncurry,block] at H
  rwa [hb0,add_zero] at H

end Pairing

end LogEuler.Plane.Rough.Weak
