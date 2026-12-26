/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
public import LogEuler.Rough.PoleExpand
import Mathlib.Tactic.FieldSimp

/-! Dimensionless factors in the product bound. Both inequalities cover a pole at zero. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace LogEuler.Plane.Rough.Weak

def atomWeight (t : ℝ) (k : Point) : ℝ := Pole.sa t (Plane.sq k)

theorem measurable_atomWeight (t : ℝ) : Measurable (atomWeight t) := by
  unfold atomWeight Pole.sa Plane.sq
  fun_prop

theorem measurable_factors_sq (L : List ℝ) :
    Measurable (fun k => Pole.factors L (Plane.sq k)) := by
  induction L with
  | nil => simp only [Pole.factors_nil]; exact measurable_const
  | cons t L ih =>
    simp only [Pole.factors_cons]
    exact (measurable_atomWeight t).mul ih

namespace Product

variable {z t b e x y X Y : ℝ}

theorem atom_id (hz : 0 < z) (ht : 0 ≤ t) :
    Pole.sa t z = 1 - t*(z+t)⁻¹ := by
  unfold Pole.sa
  field_simp
  ring

private theorem fraction_le (hz : 0 < z) (ht : 0 ≤ t) :
    t*(z+t)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

theorem gain_left (hz : 0 < z) (ht : 0 ≤ t) (hb : 0 ≤ b) (he : 0 ≤ e) (he' : e ≤ 1) :
    b*t*(z+t)⁻¹*((z+b)⁻¹*e)^2 ≤ (z+b)⁻¹ := by
  calc
    _ = ((t*(z+t)⁻¹)*(b*(z+b)⁻¹)*e^2)*(z+b)⁻¹ := by ring
    _ ≤ _ := by
      refine mul_le_of_le_one_left (by positivity) ?_
      have hh := (mul_le_of_le_one_left (show 0 ≤ b*(z+b)⁻¹ by positivity)
        (fraction_le hz ht)).trans (fraction_le hz hb)
      exact (mul_le_of_le_one_left (sq_nonneg e) hh).trans (by nlinarith)

theorem gain_right (hz : 0 < z) (ht : 0 ≤ t) (htb : t ≤ b) :
    t*(z+t)⁻¹ ≤ b*(z+b)⁻¹ := by
  have hb := ht.trans htb
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left htb hz.le]

theorem sqrt_gain (ht : 0 ≤ t) (hx : 0 ≤ x) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hl : b*t*x ≤ X) (hr : t*y ≤ b*Y) :
    t*Real.sqrt x*Real.sqrt y ≤ Real.sqrt X*Real.sqrt Y := by
  rw [mul_assoc, ← Real.sqrt_mul hx, ← Real.sqrt_mul hX,
      ← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  apply Real.sqrt_le_sqrt
  calc
    _ = t*x*(t*y) := by ring
    _ ≤ t*x*(b*Y) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = b*t*x*Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl hY

end Product
end LogEuler.Plane.Rough.Weak
