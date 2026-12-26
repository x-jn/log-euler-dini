/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore
import LogEuler.Zoom.DilationFourier

/-! The degree minus two kernel exactly cancels the planar Jacobian. -/
@[expose] public section
noncomputable section
open Real MeasureTheory
namespace LogEuler.Plane.Rough.Insert

theorem moment_dilate {L : ℝ} (hL : 0 < L) (x : Point) :
    L ^ 2 * moment (L • x) = moment x := by
  have hs : Plane.sq (L • x) = L ^ 2 * Plane.sq x := by
    simp only [Plane.sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_add]
  rw [moment, moment, hs]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, div_eq_mul_inv,
    mul_inv_rev]
  field_simp

/-- Dilation changes the integrated moment only by the scalar amplitude. -/
theorem Template.scaled_moment {η : ℝ} {F : Field} (h : Template η F)
    {L c : ℝ} (hL : 0 < L) :
    Integrable (fun x => scaled L c F x * moment x) ∧
      (∫ x, scaled L c F x * moment x) = c := by
  obtain ⟨hi, he⟩ := h.2.2.2.2
  have hd : (fun x => scaled L c F x * moment x) =
      fun x => (c * L ^ 2) * (F (L • x) * moment (L • x)) := by
    funext x
    rw [scaled, ← moment_dilate hL x]
    ring
  rw [hd]
  refine ⟨((Zoom.integrable_scale hL (fun x => F x * moment x)).mpr hi).const_mul _, ?_⟩
  rw [integral_const_mul, Zoom.int_scale hL (fun x => F x * moment x), he, smul_eq_mul]
  field_simp

end LogEuler.Plane.Rough.Insert
