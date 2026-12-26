/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ParseMultiplier
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Control of the full Hessian in the maximum norm on the physical plane. -/
@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane.Rough

private theorem op_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Point →L[ℝ] E) :
    ‖A‖^2 ≤ 2 * (‖A (1,0)‖^2 + ‖A (0,1)‖^2) := by
  have hA : ‖A‖ ≤ ‖A (1,0)‖ + ‖A (0,1)‖ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
    intro d hd
    have hd₁ : ‖d.1‖ ≤ 1 := (norm_fst_le d).trans_eq hd
    have hd₂ : ‖d.2‖ ≤ 1 := (norm_snd_le d).trans_eq hd
    have hv : d.1 • ((1,0):Point) + d.2 • ((0,1):Point) = d := by ext <;> simp
    calc
      _ = ‖d.1 • A (1,0) + d.2 • A (0,1)‖ := by rw [← map_smul, ← map_smul, ← map_add, hv]
      _ ≤ ‖d.1 • A (1,0)‖ + ‖d.2 • A (0,1)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hd₁)
          (mul_le_of_le_one_left (norm_nonneg _) hd₂)
  refine (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans ?_
  nlinarith only [sq_nonneg (‖A (1,0)‖ - ‖A (0,1)‖)]

private theorem vector_bound (z : Point) : ‖z‖^2 ≤ z.1^2 + z.2^2 := by
  rw [Prod.norm_def, max_def]
  split
  · rw [Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

private theorem combine {H J Q : Field} {B c : ℝ}
    (hH : Integrable H ∧ (∫ x, H x) ≤ B) (hJ : Integrable J ∧ (∫ x, J x) ≤ B)
    (hc : 0 ≤ c) (hq : Continuous Q) (hn : ∀ x, 0 ≤ Q x)
    (h : ∀ x, Q x ≤ c * (H x + J x)) :
    Integrable Q ∧ (∫ x, Q x) ≤ c * (B+B) := by
  have hi := (hH.1.add hJ.1).const_mul c
  have hI : Integrable Q := by
    refine hi.mono' hq.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hn x)]
    exact h x
  refine ⟨hI,(integral_mono hI hi h).trans ?_⟩
  rw [integral_const_mul]
  simp only [Pi.add_apply, integral_add hH.1 hJ.1]
  exact mul_le_mul_of_nonneg_left (add_le_add hH.2 hJ.2) hc

private theorem cont_sq {E : Type} [NormedAddCommGroup E] {A : Point → E} (hA : Continuous A) :
    Continuous (fun x => ‖A x‖^2) := hA.norm.pow 2

private theorem first_dir (k : Point) : dot k (1,0) ^ 2 ≤ sq k := by
  simpa [dot, sq] using (le_add_of_nonneg_right (sq_nonneg k.2) : k.1^2 ≤ k.1^2+k.2^2)

private theorem second_dir (k : Point) : dot k (0,1) ^ 2 ≤ sq k := by
  simpa [dot, sq] using (le_add_of_nonneg_left (sq_nonneg k.1) : k.2^2 ≤ k.1^2+k.2^2)

/-- A numerical version of Hessian control. Each of the two operator
norm estimates costs at most twice the sum of two squared coordinate norms. -/
theorem hess_energy_explicit {m : ℝ → ℝ} {f : Field} {u : Point → Point}
    (hm : SymbolBound m) (hf : Rapid f) (hu : Velocity m f u) :
    Integrable (fun x => ‖iteratedFDeriv ℝ 2 u x‖^2) ∧
    (∫ x, ‖iteratedFDeriv ℝ 2 u x‖^2) ≤ (32 * ((2*π)^2)⁻¹) * Zoom.gradEnergy m f := by
  let A := fderiv ℝ (fderiv ℝ u)
  have hA : Continuous A := ((hu.smooth_of_bound hm hf.moments).fderiv_right
    (m := 1) (by simp)).continuous_fderiv one_ne_zero
  let B := ((2*π)^2)⁻¹ * Zoom.gradEnergy m f
  have h₁ {a b : Point} (ha : ∀ k, dot k a ^ 2 ≤ sq k) (hb : ∀ k, dot k b ^ 2 ≤ sq k) :
      Integrable (fun x => ‖A x b a‖^2) ∧ (∫ x, ‖A x b a‖^2) ≤ 1 * (B+B) := by
    have hp₁ (z : Point) : (ContinuousLinearMap.fst ℝ ℝ ℝ z)^2 ≤ sq z :=
      le_add_of_nonneg_right (sq_nonneg z.2)
    have hp₂ (z : Point) : (ContinuousLinearMap.snd ℝ ℝ ℝ z)^2 ≤ sq z :=
      le_add_of_nonneg_left (sq_nonneg z.1)
    refine combine (entry_energy hm hf hu ha hb hp₁) (entry_energy hm hf hu ha hb hp₂)
      zero_le_one (((hA.clm_apply continuous_const).clm_apply continuous_const).norm.pow 2)
      (fun _ => sq_nonneg _) ?_
    intro x
    rw [one_mul]
    exact vector_bound _
  let D := 1*(B+B)
  have h₂ {b : Point} (hb : ∀ k, dot k b ^ 2 ≤ sq k) :
      Integrable (fun x => ‖A x b‖^2) ∧ (∫ x, ‖A x b‖^2) ≤ 2 * (D+D) :=
    combine (h₁ first_dir hb) (h₁ second_dir hb) (by norm_num)
      ((hA.clm_apply continuous_const).norm.pow 2) (fun _ => sq_nonneg _)
      (fun x => op_bound (A x b))
  have hs := cont_sq (A := A) (by exact hA)
  have h := combine (Q := fun x => ‖A x‖^2) (h₂ first_dir) (h₂ second_dir)
    (c := 2) (by norm_num) hs (fun _ => sq_nonneg _) (fun x => op_bound (A x))
  have hQ : (fun x => ‖A x‖^2) = (fun x => ‖iteratedFDeriv ℝ 2 u x‖^2) := by
    funext x
    unfold A
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [← hQ]
  exact ⟨h.1, h.2.trans_eq (by unfold D B; ring)⟩

/-- Physical Hessian energy is controlled by the scalar's weighted
gradient energy for every measurable symbol of the specified growth. -/
theorem hess_energy : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ → ℝ} {f : Field} {u : Point → Point},
    SymbolBound m → Rapid f → Velocity m f u →
    Integrable (fun x => ‖iteratedFDeriv ℝ 2 u x‖^2) ∧
    (∫ x, ‖iteratedFDeriv ℝ 2 u x‖^2) ≤ C * Zoom.gradEnergy m f :=
  ⟨32 * ((2*π)^2)⁻¹, by positivity, fun hm hf hu => hess_energy_explicit hm hf hu⟩

end LogEuler.Plane.Rough
