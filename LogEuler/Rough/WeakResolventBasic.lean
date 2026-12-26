/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
import Mathlib.MeasureTheory.Group.Prod

/-! Multipliers and absolute convergence of transport on a bounded spectral band. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

variable {A f g : Spec} {B C l u b : ℝ} {k : Point} {w : Point → ℝ}

def R (b : ℝ) (k : Point) : ℝ := (Plane.sq k + b)⁻¹

theorem measurable_R (b : ℝ) : Measurable (R b) := by
  unfold R Plane.sq
  fun_prop

theorem R_le (hl : 0 < l) (hb : 0 ≤ b) (hk : Plane.sq k ∈ Icc l u) :
    |R b k| ≤ 1/l := by
  have hp : l ≤ Plane.sq k + b := hk.1.trans (le_add_of_nonneg_right hb)
  rw [R, abs_of_pos (inv_pos.mpr (hl.trans_le hp)), one_div]
  exact inv_anti₀ hl hp

theorem band.mul (hf : band l u f) (w : Point → ℝ) : band l u (mul w f) := by
  intro k hk
  exact hf k fun he => hk (by simp [Weak.mul, he])

theorem L2.mul_band (hf : L2 f) (hf' : band l u f) (hw : Measurable w)
    (hC : ∀ k, Plane.sq k ∈ Icc l u → |w k| ≤ C) : L2 (mul w f) := by
  have hm : Measurable (mul w f) := (Complex.measurable_ofReal.comp hw).mul hf.1
  refine ⟨hm, (hf.2.const_mul (C^2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with k
  rw [Real.norm_of_nonneg (sq_nonneg _), mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow]
  by_cases hz : f k = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hC k (hf' k hz)) 2) (sq_nonneg _)

theorem band.norm_le_sqrt (hf : band l u f) (hk : f k ≠ 0) : ‖k‖ ≤ √u := by
  have hu := (hf k hk).2
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  unfold Plane.sq at hu
  exact max_le (abs_le_sqrt (by linarith only [hu, sq_nonneg k.2]))
    (abs_le_sqrt (by linarith only [hu, sq_nonneg k.1]))

/-- A sheared product of the two squared amplitudes gives an L¹ majorant.
The coefficient need only obey its bound where both inputs are nonzero. -/
theorem kernel_integrable (hA : Strain A B) (hf : L2 f) (hg : L2 g)
    {K : Point → Point → ℂ} (hm : Measurable (Function.uncurry K))
    (hc : 0 ≤ C) (hK : ∀ k r, f (k-r) ≠ 0 → g k ≠ 0 → ‖K k r‖ ≤ C * (‖r‖ * ‖A r‖)) :
    Integrable (fun p : Point × Point =>
      K p.1 p.2 * f (p.1-p.2) * conj (g p.1)) (volume.prod volume) := by
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  let H : Point → ℝ := fun r => ‖r‖ * ‖A r‖
  have hi : Integrable H := hA.2.2.2.1
  have hj : Integrable (fun p : Point × Point => ‖f (p.1-p.2)‖^2 * H p.2)
      (volume.prod volume) :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable (hf.2.mul_prod hi)
  have hk := hg.2.mul_prod hi
  have hm' : Measurable (fun p : Point × Point =>
      K p.1 p.2 * f (p.1-p.2) * conj (g p.1)) :=
    (hm.mul (hf.1.comp (measurable_fst.sub measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp (hg.1.comp measurable_fst))
  refine ((hj.add hk).const_mul C).mono' hm'.aestronglyMeasurable ?_
  filter_upwards with p
  rcases p with ⟨k,r⟩
  change ‖K k r * f (k-r) * conj (g k)‖ ≤ C * (‖f (k-r)‖^2 * H r + ‖g k‖^2 * H r)
  have hH : 0 ≤ H r := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  by_cases h₁ : f (k-r) = 0
  · rw [h₁, mul_zero, zero_mul, norm_zero]
    positivity
  by_cases h₂ : g k = 0
  · rw [h₂, map_zero, mul_zero, norm_zero]
    positivity
  rw [norm_mul, norm_mul, Complex.norm_conj]
  calc
    _ ≤ C * H r * ‖f (k-r)‖ * ‖g k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK k r h₁ h₂) (norm_nonneg _))
        (norm_nonneg _)
    _ ≤ C * H r * (‖f (k-r)‖^2 + ‖g k‖^2) := by
      rw [mul_assoc (C * H r)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hH)
      nlinarith only [sq_nonneg (‖f (k-r)‖ - ‖g k‖), sq_nonneg ‖f (k-r)‖, sq_nonneg ‖g k‖]
    _ = _ := by ring

theorem form_integrable (hA : Strain A B) (hf : L2 f) (hg : L2 g) (hg' : band l u g) :
    Integrable (Function.uncurry (form A f g)) (volume.prod volume) := by
  refine kernel_integrable hA hf hg (K := fun k r => (cross r k : ℂ) * A r)
    ?_ (show 0 ≤ 2 * √u by positivity) ?_
  · have hm : Measurable (fun p : Point × Point => cross p.2 p.1) := by
      unfold cross
      fun_prop
    exact (Complex.measurable_ofReal.comp hm).mul (hA.2.1.comp measurable_snd)
  intro k r _ hk
  have hn := hg'.norm_le_sqrt hk
  have hcross : |cross r k| ≤ 2 * √u * ‖r‖ := by
    unfold cross
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ : |r.1| * |k.2| ≤ ‖r‖ * √u :=
      mul_le_mul (norm_fst_le r) ((norm_snd_le k).trans hn) (abs_nonneg _) (norm_nonneg _)
    have h₂ : |r.2| * |k.1| ≤ ‖r‖ * √u :=
      mul_le_mul (norm_snd_le r) ((norm_fst_le k).trans hn) (abs_nonneg _) (norm_nonneg _)
    linarith only [h₁, h₂]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcross (norm_nonneg _)

end LogEuler.Plane.Rough.Weak
