/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakPhysicalEntry
import all LogEuler.Rough.WeakPhysicalEntry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The centered difference of a physical velocity component

The symbol contains a sine quotient instead of its unbounded limiting
coordinate. For any positive step the only moment needed is the integrable
first-order spectral weight. Hermitian symmetry keeps the complete complex
oscillation real before taking the limit.
-/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace LogEuler.Plane.Rough.Weak.Physical

variable {i j : Point → ℝ} {A : Spec} {m : ℝ → ℝ} {f : Field} {u : VectorField}
  {t B : ℝ}

def centered (i j : Point → ℝ) (A : Spec) (t : ℝ) : Spec :=
  mul (fun k => i k * (sin (t * j k) / t)) A

theorem centered_measurable (h : Measurable A) (hi : i = Prod.fst ∨ i = Prod.snd)
    (hj : j = Prod.fst ∨ j = Prod.snd) (t : ℝ) : Measurable (centered i j A t) := by
  have h₁ := (coordinate hi).1
  have h₂ := (coordinate hj).1
  have hs : Measurable (fun k => i k * (sin (t * j k) / t)) :=
    h₁.mul ((Real.continuous_sin.measurable.comp (measurable_const.mul h₂)).div measurable_const)
  exact (Complex.continuous_ofReal.measurable.comp hs).mul h

private theorem centered_hermitian (h : Hermitian A) (hi : i = Prod.fst ∨ i = Prod.snd)
    (hj : j = Prod.fst ∨ j = Prod.snd) (t : ℝ) : Hermitian (centered i j A t) := by
  intro k
  simp only [centered,mul,(coordinate hi).2.2 k,(coordinate hj).2.2 k,mul_neg,sin_neg,
    neg_div,neg_mul,neg_neg,h k,map_mul,Complex.conj_ofReal]

theorem centered_bound (hi : i = Prod.fst ∨ i = Prod.snd)
    (hj : j = Prod.fst ∨ j = Prod.snd) (ht : 0 < t) (A : Spec) (k : Point) :
    ‖centered i j A t k‖ ≤ ‖k‖ * (‖k‖ * ‖A k‖) ∧
    ‖centered i j A t k‖ ≤ t⁻¹ * (‖k‖ * ‖A k‖) := by
  have h₁ : ‖sin (t * j k) / t‖ ≤ ‖k‖ := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos ht, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans
      ((coordinate hj).2.1 k)) ht.le
  have h₂ : ‖sin (t * j k) / t‖ ≤ t⁻¹ := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,← one_div]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) ht.le
  change ‖(↑(i k * (sin (t * j k) / t)) : ℂ) * A k‖ ≤ _ ∧ _
  simp only [centered,mul,norm_mul,Complex.norm_real]
  have bound {C : ℝ} (hc : ‖sin (t * j k) / t‖ ≤ C) :
      ‖i k‖ * ‖sin (t * j k) / t‖ * ‖A k‖ ≤ C * (‖k‖ * ‖A k‖) := by
    rw [← mul_assoc C, mul_comm C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((coordinate hi).2.1 k) hc (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  exact ⟨bound h₁,bound h₂⟩

theorem centered_integrable (h : Measurable A) (hw : Integrable (fun k => ‖k‖ * ‖A k‖))
    (hi : i = Prod.fst ∨ i = Prod.snd) (hj : j = Prod.fst ∨ j = Prod.snd) (ht : 0 < t) :
    Integrable (centered i j A t) :=
  (hw.const_mul t⁻¹).mono' (centered_measurable h hi hj t).aestronglyMeasurable
    (ae_of_all _ fun k => (centered_bound hi hj ht A k).2)

theorem centered_limit {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hl : Tendsto s atTop (𝓝 0))
    (i j : Point → ℝ) (A : Spec) (k : Point) :
    Tendsto (fun n => centered i j A (s n) k) atTop
      (𝓝 (mul (fun k => i k * j k) A k)) := by
  have he : Tendsto (fun n => sin (s n * j k) / s n) atTop (𝓝 (j k)) := by
    have hx := (continuous_sinc.tendsto _).comp (hl.mul_const (j k))
    rw [zero_mul,sinc_zero] at hx
    have hy := hx.mul_const (j k)
    rw [one_mul] at hy
    refine hy.congr' (Eventually.of_forall fun n => ?_)
    change sinc (s n * j k) * j k = _
    by_cases hz : j k = 0
    · simp [hz]
    rw [sinc_of_ne_zero (mul_ne_zero (hs n).ne' hz)]
    field_simp
  exact ((Complex.continuous_ofReal.tendsto _).comp (he.const_mul (i k))).mul_const (A k)

private theorem centered_wave {q : Point →L[ℝ] ℝ}
    (hq : ∀ k, q (drift m k) = -(P m k * i k)) {d : Point} (hd : ∀ k, dot k d = j k)
    (ht : 0 < t) (f : Field) (x k : Point) :
    (2*t) * (Complex.exp (↑(-dot k x) * Complex.I) *
      centered i j (mul (P m) (spec f)) t k).re =
        q (wave m f (-x + t • d) k - wave m f (-x - t • d) k) := by
  have h₁ : dot k (-x + t • d) = -dot k x + t * j k := by
    rw [← hd]
    simp [dot]
    ring
  have h₂ : dot k (-x - t • d) = -dot k x - t * j k := by
    rw [← hd]
    simp [dot]
    ring
  rw [map_sub]
  simp only [wave,map_smul,smul_eq_mul,hq,h₁,h₂,sin_add,sin_sub,cos_add,cos_sub,
    centered,mul,spec,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  field_simp
  ring

theorem centered_identity (h : Velocity m f u)
    (hA : Measurable (mul (P m) (spec f)))
    (hw : Integrable (fun k => ‖k‖ * ‖mul (P m) (spec f) k‖))
    (hi : i = Prod.fst ∨ i = Prod.snd) (hj : j = Prod.fst ∨ j = Prod.snd)
    {q : Point →L[ℝ] ℝ} (hq : ∀ k, q (drift m k) = -(P m k * i k))
    {d : Point} (hd : ∀ k, dot k d = j k) (ht : 0 < t) (x : Point) :
    (2*t) * (oscillation (centered i j (mul (P m) (spec f)) t) x).re =
      (2*π)^2 * q (u (-x + t • d) - u (-x - t • d)) := by
  have hO := oscillation_integrable (centered_measurable hA hi hj t)
    (centered_integrable hA hw hi hj ht) x
  have h₁ := h.2.2 (-x + t • d)
  have h₂ := h.2.2 (-x - t • d)
  rw [h₁.2,h₂.2,← smul_sub,← integral_sub h₁.1 h₂.1,map_smul,smul_eq_mul,
    ← mul_assoc,mul_inv_cancel₀ (by positivity : (2*π)^2 ≠ 0),one_mul,
    ← q.integral_comp_comm (h₁.1.sub' h₂.1),oscillation,← RCLike.re_to_complex,
    ← integral_re hO,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  rw [RCLike.re_to_complex]
  exact centered_wave hq hd ht f x k

theorem centered_oscillation (h : Velocity m f u)
    (hA : Measurable (mul (P m) (spec f)))
    (hw : Integrable (fun k => ‖k‖ * ‖mul (P m) (spec f) k‖))
    (hb : ∀ x y : Point, ‖u x-u y‖ ≤ B * ‖x-y‖)
    (hi : i = Prod.fst ∨ i = Prod.snd) (hj : j = Prod.fst ∨ j = Prod.snd)
    (ht : 0 < t) (x : Point) :
    ‖oscillation (centered i j (mul (P m) (spec f)) t) x‖ ≤ (2*π)^2 * B := by
  obtain ⟨q,hq,hq'⟩ := projected m hi
  obtain ⟨d,hd,hd'⟩ := direction hj
  have hh := centered_hermitian (stream_hermitian m f) hi hj t
  have hy : ‖(-x + t • d) - (-x - t • d)‖ = 2*t := by
    rw [show (-x + t • d) - (-x - t • d) = (2*t) • d by
      rw [mul_smul,two_smul]; abel]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),hd,mul_one]
  have hl := (hq (u (-x + t • d) - u (-x - t • d))).trans (hb _ _)
  rw [hy] at hl
  rw [← oscillation_real hh x, Complex.norm_real]
  apply (mul_le_mul_iff_right₀ (show 0 < 2*t by positivity)).mp
  rw [← Real.norm_of_nonneg (show 0 ≤ 2*t by positivity), ← norm_mul,
    centered_identity h hA hw hi hj hq' hd' ht x, norm_mul,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (show 0 ≤ 2*t by positivity)]
  exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans_eq (by ring)

end LogEuler.Plane.Rough.Weak.Physical
