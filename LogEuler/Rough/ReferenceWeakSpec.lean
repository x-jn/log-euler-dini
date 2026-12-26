/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Weak
public import LogEuler.Rough.GlobalLimit

/-! The real two-component transform as a complex, angular-frequency transform. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Real Weak
open scoped ComplexConjugate
namespace Reference

variable {f g : Field} {a b : ℝ}

def phase (k x : Point) : ℂ := Complex.exp (↑(-dot k x) * Complex.I)

theorem phase_norm (k x : Point) : ‖phase k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_neg (k x : Point) : phase (-k) x = conj (phase k x) := by
  have h : dot (-k) x = -dot k x := by simp [dot, add_comm]
  rw [phase, phase, h, ← Complex.exp_conj]
  simp

theorem phase_sub (k l x : Point) : phase (k-l) x = phase k x * phase (-l) x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem phase_integrable (hf : Integrable f) (k : Point) :
    Integrable (fun x => phase k x * (f x : ℂ)) := by
  refine hf.norm.mono' ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ hf.ofReal.aestronglyMeasurable
    unfold phase dot
    fun_prop
  · filter_upwards with x
    rw [norm_mul, phase_norm, one_mul, Complex.norm_real]

theorem spec_eq (hf : Integrable f) (k : Point) :
    spec f k = ∫ x, phase k x * (f x : ℂ) := by
  have hi := phase_integrable hf k
  apply Complex.ext
  · simp only [spec, transform, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [← RCLike.re_to_complex, ← integral_re hi]
    apply integral_congr_ae
    filter_upwards with x
    rw [RCLike.re_to_complex, Complex.mul_re, phase, Complex.exp_ofReal_mul_I_re]
    simp [mul_comm]
  · simp only [spec, transform, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_im, Complex.ofReal_re, zero_mul, mul_one, add_zero, zero_add]
    rw [← RCLike.im_to_complex, ← integral_im hi]
    apply integral_congr_ae
    filter_upwards with x
    rw [RCLike.im_to_complex, Complex.mul_im, phase, Complex.exp_ofReal_mul_I_im]
    simp [mul_comm]

theorem spec_hermitian (hf : Integrable f) : Hermitian (spec f) := by
  intro k
  rw [spec_eq hf, spec_eq hf, ← integral_conj]
  simp [phase_neg]

theorem spec_continuous (hf : Integrable f) : Continuous (spec f) := by
  rw [show spec f = _ from funext (spec_eq hf)]
  refine continuous_of_dominated
    (F := fun k x => phase k x * (f x : ℂ))
    (fun k => (phase_integrable hf k).aestronglyMeasurable) ?_ hf.norm ?_
  · intro k
    filter_upwards with x
    rw [norm_mul, phase_norm, one_mul, Complex.norm_real]
  · filter_upwards with x
    unfold phase dot
    fun_prop

theorem spec_bound (hf : Integrable f) (k : Point) : ‖spec f k‖ ≤ ∫ x, ‖f x‖ := by
  rw [spec_eq hf, ← show (fun x => ‖phase k x * (f x : ℂ)‖) = (fun x => ‖f x‖)
    from funext fun x => by rw [norm_mul,phase_norm,one_mul,Complex.norm_real]]
  exact norm_integral_le_integral_norm _

theorem spec_diff (hf : Integrable f) (hg : Integrable g) (k : Point) :
    ‖spec f k - spec g k‖ ≤ ∫ x, ‖f x - g x‖ := by
  have he : spec (f - g) k = spec f k - spec g k := by
    rw [spec_eq (hf.sub hg), spec_eq hf, spec_eq hg,
      ← integral_sub (phase_integrable hf k) (phase_integrable hg k)]
    simp only [Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  rw [← he]
  exact spec_bound (hf.sub hg) k

theorem spec_decay (hf : XBound a f b) (k : Point) :
    ‖spec f k‖ * (1 + ‖k‖^2) ≤ 4 * b := by
  have he : ‖spec f k‖ ≤ 2 * ‖transform f k‖ := by
    unfold spec
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, two_mul]
    exact add_le_add (norm_fst_le _) (norm_snd_le _)
  calc
    _ ≤ 2 * ‖transform f k‖ * (1 + ‖k‖^2) := by gcongr
    _ = 2 * (‖transform f k‖ * (1 + ‖k‖^2)) := mul_assoc _ _ _
    _ ≤ 2 * (2 * b) := mul_le_mul_of_nonneg_left (hf.transform_le k) (by norm_num)
    _ = 4 * b := by ring

theorem spec_L2 (hf : XBound a f b) :
    Weak.L2 (spec f) ∧ squareNorm (spec f) ≤ (2 * π)^2 * b^2 := by
  let F : Point → ℂ := fun x => ↑(f x)
  have hi : Integrable F := hf.l1.1.ofReal
  have hb (x : Point) : ‖F x‖^2 ≤ b * ‖f x‖ := by
    rw [show F x = (f x : ℂ) from rfl, Complex.norm_real, pow_two]
    exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact hf.2.1.1 x) (norm_nonneg _)
  have hi' := hf.l1.1.norm.const_mul b
  have h₂ : Integrable (fun x => ‖F x‖^2) := by
    refine hi'.mono' ?_ ?_
    · simp_rw [pow_two]
      exact hi.aestronglyMeasurable.norm.mul hi.aestronglyMeasurable.norm
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb x
  have he : spec f = oscillation F := by
    funext k
    rw [spec_eq hf.l1.1, oscillation]
    apply integral_congr_ae
    filter_upwards with x
    rw [phase, show dot k x = dot x k by unfold dot; ring]
  obtain ⟨hI,hE⟩ := oscillation_norm hi h₂
  refine ⟨⟨(spec_continuous hf.l1.1).measurable, he.symm ▸ hI⟩, ?_⟩
  rw [squareNorm, he, hE]
  refine mul_le_mul_of_nonneg_left ((integral_mono h₂ hi' hb).trans ?_) (sq_nonneg _)
  rw [integral_const_mul, pow_two]
  exact mul_le_mul_of_nonneg_left hf.l1.2 hf.nonneg

end Reference

end LogEuler.Plane.Rough
