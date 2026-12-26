/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
import LogEuler.Rough.CostBasic
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod

/-!
# Fourier convolution and the uniform bound on the physical multiplier

A band-limited L² input is in L¹. Cauchy–Schwarz with respect to the
absolute kernel then gives an L² convolution. Its ordinary Fourier
integral is the product of the two oscillations, so Plancherel gives
the estimate with no loss of angular normalization.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

variable {b f g : Spec} {B l u : ℝ}

local instance : (volume : Measure Point).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

private theorem compact_band (hf : L2 f) (ha : band l u f) : Integrable f := by
  have h₂ := (memLp_two_iff_integrable_sq_norm hf.1.aestronglyMeasurable).mpr hf.2
  have hi := (h₂.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0 : Point) (√u))
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro k hk
  have hu := (ha k hk).2
  rw [mem_closedBall_zero_iff, Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold Plane.sq at hu
  exact max_le (abs_le_sqrt (by linarith only [hu,sq_nonneg k.2]))
    (abs_le_sqrt (by linarith only [hu,sq_nonneg k.1]))

private def conv (b f : Spec) (k : Point) : ℂ := ∫ r, b r * f (k-r)

private theorem conv_integrable (hi : Integrable b) (hj : Integrable f) :
    Integrable (conv b f) :=
  hi.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hj

private theorem conv_point (hi : Integrable b) {k : Point}
    (hj : Integrable (fun r => ‖b r‖ * ‖f (k-r)‖^2)) :
    ‖conv b f k‖^2 ≤ (∫ r, ‖b r‖) * ∫ r, ‖b r‖ * ‖f (k-r)‖^2 := by
  let X := fun r => √‖b r‖
  let Y := fun r => √‖b r‖ * ‖f (k-r)‖
  have hx : Integrable (fun r => X r ^ 2) := by
    simpa only [X,sq_sqrt,norm_nonneg] using hi.norm
  have hy : Integrable (fun r => Y r ^ 2) := by
    simpa only [Y,mul_pow,sq_sqrt,norm_nonneg] using hj
  obtain ⟨hxy,hcs⟩ := mixed_cost (F := X) (G := Y) (fun _ => sqrt_nonneg _)
    (fun _ => by unfold Y; positivity) ⟨hx,le_rfl⟩ ⟨hy,le_rfl⟩
  have he : ‖conv b f k‖ ≤ ∫ r, X r * Y r := by
    apply norm_integral_le_of_norm_le hxy
    filter_upwards with r
    unfold X Y
    rw [norm_mul,← mul_assoc,Real.mul_self_sqrt (norm_nonneg _)]
  have hnn : 0 ≤ ∫ r, X r ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn' : 0 ≤ ∫ r, Y r ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine (pow_le_pow_left₀ (norm_nonneg _) (he.trans hcs) 2).trans_eq ?_
  rw [mul_pow,sq_sqrt hnn,sq_sqrt hnn']
  simp only [X,Y,mul_pow,sq_sqrt,norm_nonneg]

private theorem conv_square (hi : Integrable b) (hj : Integrable f) (hf : L2 f) :
    Integrable (fun k => ‖conv b f k‖^2) := by
  have hH : Integrable (fun p : Point × Point => ‖b p.2‖ * ‖f (p.1-p.2)‖^2)
      (volume.prod volume) :=
    hi.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.2
  have hc := (conv_integrable hi hj).aestronglyMeasurable.norm
  have hm := (show Continuous (fun t : ℝ => t^2) by fun_prop).comp_aestronglyMeasurable hc
  refine (hH.integral_prod_left.const_mul (∫ r, ‖b r‖)).mono' hm ?_
  filter_upwards [hH.prod_right_ae] with k hk
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact conv_point hi hk

private def phase (x k : Point) : ℂ :=
  Complex.exp (↑(-dot k x) * Complex.I)

private theorem phase_norm (x k : Point) : ‖phase x k‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem split_phase (x k r : Point) :
    phase x k = phase x r * phase x (k-r) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  simp [dot]
  ring

private theorem phase_integrable (hb : Measurable b) (hi : Integrable b) (x : Point) :
    Integrable (fun k => phase x k * b k) := by
  refine hi.norm.mono' ?_ ?_
  · have hp : Continuous (phase x) := by unfold phase dot; fun_prop
    exact (hp.measurable.mul hb).aestronglyMeasurable
  · filter_upwards with k
    rw [norm_mul, phase_norm, one_mul]

private theorem oscillation_conv (hb : Measurable b) (hi : Integrable b)
    (hf : Measurable f) (hj : Integrable f) (x : Point) :
    oscillation (conv b f) x = oscillation b x * oscillation f x := by
  change (∫ k, phase x k * conv b f k) = (∫ r, phase x r * b r) * (∫ k, phase x k * f k)
  have he := integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
    (phase_integrable hb hi x) (phase_integrable hf hj x)
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with k
  change phase x k * (∫ r, b r * f (k-r)) =
    ∫ r, (phase x r * b r) * (phase x (k-r) * f (k-r))
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [split_phase x k r]
  ring

/-- Absolute integrability of the original double integral holds before
any frequency restriction. This also gives genuine inner integrals for
almost every outer frequency. -/
theorem convolution_pair_integrable (hb : Measurable b) (hi : Integrable b)
    (hf : L2 f) (hg : L2 g) :
    Integrable (fun p : Point × Point =>
      b p.2 * f (p.1-p.2) * conj (g p.1)) (volume.prod volume) := by
  have h₁ : Integrable (fun p : Point × Point => ‖b p.2‖ * ‖f (p.1-p.2)‖^2)
      (volume.prod volume) :=
    hi.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.2
  have h₂ := hg.2.mul_prod hi.norm
  have hm : Measurable (fun p : Point × Point =>
      b p.2 * f (p.1-p.2) * conj (g p.1)) :=
    ((hb.comp measurable_snd).mul (hf.1.comp (measurable_fst.sub measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp (hg.1.comp measurable_fst))
  refine (h₁.add h₂).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul,norm_mul,Complex.norm_conj]
  change ‖b p.2‖ * ‖f (p.1-p.2)‖ * ‖g p.1‖ ≤
    ‖b p.2‖ * ‖f (p.1-p.2)‖^2 + ‖g p.1‖^2 * ‖b p.2‖
  rw [mul_assoc,mul_comm (‖g p.1‖^2),← mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖f (p.1-p.2)‖ - ‖g p.1‖)])
    (norm_nonneg _)

private theorem conv_norm (hb : Measurable b) (hi : Integrable b)
    (hB : ∀ x, ‖oscillation b x‖ ≤ B) (hf : L2 f) (hj : Integrable f) :
    Integrable (fun k => ‖conv b f k‖^2) ∧
      (∫ k, ‖conv b f k‖^2) ≤ B^2 * squareNorm f := by
  have hc := conv_square hi hj hf
  obtain ⟨hU,heU⟩ := oscillation_norm (conv_integrable hi hj) hc
  obtain ⟨hV,heV⟩ := oscillation_norm hj hf.2
  refine ⟨hc, ?_⟩
  apply (mul_le_mul_iff_right₀ (show 0 < (2*π)^2 by positivity)).mp
  unfold squareNorm
  rw [← heU, mul_left_comm _ (B^2), ← heV, ← integral_const_mul]
  refine integral_mono hU (hV.const_mul _) ?_
  intro x
  change ‖oscillation (conv b f) x‖ ^ 2 ≤ B ^ 2 * ‖oscillation f x‖ ^ 2
  rw [oscillation_conv hb hi hf.1 hj, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)
    (sq_nonneg _)

/-- The physical multiplier estimate for a single integrable L² input.
The test factor requires only L² membership. -/
theorem convolution_pair (hb : Measurable b) (hi : Integrable b)
    (hB : ∀ x, ‖oscillation b x‖ ≤ B) (hf : L2 f) (hj : Integrable f) (hg : L2 g) :
    ‖∫ k, ∫ r, b r * f (k-r) * conj (g k)‖ ≤ B * size f * size g := by
  have hn := (norm_nonneg _).trans (hB 0)
  obtain ⟨hi',he⟩ := mixed_cost (F := fun k => ‖conv b f k‖) (G := fun k => ‖g k‖)
    (fun k => norm_nonneg _) (fun k => norm_nonneg _) (conv_norm hb hi hB hf hj) ⟨hg.2, le_rfl⟩
  rw [sqrt_mul (sq_nonneg B),sqrt_sq hn] at he
  refine (norm_integral_le_of_norm_le hi' ?_).trans he
  filter_upwards with k
  simp only [integral_mul_const,norm_mul,Complex.norm_conj,conv,le_refl]

/-- No smoothness of the multiplier is required. -/
theorem convolution_bound {b : Spec} {B : ℝ} (hb : Measurable b) (hi : Integrable b)
    (hB : ∀ x, ‖oscillation b x‖ ≤ B) : ConvolutionBound b B := by
  intro f g hf hg l u _ _ ha _
  exact convolution_pair hb hi hB hf (compact_band hf ha) hg

theorem convolution_bound_l1 {b : Spec} (hb : Measurable b) (hi : Integrable b) :
    ConvolutionBound b (∫ k, ‖b k‖) := by
  apply convolution_bound hb hi
  intro x
  refine norm_integral_le_of_norm_le hi.norm ?_
  filter_upwards with k
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

end LogEuler.Plane.Rough.Weak
