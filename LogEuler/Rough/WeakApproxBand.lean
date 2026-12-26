/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakResolventBasic
import Mathlib.MeasureTheory.Group.Prod

/-!
# Passage to the limit in a band-tested convolution bound

On the overlap of the two test bands, the difference frequency has norm
at most twice the outer radius. This absorbs one power of the difference
frequency in a common integrable majorant on the product plane.
-/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

variable {b : ℕ → Spec} {B : ℝ} {b₀ : Spec} {H : Field} {f g : Spec} {l u : ℝ}

private theorem overlap (hf : band l u f) (hg : band l u g)
    {k r : Point} (hf' : f (k-r) ≠ 0) (hg' : g k ≠ 0) : ‖r‖ ≤ 2 * √u := by
  calc
    ‖r‖ = ‖k - (k-r)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖k‖ + ‖k-r‖ := norm_sub_le _ _
    _ ≤ √u + √u := add_le_add (hg.norm_le_sqrt hg') (hf.norm_le_sqrt hf')
    _ = _ := (two_mul _).symm

private theorem pair_bound (hf : band l u f) (hg : band l u g) (hn : ∀ k, 0 ≤ H k)
    (hb : ∀ k, ‖b₀ k‖ ≤ ‖k‖ * H k) (k r : Point) :
    ‖b₀ r * f (k-r) * conj (g k)‖ ≤
      2 * √u * (‖f (k-r)‖^2 * H r + ‖g k‖^2 * H r) := by
  have hH := hn r
  by_cases h₁ : f (k-r) = 0
  · rw [h₁, mul_zero, zero_mul, norm_zero]
    positivity
  by_cases h₂ : g k = 0
  · rw [h₂, map_zero, mul_zero, norm_zero]
    positivity
  have hh := (hb r).trans (mul_le_mul_of_nonneg_right (overlap hf hg h₁ h₂) hH)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  calc
    _ ≤ 2 * √u * H r * ‖f (k-r)‖ * ‖g k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
        (norm_nonneg _)
    _ ≤ 2 * √u * H r * (‖f (k-r)‖^2 + ‖g k‖^2) := by
      rw [mul_assoc (2 * √u * H r)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [sq_nonneg (‖f (k-r)‖ - ‖g k‖), sq_nonneg ‖f (k-r)‖, sq_nonneg ‖g k‖]
    _ = _ := by ring

/-- A bound tested on every compact annulus passes to a pointwise limit
when a single L¹ function dominates the kernels after one power of frequency
is removed. The estimate retains the exact initial constant. -/
theorem ConvolutionBound.of_tendsto (hc : ∀ n, ConvolutionBound (b n) B)
    (hm : ∀ n, Measurable (b n)) (hm₀ : Measurable b₀)
    (hl : ∀ k, Tendsto (fun n => b n k) atTop (𝓝 (b₀ k)))
    (hi : Integrable H) (hn : ∀ k, 0 ≤ H k)
    (hb : ∀ n k, ‖b n k‖ ≤ ‖k‖ * H k) : ConvolutionBound b₀ B := by
  intro f g hf hg l u hl' hu hf' hg'
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  let μ : Measure (Point × Point) := volume.prod volume
  let D (z : Point × Point) := 2 * √u * (‖f (z.1-z.2)‖^2 * H z.2 + ‖g z.1‖^2 * H z.2)
  have hj : Integrable (fun z : Point × Point => ‖f (z.1-z.2)‖^2 * H z.2) μ :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable (hf.2.mul_prod hi)
  have hD : Integrable D μ := (hj.add (hg.2.mul_prod hi)).const_mul (2 * √u)
  let F (v : Spec) (z : Point × Point) := v z.2 * f (z.1-z.2) * conj (g z.1)
  have hF (v : Spec) (hv : Measurable v) : Measurable (F v) :=
    ((hv.comp measurable_snd).mul (hf.1.comp (measurable_fst.sub measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp (hg.1.comp measurable_fst))
  have hd (n : ℕ) : ∀ᵐ z ∂μ, ‖F (b n) z‖ ≤ D z :=
    ae_of_all _ fun z => pair_bound hf' hg' hn (hb n) z.1 z.2
  have hin (n : ℕ) : Integrable (F (b n)) μ :=
    hD.mono' (hF _ (hm n)).aestronglyMeasurable (hd n)
  have hb₀ (k : Point) : ‖b₀ k‖ ≤ ‖k‖ * H k :=
    le_of_tendsto (hl k).norm (Eventually.of_forall (fun n => hb n k))
  have hi₀ : Integrable (F b₀) μ :=
    hD.mono' (hF _ hm₀).aestronglyMeasurable
      (ae_of_all _ fun z => pair_bound hf' hg' hn hb₀ z.1 z.2)
  have he : Tendsto (fun n => ∫ z, F (b n) z ∂μ) atTop (𝓝 (∫ z, F b₀ z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence D (fun n =>
      (hin n).aestronglyMeasurable) hD hd
    filter_upwards with z
    exact ((hl z.2).mul_const _).mul_const _
  change ‖∫ k, ∫ r, F b₀ (k,r)‖ ≤ _
  rw [← integral_prod (F b₀) hi₀]
  apply le_of_tendsto he.norm
  filter_upwards with n
  rw [integral_prod (F (b n)) (hin n)]
  exact hc n f g hf hg l u hl' hu hf' hg'

end LogEuler.Plane.Rough.Weak
