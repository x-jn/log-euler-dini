/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.PlancherelPair
import Mathlib.Analysis.Fourier.LpSpace

/-! Plancherel for integrable, square-integrable frequency amplitudes,
without differentiability of the multiplier. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff
namespace LogEuler.Plane.Rough

section Hilbert

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- On L¹ ∩ L² the classical Fourier integral represents the L² isometry.
Pair both with compactly supported smooth functions to identify them. -/
private theorem fourier_ae {F : V → ℂ} (hi : Integrable F)
    (u : Lp ℂ 2 (volume : Measure V)) (hu : (fun x => u x) =ᵐ[volume] F) :
    𝓕 F =ᵐ[volume] (fun x => 𝓕 u x) := by
  have hc : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ V)
      continuous_fourierChar continuous_inner hi
  have hp (g : 𝓢(V, ℂ)) :
      (∫ x, g x • 𝓕 F x) = ∫ x, g x • 𝓕 u x := by
    have hswap : (∫ x, 𝓕 g x • F x) = ∫ x, g x • 𝓕 F x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
        continuous_fourierChar continuous_inner g.integrable hi
    rw [← hswap, ← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    exact congrArg (fun y => 𝓕 g x • y) hx.symm
  refine ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)) ?_
  intro g hd hk
  have hk' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hk.comp_left rfl
  have hd' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using hp (hk'.toSchwartzMap hd')

private theorem fourier_norm {F : V → ℂ} (hi : Integrable F)
    (hi₂ : Integrable (fun x => ‖F x‖^2)) :
    Integrable (fun x => ‖𝓕 F x‖^2) ∧
    (∫ x, ‖𝓕 F x‖^2) = ∫ x, ‖F x‖^2 := by
  have h₂ := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hi₂
  let u := h₂.toLp F
  have he : (fun x => ‖𝓕 F x‖^2) =ᵐ[volume] (fun x => ‖𝓕 u x‖^2) := by
    filter_upwards [fourier_ae hi u h₂.coeFn_toLp] with x hx using congrArg (fun z => ‖z‖^2) hx
  refine ⟨((Lp.memLp (𝓕 u)).norm.integrable_sq).congr he.symm, ?_⟩
  calc
    _ = ∫ x, ‖𝓕 u x‖^2 := integral_congr_ae he
    _ = ∫ x, ‖u x‖^2 := by
      apply Complex.ofRealLI.injective
      have hj := Lp.inner_fourier_eq u u
      rw [L2.inner_def, L2.inner_def] at hj
      simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using hj
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx using congrArg (fun z => ‖z‖^2) hx

end Hilbert

/-- Complex angular-frequency integral, with no factor in front. -/
def oscillation (F : Point → ℂ) (x : Point) : ℂ :=
  ∫ k, Complex.exp (↑(-dot k x) * Complex.I) * F k

private theorem phase (k x : Point) :
    -2 * π * ⟪WithLp.toLp 2 k, frequencyScale x⟫ = -dot k x := by
  change -2 * π * ⟪WithLp.toLp 2 k, WithLp.toLp 2 (((2 * π)⁻¹ : ℝ) • x)⟫ = -dot k x
  simp only [WithLp.prod_inner_apply, Prod.smul_fst, Prod.smul_snd,
    Real.inner_apply, smul_eq_mul, dot]
  field_simp

/-- The angular-frequency normalization contributes the two-dimensional
Jacobian. The identity concerns the actual pointwise transform. -/
theorem oscillation_norm {F : Point → ℂ} (hi : Integrable F)
    (hi₂ : Integrable (fun k => ‖F k‖^2)) :
    Integrable (fun x => ‖oscillation F x‖^2) ∧
    (∫ x, ‖oscillation F x‖^2) = (2 * π)^2 * ∫ k, ‖F k‖^2 := by
  let G : WithLp 2 Point → ℂ := fun y => F (WithLp.ofLp y)
  let H := fun y : WithLp 2 Point => ‖𝓕 G y‖^2
  let J := fun k : Point => H (WithLp.toLp 2 k)
  have hvol := WithLp.volume_preserving_toLp ℝ ℝ
  have hemb := (MeasurableEquiv.toLp 2 Point).measurableEmbedding
  have h₁ : Integrable G := (hvol.integrable_comp_emb hemb).mp hi
  have h₂ : Integrable (fun k => ‖G k‖^2) := (hvol.integrable_comp_emb hemb).mp hi₂
  obtain ⟨hH,hI⟩ := fourier_norm h₁ h₂
  have hJ : Integrable J := (hvol.integrable_comp_emb hemb).mpr hH
  have hv (x : Point) : 𝓕 G (frequencyScale x) = oscillation F x := by
    rw [Real.fourier_eq', ← hvol.integral_comp hemb, oscillation]
    apply integral_congr_ae
    filter_upwards with k
    rw [phase]
    rfl
  have he : (fun x => ‖oscillation F x‖^2) =
      (fun x : Point => J (((2 * π)⁻¹ : ℝ) • x)) := by
    funext x
    rw [← hv]
    rfl
  have hpos : 0 < (2 * π)⁻¹ := by positivity
  rw [he]
  refine ⟨(Zoom.integrable_scale hpos J).mpr hJ, ?_⟩
  rw [Zoom.int_scale hpos J, smul_eq_mul, inv_pow, inv_inv]
  congr 1
  change (∫ k : Point, H (WithLp.toLp 2 k)) = _
  rw [hvol.integral_comp hemb H]
  unfold H
  rw [hI, ← hvol.integral_comp hemb]

end LogEuler.Plane.Rough
