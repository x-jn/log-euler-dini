/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ReferenceWeakSpec

/-! Hermitian pairing of the two velocity modes. The zero frequency is
included throughout, with the potential prescribed by the model. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Real Weak
open scoped ComplexConjugate
namespace Reference

variable {m : ℝ → ℝ} {a b : ℝ} {f : Field} {v : Point → Point}

def probe (k : Point) : Point →L[ℝ] ℝ :=
  k.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + k.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem probe_apply (k z : Point) : probe k z = dot k z := rfl

theorem probe_drift (m : ℝ → ℝ) (k l : Point) :
    probe k (drift m l) = cross l k * P m l := by
  rw [probe_apply, drift]
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cross, P, Plane.sq]
  ring

def amplitude (m : ℝ → ℝ) (f : Field) (k l : Point) : ℂ :=
  ↑(probe k (drift m l)) * spec f l

theorem amplitude_measurable (hm : SymbolBound m) (hf : Integrable f) (k : Point) :
    Measurable (amplitude m f k) :=
  (Complex.continuous_ofReal.measurable.comp
    ((probe k).continuous.measurable.comp (Fourier.drift_measurable hm))).mul
    (spec_continuous hf).measurable

theorem amplitude_integrable
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hf : XBound a f b) (k : Point) :
    Integrable (amplitude m f k) := by
  refine ((Fourier.weight_integrable hm).const_mul (‖probe k‖ * (4*b))).mono'
    (amplitude_measurable (Fourier.symbol_bound hm) hf.l1.1 k).aestronglyMeasurable ?_
  filter_upwards with l
  rw [amplitude, norm_mul, Complex.norm_real, Fourier.weight, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < 1 + ‖l‖^2)).mpr
  calc
    _ = ‖probe k (drift m l)‖ * (‖spec f l‖ * (1 + ‖l‖^2)) := mul_assoc _ _ _
    _ ≤ (‖probe k‖ * ‖drift m l‖) * (4*b) := by
      exact mul_le_mul ((probe k).le_opNorm _) (spec_decay hf l) (by positivity) (by positivity)
    _ = ‖probe k‖ * (4*b) * ‖drift m l‖ := mul_right_comm _ _ _

def incident (m : ℝ → ℝ) (f : Field) (k x l : Point) : ℂ :=
  Complex.I * phase (-l) x * amplitude m f k l

private theorem incident_integrable (hm : SymbolBound m) (hf : Integrable f) (k x : Point)
    (hi : Integrable (amplitude m f k)) :
    Integrable (incident m f k x) := by
  refine hi.norm.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    refine Measurable.mul ?_ (amplitude_measurable hm hf k)
    unfold phase dot
    fun_prop
  · filter_upwards with l
    rw [incident, norm_mul, norm_mul, Complex.norm_I, phase_norm, one_mul, one_mul]

private theorem incident_neg (hf : Integrable f) (m : ℝ → ℝ) (k x l : Point) :
    incident m f k x (-l) = conj (incident m f k x l) := by
  have hd : drift m (-l) = -drift m l := by simp [drift]
  rw [incident, incident, amplitude, amplitude, hd, map_neg, neg_neg, spec_hermitian hf]
  simp [phase_neg]

private theorem incident_re (m : ℝ → ℝ) (f : Field) (k x l : Point) :
    (incident m f k x l).re = probe k (wave m f x l) := by
  have h : dot (-l) x = -dot l x := by simp [dot, add_comm]
  rw [incident, amplitude, phase, h, neg_neg, wave]
  simp only [spec, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, map_smul, smul_eq_mul]
  ring

/-- The projected velocity uses the complete complex exponential.
The imaginary component of the integral vanishes by reflection. -/
theorem velocity_mode (hv : Velocity m f v) (hm : SymbolBound m) (k x : Point)
    (hi : Integrable (amplitude m f k)) :
    (probe k (v x) : ℂ) = (fac : ℂ) * ∫ l, incident m f k x l := by
  have hj := incident_integrable hm hv.1 k x hi
  have hs : conj (∫ l, incident m f k x l) = ∫ l, incident m f k x l := by
    rw [← integral_conj]
    simp_rw [← incident_neg hv.1]
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact integral_neg_eq_self (incident m f k x) _
  have he : (∫ l, incident m f k x l) = (↑(∫ l, probe k (wave m f x l)) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, ← RCLike.re_to_complex, ← integral_re hj]
      simp only [RCLike.re_to_complex, incident_re]
    · have hh := congrArg Complex.im hs
      rw [Complex.conj_im] at hh
      rw [Complex.ofReal_im]
      linarith
  rw [he, (probe k).integral_comp_comm (hv.2.2 x).1, (hv.2.2 x).2, map_smul, smul_eq_mul,
    Complex.ofReal_mul]
  rfl

end Reference

end LogEuler.Plane.Rough
