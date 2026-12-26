/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ReferenceWeakMode

/-! Fubini identification of the actual nonlinear convolution. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Real Weak
open scoped ComplexConjugate
namespace Reference

variable {m : ℝ → ℝ} {a b : ℝ} {f : Field} {v : Point → Point}

private def pair (m : ℝ → ℝ) (f : Field) (k l x : Point) : ℂ :=
  amplitude m f k l * (phase (k - l) x * (f x : ℂ))

private theorem pair_integrable (hm : SymbolBound m) (hf : XBound a f b) (k : Point)
    (hi : Integrable (amplitude m f k)) :
    Integrable (Function.uncurry (pair m f k)) (volume.prod volume) := by
  refine (hi.norm.mul_prod hf.l1.1.norm).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    refine ((amplitude_measurable hm hf.l1.1 k).comp measurable_fst).mul ?_
    refine Measurable.mul ?_
      (Complex.continuous_ofReal.measurable.comp (hf.1.measurable.comp measurable_snd))
    unfold phase dot
    fun_prop
  · filter_upwards with z
    simp only [Function.uncurry, pair, norm_mul, phase_norm, one_mul, Complex.norm_real, le_refl]

private theorem pair_space (hf : Integrable f) (m : ℝ → ℝ) (k l : Point) :
    (∫ x, pair m f k l x) = advect m (spec f) (spec f) k l := by
  unfold pair
  rw [integral_const_mul, ← spec_eq hf, amplitude, probe_drift]
  rfl

private theorem pair_freq (m : ℝ → ℝ) (f : Field) (k x : Point) :
    (∫ l, pair m f k l x) =
      -Complex.I * phase k x * (f x : ℂ) * ∫ l, incident m f k x l := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with l
  rw [pair, phase_sub, incident]
  calc
    _ = ((-Complex.I) * Complex.I) *
        (amplitude m f k l * (phase k x * phase (-l) x * (f x : ℂ))) := by
      rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    _ = _ := by ring

/-- Each angular mode has an absolutely integrable nonlinear convolution.
The factor `-i` is the derivative of the forward transform's phase. -/
theorem rhs_flux
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hf : XBound a f b) (hv : Velocity m f v) (k : Point) :
    Integrable (advect m (spec f) (spec f) k) ∧
    rhs m (spec f) k =
      ∫ x, -Complex.I * phase k x * (f x : ℂ) * (probe k (v x) : ℂ) := by
  have ha := amplitude_integrable hm hf k
  have hs := Fourier.symbol_bound hm
  have hi := pair_integrable hs hf k ha
  have he : advect m (spec f) (spec f) k = fun l => ∫ x, pair m f k l x :=
    funext fun l => (pair_space hv.1 m k l).symm
  refine ⟨by rw [he]; exact hi.integral_prod_left, ?_⟩
  rw [rhs, he, integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [pair_freq, velocity_mode hv hs k x ha]
  ring

end Reference

end LogEuler.Plane.Rough
