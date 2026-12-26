/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakPhysicalBasic
import Mathlib.MeasureTheory.Group.Integral

/-!
# The four entries of the velocity derivative in angular frequencies

The oscillation uses the negative phase, hence the velocity derivative
is evaluated at the reflected point. For the first frequency coordinate
the output covector is minus the second coordinate projection. For the
second it is the first coordinate projection.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak.Physical

variable {m : ℝ → ℝ} {p B : ℝ} {f : Field} {u : VectorField} {A : Spec}
  {i j : Point → ℝ}

private theorem coordinate (hi : i = Prod.fst ∨ i = Prod.snd) :
    Measurable i ∧ (∀ k, ‖i k‖ ≤ ‖k‖) ∧ ∀ k, i (-k) = -i k := by
  rcases hi with rfl|rfl
  · exact ⟨measurable_fst,norm_fst_le,fun _ => rfl⟩
  · exact ⟨measurable_snd,norm_snd_le,fun _ => rfl⟩

theorem entry_measurable (hA : Measurable A) (hi : i = Prod.fst ∨ i = Prod.snd)
    (hj : j = Prod.fst ∨ j = Prod.snd) :
    Measurable (mul (fun k => i k * j k) A) :=
  (Complex.continuous_ofReal.measurable.comp
    ((coordinate hi).1.mul (coordinate hj).1)).mul hA

theorem entry_hermitian (hA : Hermitian A) (hi : i = Prod.fst ∨ i = Prod.snd)
    (hj : j = Prod.fst ∨ j = Prod.snd) :
    Hermitian (mul (fun k => i k * j k) A) := by
  intro k
  simp only [mul,(coordinate hi).2.2 k,(coordinate hj).2.2 k,neg_mul_neg,hA k,
    map_mul,Complex.conj_ofReal]

/-- The extra derivative removes the Euler singularity at frequency zero.
All growth at infinity is absorbed by the Schwartz moments. -/
theorem entry_integrable (hm : good m p) (hf : Rapid f)
    (hi : i = Prod.fst ∨ i = Prod.snd) (hj : j = Prod.fst ∨ j = Prod.snd) :
    Integrable (mul (fun k => i k * j k) (mul (P m) (spec f))) := by
  obtain ⟨d,hd⟩ := (Fourier.symbol_bound (m := m) ⟨p,hm⟩).drift_growth
  have hmeas := entry_measurable (stream_measurable hm hf.integrable) hi hj
  refine ((hf.moments d).const_mul 2).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with k
  have hw : ‖k‖ * ‖drift m k‖ ≤ (1+‖k‖)^d := by
    by_cases hk : k = 0
    · simp [hk]
    refine (mul_le_mul_of_nonneg_left (hd k) (norm_nonneg _)).trans_eq ?_
    rw [mul_left_comm,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk),mul_one]
  change ‖(↑(i k * j k) : ℂ) * mul (P m) (spec f) k‖ ≤ _
  rw [norm_mul,Complex.norm_real,norm_mul]
  calc
    _ ≤ ‖k‖ * ‖k‖ * ‖mul (P m) (spec f) k‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul ((coordinate hi).2.1 k) ((coordinate hj).2.1 k)
        (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    _ = (‖k‖ * ‖drift m k‖) * ‖spec f k‖ := by rw [mul_assoc,weighted_eq,← mul_assoc]
    _ ≤ (1+‖k‖)^d * (2*‖transform f k‖) :=
      mul_le_mul hw (spec_norm_le f k) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem oscillation_real (hh : Hermitian A) (x : Point) :
    ((oscillation A x).re : ℂ) = oscillation A x := by
  apply Complex.conj_eq_iff_re.mp
  let G (k : Point) := Complex.exp (↑(-dot k x) * Complex.I) * A k
  have he (k : Point) : conj (G k) = G (-k) := by
    have hd : dot (-k) x = -dot k x := by simp [dot]; ring
    simp only [G,hd,neg_neg,hh k,map_mul,map_neg,← Complex.exp_conj,Complex.conj_ofReal,
      Complex.conj_I,Complex.ofReal_neg,neg_mul_neg]
  change conj (∫ k, G k) = ∫ k, G k
  rw [← integral_conj,Measure.volume_eq_prod ℝ ℝ]
  simp_rw [he]
  exact integral_neg_eq_self G _

private theorem projected (m : ℝ → ℝ) (hi : i = Prod.fst ∨ i = Prod.snd) :
    ∃ q : Point →L[ℝ] ℝ, (∀ x, ‖q x‖ ≤ ‖x‖) ∧
      ∀ k, q (drift m k) = -(P m k * i k) := by
  rcases hi with rfl|rfl
  · refine ⟨-ContinuousLinearMap.snd ℝ ℝ ℝ,fun x => ?_,fun k => ?_⟩
    · change ‖-x.2‖ ≤ ‖x‖
      rw [norm_neg]
      exact norm_snd_le _
    · rfl
  · refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,norm_fst_le,fun k => ?_⟩
    change P m k * -k.2 = -(P m k * k.2)
    exact mul_neg _ _

private theorem direction (hj : j = Prod.fst ∨ j = Prod.snd) :
    ∃ d : Point, ‖d‖ = 1 ∧ ∀ k, dot k d = j k := by
  rcases hj with rfl|rfl
  · exact ⟨(1,0),by simp [Prod.norm_def],fun k => by simp [dot]⟩
  · exact ⟨(0,1),by simp [Prod.norm_def],fun k => by simp [dot]⟩

private theorem oscillation_integrable (ha : Measurable A) (hi : Integrable A) (x : Point) :
    Integrable (fun k => Complex.exp (↑(-dot k x) * Complex.I) * A k) := by
  refine hi.norm.mono' ?_ ?_
  · have hc : Continuous (fun k => Complex.exp (↑(-dot k x) * Complex.I)) := by
      unfold dot
      fun_prop
    exact (hc.measurable.mul ha).aestronglyMeasurable
  · filter_upwards with k
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

private theorem angular_identity (hm : good m p) (hf : Rapid f) (h : Velocity m f u)
    (hi : i = Prod.fst ∨ i = Prod.snd) (hj : j = Prod.fst ∨ j = Prod.snd)
    {q : Point →L[ℝ] ℝ} (hq : ∀ k, q (drift m k) = -(P m k * i k))
    {d : Point} (hd : ∀ k, dot k d = j k) (x : Point) :
    q (fderiv ℝ u (-x) d) = ((2*π)^2)⁻¹ *
      (oscillation (mul (fun k => i k * j k) (mul (P m) (spec f))) x).re := by
  have hiO := oscillation_integrable
    (entry_measurable (stream_measurable hm hf.integrable) hi hj)
    (entry_integrable hm hf hi hj) x
  have hs := Fourier.symbol_bound (m := m) ⟨p,hm⟩
  rw [h.fderiv_entry_of_bound hs hf.moments,oscillation,
    ← RCLike.re_to_complex,← integral_re hiO]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  have hx : dot k (-x) = -dot k x := by simp [dot]; ring
  rw [hq,hd,hx,RCLike.re_to_complex,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg]
  simp only [mul,spec,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

/-- The full complex oscillation equals a signed real velocity derivative.
The covectors −snd and fst correspond to the frequency coordinates fst
and snd, respectively, and the direction selects the second coordinate
factor of the multiplier. -/
theorem entry_identity (hm : good m p) (hf : Rapid f) (h : Velocity m f u)
    (hi : i = Prod.fst ∨ i = Prod.snd) (hj : j = Prod.fst ∨ j = Prod.snd)
    {q : Point →L[ℝ] ℝ} (hq : ∀ k, q (drift m k) = -(P m k * i k))
    {d : Point} (hd : ∀ k, dot k d = j k) (x : Point) :
    oscillation (mul (fun k => i k * j k) (mul (P m) (spec f))) x =
      Complex.ofReal ((2*π)^2 * q (fderiv ℝ u (-x) d)) := by
  have hh := entry_hermitian (stream_hermitian m f) hi hj
  refine (oscillation_real hh x).symm.trans (congrArg Complex.ofReal ?_)
  rw [angular_identity hm hf h hi hj hq hd x]
  field_simp

theorem entry_bound (hm : good m p) (hf : Rapid f) (h : Velocity m f u)
    (hb : OneBound u B) (hi : i = Prod.fst ∨ i = Prod.snd)
    (hj : j = Prod.fst ∨ j = Prod.snd) (x : Point) :
    ‖oscillation (mul (fun k => i k * j k) (mul (P m) (spec f))) x‖ ≤ (2*π)^2 * B := by
  obtain ⟨q,hq,hq'⟩ := projected m hi
  obtain ⟨d,hd,hd'⟩ := direction hj
  have hle := (hq (fderiv ℝ u (-x) d)).trans ((fderiv ℝ u (-x)).le_opNorm d)
  rw [hd,mul_one] at hle
  rw [entry_identity hm hf h hi hj hq' hd' x,Complex.norm_real,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hle.trans (hb.2 _)) (sq_nonneg _)

end LogEuler.Plane.Rough.Weak.Physical
