/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakWeightBasic
public import LogEuler.Rough.Velocity
import all LogEuler.Differentiation

/-!
# Absolute convergence for the stream function differentiated once

At zero frequency the potential has the stated value zero. The stream
function itself need not be absolutely integrable in frequency space.
The first derivative is absolutely integrable even for the rough data.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak.Physical

variable {m : ℝ → ℝ} {a b p : ℝ} {f : Field}

theorem spec_continuous (hf : Integrable f) : Continuous (spec f) := by
  have ht := continuous_hat hf
  exact (Complex.continuous_ofReal.comp ht.fst).add
    ((Complex.continuous_ofReal.comp ht.snd).mul continuous_const)

theorem spec_hermitian (f : Field) : Hermitian (spec f) := by
  intro k
  have hd (x : Point) : dot (-k) x = -dot k x := by simp [dot]; ring
  simp only [spec,transform,hd,cos_neg,sin_neg,mul_neg,neg_neg,integral_neg,
    map_add,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul]

theorem stream_measurable (hm : good m p) (hf : Integrable f) :
    Measurable (mul (P m) (spec f)) :=
  (Complex.continuous_ofReal.measurable.comp (P_measurable hm)).mul
    (spec_continuous hf).measurable

theorem stream_hermitian (m : ℝ → ℝ) (f : Field) : Hermitian (mul (P m) (spec f)) := by
  intro k
  have he : P m (-k) = P m k := by simp [P,Plane.sq]
  simp only [mul,he,spec_hermitian f k,map_mul,Complex.conj_ofReal]

theorem spec_norm_le (f : Field) (k : Point) : ‖spec f k‖ ≤ 2 * ‖transform f k‖ := by
  unfold spec
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,two_mul]
  exact add_le_add (norm_fst_le _) (norm_snd_le _)

theorem weighted_eq (m : ℝ → ℝ) (f : Field) (k : Point) :
    ‖k‖ * ‖mul (P m) (spec f) k‖ = ‖drift m k‖ * ‖spec f k‖ := by
  have he : drift m k = P m k • (-k.2,k.1) := rfl
  rw [he,norm_smul,show ‖(-k.2,k.1)‖ = ‖k‖ by simp [Prod.norm_def,max_comm]]
  unfold mul
  rw [norm_mul,Complex.norm_real]
  ring

private theorem weighted_le_aux (m : ℝ → ℝ)
    (hb : ∀ k, ‖transform f k‖ * (1 + ‖k‖^2) ≤ 2*b) (k : Point) :
    ‖k‖ * ‖mul (P m) (spec f) k‖ ≤ 4*b * Fourier.weight m k := by
  have ht := (le_div_iff₀ (by positivity : 0 < 1+‖k‖^2)).mpr (hb k)
  rw [weighted_eq]
  refine (mul_le_mul_of_nonneg_left ((spec_norm_le f k).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num))) (norm_nonneg _)).trans_eq ?_
  unfold Fourier.weight
  ring

theorem weighted_le (_hm : good m p) (hf : XBound a f b) (k : Point) :
    ‖k‖ * ‖mul (P m) (spec f) k‖ ≤ 4*b * Fourier.weight m k :=
  weighted_le_aux m hf.transform_le k

private theorem weighted_integrable (hm : good m p) (hf : Integrable f)
    (hb : ∀ k, ‖transform f k‖ * (1 + ‖k‖^2) ≤ 2*b) :
    Integrable (fun k => ‖k‖ * ‖mul (P m) (spec f) k‖) := by
  have hi := (Fourier.weight_integrable (m := m) ⟨p,hm⟩).const_mul (4*b)
  refine hi.mono' (measurable_id.norm.mul (stream_measurable hm hf).norm).aestronglyMeasurable ?_
  filter_upwards with k
  rw [Real.norm_of_nonneg (by positivity)]
  exact weighted_le_aux m hb k

theorem base (hm : good m p) (hf : XBound a f b) :
    Measurable (mul (P m) (spec f)) ∧ Hermitian (mul (P m) (spec f)) ∧
      Integrable (fun k => ‖k‖ * ‖mul (P m) (spec f) k‖) :=
  ⟨stream_measurable hm hf.l1.1,stream_hermitian m f,
    weighted_integrable hm hf.l1.1 hf.transform_le⟩

theorem rapid_weighted (hm : good m p) (hf : Rapid f) :
    Integrable (fun k => ‖k‖ * ‖mul (P m) (spec f) k‖) := by
  have hs : ∃ c, SobBound f c :=
    ⟨_,sobBound_of_rapid hf (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨c,hc⟩ := hs
  exact weighted_integrable hm hf.integrable (hc.transform_le hf)

end LogEuler.Plane.Rough.Weak.Physical
