/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakExtraTri
import LogEuler.Rough.WeakCubicBasic
import LogEuler.Rough.WeakConvolution

/-! Fourier strain of the correction, uniformly in the exponent. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

namespace Extra

private theorem coordinate {i : Point → ℝ} (hi : i = Prod.fst ∨ i = Prod.snd) :
    Measurable i ∧ ∀ k, ‖i k‖ ≤ ‖k‖ := by
  rcases hi with rfl | rfl
  · exact ⟨measurable_fst, norm_fst_le⟩
  · exact ⟨measurable_snd, norm_snd_le⟩

/-- The first and second frequency moments have the same L¹ majorant. -/
theorem strain (p : ℝ) {d : Spec} (hd : L2 d) (hh : Hermitian d) :
    Strain (mul (extra p) d) (coeff * size d) := by
  have hc := Cubic.cauchy W_nonneg (fun k => norm_nonneg (d k)) W_square hd.2
  have hm : Measurable (mul (extra p) d) :=
    (Complex.measurable_ofReal.comp (extra_measurable p)).mul hd.1
  have he (k : Point) : ‖mul (extra p) d k‖ = extra p k * ‖d k‖ := by
    rw [mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (extra_nonneg p k)]
  refine ⟨mul_nonneg coeff_nonneg (sqrt_nonneg _), hm, ?_, ?_, ?_⟩
  · intro k
    have h : extra p (-k) = extra p k := by simp [extra, Plane.sq]
    simp only [mul,h,hh k,map_mul,Complex.conj_ofReal]
  · refine hc.1.mono' (measurable_id.norm.mul hm.norm).aestronglyMeasurable ?_
    filter_upwards with k
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (first p k) (norm_nonneg _)
  intro i j hi hj
  let b := mul (fun k => i k * j k) (mul (extra p) d)
  have hb : Measurable b :=
    (Complex.measurable_ofReal.comp ((coordinate hi).1.mul (coordinate hj).1)).mul hm
  have hle (k : Point) : ‖b k‖ ≤ W k * ‖d k‖ := by
    change ‖(↑(i k * j k) : ℂ) * mul (extra p) d k‖ ≤ _
    rw [norm_mul, Complex.norm_real, norm_mul]
    calc
      _ ≤ ‖k‖ * ‖k‖ * ‖mul (extra p) d k‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul ((coordinate hi).2 k) ((coordinate hj).2 k)
          (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ _ := by
        rw [he, ← pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (second p k) (norm_nonneg _)
  have hb' : Integrable b := hc.1.mono' hb.aestronglyMeasurable (Eventually.of_forall hle)
  have hB : (∫ k, ‖b k‖) ≤ coeff * size d := (integral_mono hb'.norm hc.1 hle).trans hc.2
  intro f g hf hg l u hl hu hf' hg'
  exact (convolution_bound_l1 hb hb' f g hf hg l u hl hu hf' hg').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
      (show 0 ≤ size f from sqrt_nonneg _)) (show 0 ≤ size g from sqrt_nonneg _))

end Extra

/-- The correction alone has a uniform strain estimate. The bound even
holds for all real exponents by Extra.strain. -/
theorem extra_strain {m : ℝ → ℝ} {p : ℝ} (_hm : good m p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Spec, L2 d → Hermitian d →
      Strain (mul (extra p) d) (C * size d) :=
  ⟨Extra.coeff, Extra.coeff_nonneg, fun _ => Extra.strain p⟩

end LogEuler.Plane.Rough.Weak
