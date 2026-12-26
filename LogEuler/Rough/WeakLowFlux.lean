/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakLowIntegral
public import LogEuler.Rough.WeakWeight
import Mathlib.MeasureTheory.Group.Integral

/-! Two spatial estimates for the transport convolution near the origin. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Rough.Weak.Low

variable {m : ℝ → ℝ} {p S : ℝ} {f : Field} {g : Path}

private theorem cross_le (l k : Point) : |cross l k| ≤ 2 * ‖k‖ * ‖l‖ := by
  rw [cross]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
    ← Real.norm_eq_abs, show 2 * ‖k‖ * ‖l‖ = ‖l‖ * ‖k‖ + ‖l‖ * ‖k‖ by ring]
  exact add_le_add
    (mul_le_mul (norm_fst_le l) (norm_snd_le k) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le l) (norm_fst_le k) (norm_nonneg _) (norm_nonneg _))

private theorem advect_le (hm : good m p) (z : Spec) (k l : Point) :
    ‖advect m z z k l‖ ≤ 2 * ‖k‖ * (‖l‖ * P m l) * (‖z (k-l)‖ * ‖z l‖) := by
  rw [advect, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (P_nonneg hm _)]
  have h := mul_le_mul_of_nonneg_right (cross_le l k) (P_nonneg hm l)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg (z l)))
    (norm_nonneg (z (k-l)))).trans_eq ?_
  ring

/-- Away from zero the velocity multiplier is bounded. The remaining
two amplitudes are in L² with the same norm after reflection and shift. -/
private theorem high_part (hm : good m p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Spec, L2 z → ∀ k : Point,
      Integrable (advect m z z k) →
      ‖∫ l in ballᶜ, advect m z z k l‖^2 ≤ ‖k‖^2 * C * (weight z * density z k) := by
  obtain ⟨C,hC,_,_,hc⟩ := weight_bounds hm (Or.inl rfl)
  refine ⟨(2*C)^2, sq_nonneg _, ?_⟩
  intro z hz k hf
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hi : Integrable (fun l => ‖z (k-l)‖^2) := hz.2.comp_sub_left k
  have hj : Integrable (fun l => ‖k‖ * C * (‖z (k-l)‖^2 + ‖z l‖^2)) :=
    (hi.add hz.2).const_mul (‖k‖ * C)
  have he : ‖∫ l in ballᶜ, advect m z z k l‖ ≤
      ∫ l, ‖k‖ * C * (‖z (k-l)‖^2 + ‖z l‖^2) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae hf.norm.integrableOn hj.integrableOn ?_).trans
      (setIntegral_le_integral hj (ae_of_all _ fun _ => by positivity))
    filter_upwards [ae_restrict_mem (show MeasurableSet ballᶜ from
      measurableSet_closedBall.compl)] with l hl
    have hl' := le_of_lt (lt_of_not_ge (mt (mem_ball l).2 hl))
    calc
      _ ≤ _ := advect_le hm z k l
      _ ≤ 2 * ‖k‖ * C * (‖z (k-l)‖ * ‖z l‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc l hl') (by positivity))
          (by positivity)
      _ = ‖k‖ * C * (2 * ‖z (k-l)‖ * ‖z l‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg (‖z (k-l)‖ - ‖z l‖)]) (by positivity)
  rw [integral_const_mul, integral_add hi hz.2,
    integral_sub_left_eq_self (fun l => ‖z l‖^2) volume k] at he
  change _ ≤ ‖k‖ * C * (squareNorm z + squareNorm z) at he
  rw [← size_sq] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  calc
    _ = ‖k‖^2 * (2*C)^2 * size z ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (density_hi z k) (by positivity)

/-- At the Euler endpoint one uses the local L¹ kernel and the uniform
Fourier bound. For every positive exponent the low kernel is in L² and
the second Cauchy factor is the sheared product of squared amplitudes. -/
private theorem low_part (hm : good m p) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Spec, (p = 0 → ∀ l, ‖z l‖ ≤ B) →
      ∀ k : Point, Integrable (pairSq z k) → Integrable (advect m z z k) →
      ‖∫ l in ball, advect m z z k l‖^2 ≤ ‖k‖^2 * C * (weight z * density z k) := by
  rcases hm.1.eq_or_lt with h|h
  · let M := ∫ l in ball, ‖l‖ * P m l
    refine ⟨(2 * B^2 * M)^2, sq_nonneg _, ?_⟩
    intro z hb k _ hf
    have hB := hb h.symm
    have he : ‖∫ l in ball, advect m z z k l‖ ≤ 2 * ‖k‖ * B^2 * M := by
      have hi : Integrable (fun l : Point => ‖l‖ * P m l) (volume.restrict ball) := P_vel_low hm
      dsimp [M]
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_ae hf.norm.integrableOn (hi.const_mul _) ?_)
      filter_upwards with l
      have hol : ‖z (k-l)‖ * ‖z l‖ ≤ B^2 := by
        rw [pow_two]
        exact mul_le_mul (hB _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hB l))
      have hp := P_nonneg hm l
      refine (advect_le hm z k l).trans ?_
      exact (mul_le_mul_of_nonneg_left hol
        (show 0 ≤ 2 * ‖k‖ * (‖l‖ * P m l) by positivity)).trans_eq (by ring)
    refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
    rw [show (2 * ‖k‖ * B^2 * M)^2 = ‖k‖^2 * (2 * B^2 * M)^2 by ring]
    exact le_mul_of_one_le_right (by positivity)
      ((le_add_of_nonneg_right (conv_nonneg z k)).trans (density_lo z k))
  · let M := ∫ l in ball, (‖l‖ * P m l)^2
    have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
    refine ⟨4 * M, by positivity, ?_⟩
    intro z _ k hi hf
    have hj : Integrable (fun l : Point => (‖l‖ * P m l)^2) (volume.restrict ball) :=
      P_vel_low_sq hm h
    have hl : ∀ᵐ l ∂volume.restrict ball, ‖advect m z z k l‖^2 ≤
        (‖l‖ * P m l)^2 * ((2 * ‖k‖)^2 * pairSq z k l) := by
      filter_upwards with l
      refine (pow_le_pow_left₀ (norm_nonneg _) (advect_le hm z k l) 2).trans_eq ?_
      rw [pairSq]
      ring
    have he := cauchy hf.integrableOn hj (hi.integrableOn.const_mul ((2 * ‖k‖)^2))
      (fun _ => sq_nonneg _) (fun l => mul_nonneg (sq_nonneg _) (pair_nonneg z k l)) hl
    rw [integral_const_mul] at he
    refine he.trans ?_
    calc
      _ = ‖k‖^2 * (4 * M) * (∫ l in ball, pairSq z k l) := by unfold M; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hle : (∫ l in ball, pairSq z k l) ≤ conv z k :=
          setIntegral_le_integral hi (ae_of_all _ (pair_nonneg z k))
        exact hle.trans ((le_add_of_nonneg_left zero_le_one).trans (density_lo z k))

/-- The flux loses exactly one power of the output frequency. Both
factors after the loss are integrable on the time-frequency cylinder. -/
theorem flux (hm : good m p) (hg : Solution m p S f g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ᵐ k ∂volume,
      ‖rhs m (g t) k‖^2 ≤ weight (g t) * (‖k‖^2 * C * density (g t) k) := by
  have hB : ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 S),
      p = 0 → ∀ k, ‖g t k‖ ≤ B := by
    by_cases h : p = 0
    · obtain ⟨B,hb⟩ := hg.2.1.2.2.2 h
      exact ⟨B, hb.mono fun _ h' _ => h'⟩
    exact ⟨0, ae_of_all _ fun _ h' => False.elim (h h')⟩
  obtain ⟨B,hb⟩ := hB
  obtain ⟨C,hC,hc⟩ := low_part hm B
  obtain ⟨D,hD,hd⟩ := high_part hm
  refine ⟨‖(fac : ℂ)‖^2 * 2 * (C + D), by positivity, ?_⟩
  filter_upwards [hb, hg.2.1.2.1, hg.2.2.1] with t ht hz hi
  filter_upwards [(conv_data hz.1).1, hi] with k hk hk'
  rw [rhs, norm_mul, mul_pow, ← integral_add_compl (show MeasurableSet ball from
    measurableSet_closedBall) hk']
  refine (mul_le_mul_of_nonneg_left ((norm_add_sq _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hc _ ht k hk hk') (hd _ hz.1 k hk')) (by norm_num))) (sq_nonneg _)).trans_eq ?_
  ring

end LogEuler.Plane.Rough.Weak.Low

