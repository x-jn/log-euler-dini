/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ContinuitySchwartz
public import LogEuler.Rough.OsgoodDyadic
public import LogEuler.Rough.Sob
public import LogEuler.Tail.Core
import all LogEuler.Rough.BudgetSeries
import all LogEuler.Tail.HeatSize
import all LogEuler.Differentiation
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Strong time continuity of a smooth slab

The scalar difference is small in the intersection norm because the
two spatial derivatives have an integrable common weight and the
oscillations of a function with bounded derivative decay geometrically.
For velocity, the low-frequency majorant retains the integrable Euler
singularity. No lower cutoff or decay assumption on the velocity enters.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal FourierTransform SchwartzMap ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {f : Field} {T t : ℝ} {θ : History} {u : Wind}
open Picard.Tail

variable {a b : ℝ}

private def xCost : ℝ := 30 + ∫ x, weight x

private theorem xCost_ge : 30 ≤ xCost :=
  le_add_of_nonneg_right (integral_nonneg fun x => (weight_pos x).le)

private theorem bound_of_jets (ha : a ≤ 1) (hf : Rapid f) (hb : 0 ≤ b)
    (hj : ∀ i ≤ 2, ∀ x : Point,
      (1+‖x‖)^4 * ‖iteratedFDeriv ℝ i f x‖ ≤ b) :
    XBound a f (xCost*b) := by
  have hw (i : ℕ) (hi : i ≤ 2) (x : Point) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ b * weight x := by
    rw [weight_eq,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact hj i hi x
  have hu (i : ℕ) (hi : i ≤ 2) (x : Point) : ‖iteratedFDeriv ℝ i f x‖ ≤ b :=
    (hw i hi x).trans (mul_le_of_le_one_right hb (weight_le_one x))
  have hd (x : Point) : ‖fderiv ℝ f x‖ ≤ b := by
    simpa only [norm_iteratedFDeriv_one] using hu 1 (by decide) x
  have hp (j : ℕ) : parts a f j ≤ b * clippedWeight a 1 j := by
    have ho := osc_of_gradient (hf.1.differentiable (by simp)) hd j
    refine (mul_le_mul_of_nonneg_left ho (wt_pos a j).le).trans_eq ?_
    unfold clippedWeight
    rw [min_eq_right (show (1/2:ℝ)^j ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)),
      div_pow, one_pow, one_div]
    ring
  obtain ⟨hs,hs'⟩ := clipped_one ha
  have hi := Summable.of_nonneg_of_le (parts_nonneg a f) hp (hs.mul_left b)
  rw [xBound_iff_of_rapid hf]
  refine ⟨⟨?_,hi,?_⟩, ?_⟩
  · intro x
    have hv : |f x| ≤ b := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hu 0 (by decide) x
    exact hv.trans (le_mul_of_one_le_left hb (by linarith [xCost_ge]))
  · refine (hi.tsum_le_tsum hp (hs.mul_left b)).trans ?_
    rw [tsum_mul_left,mul_comm xCost]
    exact mul_le_mul_of_nonneg_left (hs'.trans xCost_ge) hb
  · intro i hi'
    have hW := unit_weight_integrable.const_mul b
    have hI : Integrable (iteratedFDeriv ℝ i f) := hW.mono'
      (hf.1.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
      (Eventually.of_forall (hw i hi'))
    refine ⟨hI,(integral_mono hI.norm hW (hw i hi')).trans ?_⟩
    rw [integral_const_mul,mul_comm xCost]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) hb

/-- Only the upper restriction on the weight is needed for smooth fields. -/
theorem smooth_xcont_of_le (ha' : a ≤ 1) (h : Closed m f T θ u) :
    XCont a (Icc 0 T) θ := by
  constructor
  · intro s hs
    have hr := h.rapid_at hs
    let P := (Finset.Iic ((4,2) : ℕ × ℕ)).sup (schwartzSeminormFamily ℝ Point ℝ)
    have hh (i : ℕ) (hi : i ≤ 2) (x : Point) :
        (1+‖x‖)^4 * ‖iteratedFDeriv ℝ i (θ s) x‖ ≤ 2^4 * P hr.schwartz :=
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (4,2)) le_rfl hi hr.schwartz x
    have hn : 0 ≤ 2^4 * P hr.schwartz := le_trans (by positivity) (hh 0 (by decide) 0)
    exact ⟨_, bound_of_jets ha' hr hn hh⟩
  · intro s hs ε hε
    have hC : 0 < xCost := by linarith [xCost_ge]
    have he := div_pos hε hC
    filter_upwards [eventually_mem_nhdsWithin,
      smooth_weighted_difference h hs 4 2 he] with r hr hsmall
    have hb := bound_of_jets ha' ((h.rapid_at hr).sub (h.rapid_at hs)) he.le hsmall
    simpa only [mul_div_cancel₀ _ hC.ne'] using hb

/-- The usual exponent range for the positive result. -/
theorem smooth_xcont (_ha : 0 ≤ a) (ha' : a ≤ 1) (h : Closed m f T θ u) :
    XCont a (Icc 0 T) θ := smooth_xcont_of_le ha' h

private def singularWeight (k : Point) : ℝ := weight k * ‖k‖⁻¹

private theorem singular_nonneg (k : Point) : 0 ≤ singularWeight k :=
  mul_nonneg (weight_pos k).le (by positivity)

private theorem singular_integrable : Integrable singularWeight :=
  integrable_weight_inv weight_continuous unit_weight_integrable

private def velCost : ℝ := ((2*π)^2)⁻¹ * 4 * (1 + ∫ k, singularWeight k)

private theorem velCost_pos : 0 < velCost := by
  have hw : 0 ≤ (∫ k, singularWeight k) := integral_nonneg fun k => singular_nonneg k
  unfold velCost
  positivity

private theorem normalized_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} (hb : 0 ≤ b) (hF : ∀ k, ‖F k‖ ≤ 4*b*singularWeight k) :
    ‖((2*π)^2)⁻¹ • (∫ k, F k)‖ ≤ velCost*b := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have hi := norm_integral_le_of_norm_le (singular_integrable.const_mul (4*b))
    (Eventually.of_forall hF)
  rw [integral_const_mul] at hi
  refine (mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)))
    (by positivity : (0:ℝ) ≤ ((2*π)^2)⁻¹)).trans_eq ?_
  unfold velCost
  ring

private theorem symbol_product {d : ℕ} (k : Point)
    (hd : ‖drift m k‖ ≤ (1+‖k‖)^d * ‖k‖⁻¹)
    (hk : (1+‖k‖)^(d+5) * ‖transform f k‖ ≤ b) :
    (1+‖k‖) * (‖transform f k‖ * ‖drift m k‖) ≤ b * singularWeight k := by
  calc
    _ ≤ (1+‖k‖) * (‖transform f k‖ * ((1+‖k‖)^d * ‖k‖⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (by positivity)
    _ = ((1+‖k‖)^(d+5) * ‖transform f k‖) * singularWeight k := by
      unfold singularWeight
      rw [weight_eq,pow_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (singular_nonneg _)

private theorem lift_norm {A : Point → Point} (k : Point) :
    ‖liftCoeff A k‖ ≤ 2 * (1+‖k‖) * ‖A k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [liftCoeff,ContinuousLinearMap.smulRight_apply,norm_smul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (pairing_bound k x) (norm_nonneg _)

private theorem coeff_norm (m : ℝ → ℝ) (f : Field) (k : Point) :
    ‖sinCoeff m f k‖ ≤ ‖transform f k‖ * ‖drift m k‖ ∧
    ‖cosCoeff m f k‖ ≤ ‖transform f k‖ * ‖drift m k‖ := by
  rw [sinCoeff,cosCoeff,norm_smul,norm_smul,norm_neg,norm_neg]
  exact ⟨mul_le_mul_of_nonneg_right (norm_fst_le _) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (norm_snd_le _) (norm_nonneg _)⟩

private theorem bound_of_transform {v : VectorField} {d : ℕ}
    (hm : SymbolBound m) (hf : Rapid f) (hv : Velocity m f v) (hb : 0 ≤ b)
    (hd : ∀ k : Point, ‖drift m k‖ ≤ (1+‖k‖)^d * ‖k‖⁻¹)
    (hh : ∀ k : Point, (1+‖k‖)^(d+5) * ‖transform f k‖ ≤ b) :
    OneBound v (velCost*b) := by
  have hk (k : Point) := symbol_product k (hd k) (hh k)
  have h₁ := sinCoeff_moments hm hv.1 hf.moments
  have h₂ := cosCoeff_moments hm hv.1 hf.moments
  constructor
  · intro x
    rw [hv.eq_osc,Pi.smul_apply]
    apply normalized_integral hb
    intro k
    obtain ⟨hs,hc⟩ := coeff_norm m f k
    have he := (le_mul_of_one_le_left
      (show 0 ≤ ‖transform f k‖ * ‖drift m k‖ by positivity)
      (show 1 ≤ 1 + ‖k‖ by simp)).trans (hk k)
    refine ((osc_bound _ _ x k).trans (add_le_add (hs.trans he) (hc.trans he))).trans ?_
    linarith only [mul_nonneg hb (singular_nonneg k)]
  · intro x
    have hv' : HasFDerivAt v (((2*π)^2)⁻¹ •
        (∫ k, osc (liftCoeff (-cosCoeff m f)) (liftCoeff (sinCoeff m f)) x k)) x := by
      rw [hv.eq_osc]
      exact (integral_osc_deriv h₁ h₂ x).const_smul _
    rw [hv'.fderiv]
    apply normalized_integral hb
    intro k
    obtain ⟨hs,hc⟩ := coeff_norm m f k
    have hh' : ‖(-cosCoeff m f) k‖ ≤ ‖transform f k‖ * ‖drift m k‖ := by
      simpa only [Pi.neg_apply,norm_neg] using hc
    refine (osc_bound _ _ x k).trans ?_
    refine (add_le_add ((lift_norm k).trans
      (mul_le_mul_of_nonneg_left hh' (by positivity))) ((lift_norm k).trans
      (mul_le_mul_of_nonneg_left hs (by positivity)))).trans ?_
    linarith only [hk k]

/-- The only restriction on the symbol is the growth and measurability
condition used for Fourier reconstruction. -/
theorem smooth_onecont (hm : SymbolBound m) (h : Closed m f T θ u) :
    OneCont (Icc 0 T) u := by
  have hv (r : ℝ) (hr : r ∈ Icc 0 T) : Velocity m (θ r) (u r) :=
    (h.2.2.2.2.2 r hr).2.1
  constructor
  · intro s hs
    have hu := hv s hs
    have hmom := (h.rapid_at hs).moments
    obtain ⟨A,hA⟩ := hu.bounded_derivatives hm hmom 0
    obtain ⟨B,hB⟩ := hu.bounded_derivatives hm hmom 1
    refine ⟨(hu.smooth_of_bound hm hmom).of_le (by simp),max A B,?_,?_⟩
    · intro x
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact (hA x).trans (le_max_left _ _)
    · intro x
      rw [← norm_iteratedFDeriv_one]
      exact (hB x).trans (le_max_right _ _)
  · intro s hs ε hε
    obtain ⟨d,hd⟩ := hm.drift_growth
    have he := div_pos hε velCost_pos
    filter_upwards [eventually_mem_nhdsWithin,
      smooth_transform_difference h hs (d+5) he] with r hr hsmall
    have hw := bound_of_transform hm ((h.rapid_at hr).sub (h.rapid_at hs))
      ((hv r hr).sub (hv s hs)) he.le hd hsmall
    simpa only [mul_div_cancel₀ _ velCost_pos.ne'] using hw

theorem one_to_bcont {s : Set ℝ} (h : OneCont s u) : BCont s u := by
  constructor
  · intro t ht
    obtain ⟨hc,b,hb⟩ := h.1 t ht
    exact ⟨hc.continuous,b,hb.1⟩
  · intro t ht ε he
    filter_upwards [h.2 t ht ε he] with r hr
    exact hr.1

theorem smooth_bcont (hm : SymbolBound m) (h : Closed m f T θ u) :
    BCont (Icc 0 T) u := one_to_bcont (smooth_onecont hm h)

end LogEuler.Plane.Rough
