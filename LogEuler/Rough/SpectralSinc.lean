/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith

/-! Averaging Fourier differences over a segment controls its directional tail. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Rough

private theorem average_one_sub_cos (d : ℝ) :
    (∫ t in Icc (0 : ℝ) 1, 1 - cos (t * d)) = 1 - sinc d := by
  by_cases hd : d = 0
  · simp [hd]
  have hc : Continuous (fun t : ℝ => cos (t * d)) := by fun_prop
  rw [integral_sub (integrable_const (1 : ℝ)) hc.integrableOn_Icc,
    setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul, sub_zero, one_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right Real.cos hd, integral_cos, zero_mul, one_mul,
    sin_zero, sub_zero, smul_eq_mul, sinc_of_ne_zero hd, div_eq_inv_mul]

private theorem half_le_segment_average {d : ℝ} (hd : 2 ≤ |d|) :
    1 ≤ 2 * (1 - sinc d) := by
  have hd0 : d ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hd)
  have h : sinc d ≤ (2 : ℝ)⁻¹ :=
    (sinc_le_inv_abs hd0).trans (inv_anti₀ (by norm_num) hd)
  linarith

/-- A uniform bound on the weighted Fourier difference on a segment controls
the mass where the total phase along that segment has absolute value at least two. -/
theorem sinc_average {w : Field} (hw : Integrable w) (hn : ∀ k, 0 ≤ w k)
    {v : Point} {B : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, (∫ k, w k * (1 - cos (t * dot k v))) ≤ B) :
    (∫ k in {k | 2 ≤ |dot k v|}, w k) ≤ 2 * B := by
  let f : Point → ℝ → ℝ := fun k t => w k * (1 - cos (t * dot k v))
  have hc : Continuous (fun p : Point × ℝ => 1 - cos (p.2 * dot p.1 v)) := by
    unfold dot
    fun_prop
  have hf : Integrable (Function.uncurry f)
      ((volume : Measure Point).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    refine (hw.comp_fst (volume.restrict (Icc (0 : ℝ) 1))).mul_bdd
      (c := 2) hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    linarith [neg_one_le_cos (p.2 * dot p.1 v)]
  have hs : MeasurableSet {k : Point | 2 ≤ |dot k v|} := by
    apply measurableSet_le measurable_const
    unfold dot
    fun_prop
  have hpoint (k : Point) :
      {k : Point | 2 ≤ |dot k v|}.indicator w k ≤ 2 * (∫ t in Icc (0 : ℝ) 1, f k t) := by
    unfold f
    rw [integral_const_mul, average_one_sub_cos, mul_left_comm]
    by_cases hk : 2 ≤ |dot k v|
    · rw [indicator_of_mem hk]
      exact le_mul_of_one_le_right (hn k) (half_le_segment_average hk)
    · rw [indicator_of_notMem hk]
      exact mul_nonneg (hn k) (mul_nonneg (by norm_num) (sub_nonneg.mpr (sinc_le_one _)))
  calc
    _ = ∫ k, {k : Point | 2 ≤ |dot k v|}.indicator w k := (integral_indicator hs).symm
    _ ≤ ∫ k, 2 * (∫ t in Icc (0 : ℝ) 1, f k t) :=
      integral_mono (hw.indicator hs) (hf.integral_prod_left.const_mul 2) hpoint
    _ = 2 * (∫ t in Icc (0 : ℝ) 1, ∫ k, f k t) := by
      rw [integral_const_mul, integral_integral_swap hf]
    _ ≤ 2 * (∫ _t in Icc (0 : ℝ) 1, B) := by
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hf.integral_prod_right (integrable_const B) measurableSet_Icc hb)
        (by norm_num)
    _ = 2 * B := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, smul_eq_mul, sub_zero, one_mul]

end LogEuler.Plane.Rough
