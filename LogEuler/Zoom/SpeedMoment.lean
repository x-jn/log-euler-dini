/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.SpeedRatio
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# A heat moment uniform under dilation

The frequency weight `√q / (1+q)` avoids a low-frequency loss in the
normalized multiplier. For fixed positive heat time `t`, only the interval
`1 < t*q ≤ 2` is needed to recover the two velocity bounds.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
namespace LogEuler.Plane.Zoom
open Higher

variable {m : ℝ → ℝ} {μ : Measure ℝ} {n : ℕ}

private def envelope (q : ℝ) : ℝ :=
  if q ≤ 1 then q^(-(1/2):ℝ) else 2 * q^(-(5/4):ℝ)

private theorem envelope_integrable : IntegrableOn envelope (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one)]
  apply IntegrableOn.union
  · have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1:ℝ) < -(1/2))).1
    refine IntegrableOn.congr_fun hi ?_ measurableSet_Ioc
    intro q hq
    exact (ite_eq_left hq.2).symm
  · have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5/4):ℝ) < -1)
      (zero_lt_one : (0:ℝ) < 1)).integrable.const_mul (2:ℝ)
    refine IntegrableOn.congr_fun hi ?_ measurableSet_Ioi
    intro q hq
    exact (ite_eq_right (not_le.mpr hq)).symm

private theorem frequency_bound (hs : Slowly m) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, 0 < q →
      √q / (1+q) * (normalized m L (√q) / q) ≤ envelope q := by
  filter_upwards [eventually_gt_atTop (0:ℝ), normalized_potter hs] with L hL hu
  intro q hq
  have hp : 0 < normalized m L (√q) :=
    div_pos (hs.1 _ (by positivity)) (hs.1 L hL)
  unfold envelope
  split_ifs with h
  · have hm : normalized m L (√q) ≤ 1 := by
      rw [normalized, div_le_one (hs.1 L hL)]
      exact hs.2.1 _ _ (by positivity) (mul_le_of_le_one_right hL.le (sqrt_le_one.mpr h))
    calc
      _ ≤ √q * (1 / q) := mul_le_mul
        (div_le_self (sqrt_nonneg _) (le_add_of_nonneg_right hq.le))
        (div_le_div_of_nonneg_right hm hq.le) (by positivity) (sqrt_nonneg _)
      _ = _ := by
        rw [show (-(1/2):ℝ) = 1/2 - 1 by norm_num, rpow_sub_one hq.ne', sqrt_eq_rpow]
        ring
  · have he : √q / (1+q) ≤ (√q)⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
        mul_self_sqrt hq.le]
      linarith
    calc
      _ ≤ (√q)⁻¹ * ((2 * √(√q)) / q) := mul_le_mul he
        (div_le_div_of_nonneg_right (hu _ (one_le_sqrt.mpr (le_of_not_ge h))) hq.le)
        (by positivity) (by positivity)
      _ = _ := by
        rw [sqrt_eq_rpow q, sqrt_eq_rpow, ← rpow_mul hq.le, ← rpow_neg hq.le,
          show (-(5/4):ℝ) = -(1/2) + (1/2)*(1/2) - 1 by norm_num,
          rpow_sub_one hq.ne', rpow_add hq]
        ring

private def joint (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  √p.1 / (1+p.1) * ((p.2*p.1)^n * exp (-(p.2*p.1)))

private theorem joint_nonneg (n : ℕ) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    0 ≤ joint n (q,t) := by
  dsimp only [joint]
  positivity

private theorem joint_integral [SFinite μ] (hl : Law n m μ)
    (hb : ∀ q : ℝ, 0 < q → √q / (1+q) * (m (√q) / q) ≤ envelope q) :
    Integrable (joint n) ((volume.restrict (Ioi 0)).prod μ) ∧
      (∫ t, ∫ q in Ioi (0:ℝ), joint n (q,t) ∂volume ∂μ) ≤
        ∫ q in Ioi (0:ℝ), envelope q := by
  have hm : Measurable (joint n) := by unfold joint; fun_prop
  have he (q : ℝ) (hq : 0 < q) : (∫ t, joint n (q,t) ∂μ) ≤ envelope q := by
    dsimp only [joint]
    rw [integral_const_mul, (hl.2 q hq).2]
    exact hb q hq
  have hi : Integrable (joint n) ((volume.restrict (Ioi 0)).prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact (hl.2 q hq).1.const_mul (√q / (1+q))
    · refine envelope_integrable.integrable.mono'
        (hm.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine le_trans (le_of_eq ?_) (he q hq)
      exact integral_congr_ae (hl.1.mono fun _ ht =>
        Real.norm_of_nonneg (joint_nonneg n hq ht))
  refine ⟨hi, ?_⟩
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  exact setIntegral_mono_on hi.integral_prod_left envelope_integrable measurableSet_Ioi
    (fun q hq => he q hq)

/-- Equivalent to `t^(-1/2)` at zero and `t^(-3/2)` at infinity. -/
def speedWeight (t : ℝ) : ℝ := 1 / ((t+2) * √t)

private theorem joint_lower {t : ℝ} (ht : 0 < t)
    (hi : IntegrableOn (fun q : ℝ => joint n (q,t)) (Ioi 0)) :
    exp (-2) * speedWeight t ≤ ∫ q in Ioi (0:ℝ), joint n (q,t) := by
  let D := Ioc t⁻¹ (2 * t⁻¹)
  let b := (√t)⁻¹ / (1 + 2 * t⁻¹) * exp (-2)
  have ht' := inv_pos.mpr ht
  have hd : D ⊆ Ioi 0 := fun _ h => ht'.trans h.1
  have hb (q : ℝ) (hq : q ∈ D) : b ≤ joint n (q,t) := by
    have hpos : 0 < q := hd hq
    have h1 : 1 ≤ t*q := by
      rw [← mul_inv_cancel₀ ht.ne']
      exact mul_le_mul_of_nonneg_left hq.1.le ht.le
    have h2 : t*q ≤ 2 := by
      rw [mul_comm, ← le_div_iff₀ ht, div_eq_mul_inv]
      exact hq.2
    have hw : (√t)⁻¹ / (1 + 2 * t⁻¹) ≤ √q / (1+q) := by
      rw [← sqrt_inv]
      exact div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt hq.1.le) (by positivity)
        (add_le_add_right hq.2 1)
    exact mul_le_mul hw (le_trans (exp_le_exp.mpr (neg_le_neg h2))
      (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ h1))) (exp_pos _).le
        (by positivity)
  have hc : IntegrableOn (fun _ : ℝ => b) D :=
    integrableOn_const (by unfold D; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc
    _ = ∫ _q in D, b := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * t⁻¹ - t⁻¹)]
      unfold b speedWeight
      field_simp
      ring
    _ ≤ ∫ q in D, joint n (q,t) := setIntegral_mono_on hc (hi.mono_set hd) measurableSet_Ioc hb
    _ ≤ _ := by
      refine setIntegral_mono_set hi ?_ (ae_of_all _ hd)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
      exact joint_nonneg n hq ht

/-- A fixed upper bound for the heat moment, valid for every sufficiently
large dilation. The measure in the conclusion represents the exact symbol. -/
theorem uniform_speed_moment [SFinite μ] (hm : Law n m μ) (hs : Slowly m) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ L : ℝ in atTop,
      ∃ ν : Measure ℝ, SFinite ν ∧ Law n (normalized m L) ν ∧
        Integrable speedWeight ν ∧ (∫ t, speedWeight t ∂ν) ≤ D := by
  let D := exp 2 * ∫ q in Ioi (0:ℝ), envelope q
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), frequency_bound hs] with L hL hfreq
  obtain ⟨ν, _, hl⟩ := normalized_law hm hL (hs.1 L hL)
  obtain ⟨hj, hb⟩ := joint_integral hl hfreq
  have he : ∀ᵐ t ∂ν, speedWeight t ≤ exp 2 * ∫ q in Ioi (0:ℝ), joint n (q,t) := by
    filter_upwards [hl.1, hj.prod_left_ae] with t ht hi
    have h := joint_lower ht hi
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at h
    exact h
  have hk := hj.integral_prod_right.const_mul (exp 2)
  have hi : Integrable speedWeight ν := by
    have hmeas : Measurable speedWeight := by unfold speedWeight; fun_prop
    refine hk.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hl.1, he] with t ht h
    rw [Real.norm_of_nonneg (show 0 ≤ speedWeight t by unfold speedWeight; positivity)]
    exact h
  refine ⟨ν, inferInstance, hl, hi, (integral_mono_ae hi hk he).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans (le_max_right _ _)

end LogEuler.Plane.Zoom
