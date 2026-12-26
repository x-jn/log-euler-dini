/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Core

/-! Dilation of a positive heat law and a uniform power bound at large radii. -/
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set
open scoped ENNReal Topology
namespace LogEuler.Plane.Zoom
open Higher

variable {m : ℝ → ℝ} {μ : Measure ℝ} {n : ℕ}

/-- The pushforward under heat dilation has the same polynomial order.
The factor `L² / m L` accounts for both the inverse Laplacian and normalization. -/
theorem normalized_law [SFinite μ] (hm : Law n m μ) {L : ℝ} (hL : 0 < L)
    (hp : 0 < m L) :
    ∃ ν : Measure ℝ, SFinite ν ∧ Law n (normalized m L) ν := by
  let T : ℝ → ℝ := fun h => h * L^2
  have hT : Measurable T := measurable_id.mul_const _
  let c := ENNReal.ofReal (L^2 / m L)
  refine ⟨c • (μ.map T), inferInstance, ?_, ?_⟩
  · have he : ∀ᵐ t ∂(μ.map T), 0 < t := by
      rw [ae_map_iff hT.aemeasurable measurableSet_Ioi]
      exact hm.1.mono fun _ ht => mul_pos ht (by positivity)
    rw [ae_iff] at he ⊢
    rw [smul_apply, he, smul_zero]
  intro q hq
  let g : ℝ → ℝ := fun t => (t*q)^n * exp (-(t*q))
  have hg : Measurable g := by unfold g; fun_prop
  obtain ⟨hi, he⟩ := hm.2 (L^2*q) (by positivity)
  have hc : g ∘ T = fun h => (h*(L^2*q))^n * exp (-(h*(L^2*q))) := by
    funext h
    simp only [Function.comp_apply, g, T, mul_assoc]
  change Integrable g (c • (μ.map T)) ∧ (∫ t, g t ∂(c • (μ.map T))) = _
  constructor
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    rw [integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable, hc]
    exact hi
  · rw [integral_smul_measure, integral_map hT.aemeasurable hg.aestronglyMeasurable]
    change c.toReal • (∫ t, (g ∘ T) t ∂μ) = _
    rw [hc, he, sqrt_mul (by positivity), sqrt_sq hL.le, normalized, smul_eq_mul]
    unfold c
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp

private theorem fourfold (hs : Slowly m) :
    ∀ᶠ x : ℝ in atTop, m (x * 4) ≤ 2 * m x := by
  have ht := hs.2.2.1 (4^2) (by norm_num)
  have hb := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).eventually
    (ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)))
  filter_upwards [eventually_gt_atTop (0:ℝ), hb] with x hx h
  change m (√(x^2 * 4^2)) / m (√(x^2)) < 2 at h
  rw [sqrt_mul (by positivity), sqrt_sq hx.le, sqrt_sq (by norm_num)] at h
  exact ((div_lt_iff₀ (hs.1 x hx)).mp h).le

/-- A Potter bound uniform in the second radius, using only monotonicity
and slow variation at the single ratio four. -/
theorem normalized_potter (hs : Slowly m) :
    ∀ᶠ L : ℝ in atTop, ∀ r : ℝ, 1 ≤ r → normalized m L r ≤ 2 * √r := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (fourfold hs)
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop a] with L hL hLa
  have hstep (j : ℕ) : m (L * 4^j) ≤ 2^j * m L := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hu : a ≤ L * 4^j := hLa.trans
        (le_mul_of_one_le_right hL.le (one_le_pow₀ (by norm_num)))
      rw [pow_succ, ← mul_assoc, pow_succ', mul_assoc (2:ℝ)]
      exact (ha _ hu).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  intro r hr
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ) < 4)
  have hb : (2:ℝ)^j ≤ √r := by
    refine le_trans (le_of_eq ?_) (sqrt_le_sqrt hj)
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 j, pow_mul, sqrt_sq (by positivity)]
  rw [normalized, div_le_iff₀ (hs.1 L hL)]
  refine (hs.2.1 _ _ (mul_pos hL (zero_lt_one.trans_le hr))
    (mul_le_mul_of_nonneg_left hj'.le hL.le)).trans ((hstep _).trans ?_)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (hs.1 L hL).le

end LogEuler.Plane.Zoom
