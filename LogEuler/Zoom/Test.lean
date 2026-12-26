/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Core
import LogEuler.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Fourier convergence for normalized symbols. The slow variation hypothesis
only concerns positive radii. Neither convergence nor its majorant imposes a
value on the multiplier at the origin. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {L : ℝ}

/-- A common polynomial for every positive scale, at every positive radius. -/
theorem Slowly.majorant (hs : Higher.Slowly m) :
    ∃ N : ℕ, ∀ L : ℝ, 0 < L → ∀ r : ℝ, 0 < r → ‖normalized m L r‖ ≤ (1+r^2)^N := by
  obtain ⟨N, hN⟩ := hs.2.2.2.1
  refine ⟨N, fun L hL r hr => ?_⟩
  have h := hN (L^2) (r^2) (by positivity) (by positivity)
  rw [← mul_pow, sqrt_sq (mul_pos hL hr).le, sqrt_sq hL.le] at h
  rw [normalized, Real.norm_of_nonneg (div_pos (hs.1 _ (mul_pos hL hr)) (hs.1 _ hL)).le]
  exact (div_le_iff₀ (hs.1 _ hL)).mpr h

theorem Slowly.ratio (hs : Higher.Slowly m) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun L : ℝ => normalized m L r) atTop (𝓝 1) := by
  have ht : Tendsto (fun L : ℝ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  refine ((hs.2.2.1 (r^2) (by positivity)).comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  simp only [Function.comp_apply, ← mul_pow, sqrt_sq (mul_pos hL hr).le, sqrt_sq hL.le,
    normalized]

private theorem radial_measurable (hs : Higher.Slowly m) (hL : 0 < L) :
    Measurable (fun r : ℝ => normalized m L |r|) := by
  refine measurable_of_continuousOn_compl_singleton (0:ℝ) ?_
  have hp : MapsTo (fun r : ℝ => L * |r|) {0}ᶜ (Ioi 0) :=
    fun _ hr => mul_pos hL (abs_pos.mpr hr)
  exact (hs.2.2.2.2.comp (continuous_const.mul continuous_abs).continuousOn hp).div_const _

private def evenExtension (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else g |r|

private theorem even_bound (hs : Higher.Slowly m) (hL : 0 < L) :
    SymbolBound (evenExtension (normalized m L)) := by
  obtain ⟨N, hN⟩ := Slowly.majorant hs
  refine ⟨Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (radial_measurable hs hL), N, fun r => ?_⟩
  by_cases hr : r = 0
  · simp [hr, evenExtension]
  simpa only [evenExtension, ite_eq_right hr, sq_abs] using hN L hL |r| (abs_pos.mpr hr)

/-- The global real-line bound additionally uses the even extension and its
value at zero. -/
theorem Slowly.bound (hs : Higher.Slowly m) (he : ∀ x, m (-x) = m x) (hz : m 0 = 0)
    {L : ℝ} (hL : 0 < L) : SymbolBound (normalized m L) := by
  have ha : evenExtension (normalized m L) = normalized m L := by
    funext r
    by_cases hr : r = 0
    · simp [hr, normalized, evenExtension, hz]
    rw [evenExtension, ite_eq_right hr]
    rcases le_total 0 r with hp | hp
    · rw [abs_of_nonneg hp]
    · simp only [normalized, abs_of_nonpos hp, mul_neg, he]
  exact ha ▸ even_bound hs hL

private theorem drift_factor (g : ℝ → ℝ) (k : Point) :
    drift g k = g (√(sq k)) • drift (doublePower 0) k := by
  unfold drift
  rw [smul_smul]
  simp only [potential, doublePower, rpow_zero, sq]
  split <;> simp [div_eq_mul_inv]

private theorem drift_zero_radius (g : ℝ → ℝ) {k : Point} (hk : √(sq k) = 0) :
    drift g k = 0 := by
  simp [drift, potential, show √(k.1^2 + k.2^2) = 0 from hk]

/-- At every positive scale the velocity exists and is unique, even without
any assumptions about the original symbol on the nonpositive half-line. -/
theorem Slowly.velocity (hs : Higher.Slowly m) (hL : 0 < L) {f : Field} (hf : Rapid f) :
    ∃! v, Velocity (normalized m L) f v := by
  have h : drift (evenExtension (normalized m L)) = drift (normalized m L) := by
    funext k
    rcases (sqrt_nonneg (sq k)).eq_or_lt with hk | hk
    · rw [drift_zero_radius _ hk.symm, drift_zero_radius _ hk.symm]
    rw [drift_factor, drift_factor (normalized m L), evenExtension, ite_eq_right hk.ne', abs_of_pos hk]
  have hw : wave (evenExtension (normalized m L)) f = wave (normalized m L) f := by
    funext x k
    simp only [wave, h]
  simpa only [Velocity, hw] using
    hf.moments.existsUnique_velocity_of_bound (even_bound hs hL) hf.integrable

private theorem drift_limit (hs : Higher.Slowly m) (k : Point) :
    Tendsto (fun L : ℝ => drift (normalized m L) k) atTop (𝓝 (drift (doublePower 0) k)) := by
  rcases (sqrt_nonneg (sq k)).eq_or_lt with hk | hk
  · simp only [drift_zero_radius _ hk.symm]
    exact tendsto_const_nhds
  simp only [drift_factor (normalized m _)]
  simpa only [one_smul] using
    (Slowly.ratio hs hk).smul (tendsto_const_nhds (x := drift (doublePower 0) k))

private theorem drift_measurable {g : ℝ → ℝ} (hg : Measurable (fun r => g |r|)) :
    Measurable (drift g) := by
  have hr : Measurable (fun k : Point => √(sq k)) := by unfold sq; fun_prop
  have h : Measurable (fun k : Point => g (√(sq k))) := by
    simpa only [Function.comp_def, abs_of_nonneg (sqrt_nonneg _)] using hg.comp hr
  have hp : Measurable (fun k : Point => potential g (√(sq k))) := by
    exact Measurable.ite (measurableSet_eq_fun hr measurable_const)
      measurable_const (h.div (by unfold sq; fun_prop))
  exact hp.smul (measurable_snd.neg.prodMk measurable_fst)

private theorem drift_majorant (hs : Higher.Slowly m) :
    ∃ d : ℕ, ∀ L : ℝ, 0 < L → ∀ k : Point,
      ‖drift (normalized m L) k - drift (doublePower 0) k‖ ≤ 2 * ((1+‖k‖)^d * ‖k‖⁻¹) := by
  obtain ⟨N, hN⟩ := Slowly.majorant hs
  have hp : SymbolBound (fun r : ℝ => (1+r^2)^N) :=
    ⟨by fun_prop, N, fun r => by rw [Real.norm_of_nonneg (by positivity)]⟩
  obtain ⟨d, hd⟩ := hp.drift_growth
  refine ⟨d, fun L hL k => ?_⟩
  rcases (sqrt_nonneg (sq k)).eq_or_lt with hk | hk
  · rw [drift_zero_radius _ hk.symm, drift_zero_radius _ hk.symm, sub_zero, norm_zero]
    positivity
  have hb := hd k
  rw [drift_factor, norm_smul, Real.norm_of_nonneg (by positivity)] at hb
  rw [two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (le_trans ?_ hb) (le_trans ?_ hb))
  · rw [drift_factor (normalized m L), norm_smul]
    exact mul_le_mul_of_nonneg_right (hN L hL _ hk) (norm_nonneg _)
  · exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀
      (le_add_of_nonneg_right (sq_nonneg _)))

/-- Near zero we integrate one inverse power of the frequency in dimension
two. Outside the unit ball this factor costs no moment. -/
private theorem inverse_weight {w : Point → ℝ} (hw : Continuous w) (hi : Integrable w) :
    Integrable (fun k => w k * ‖k‖⁻¹) := by
  have hsm : AEStronglyMeasurable (fun k => w k * ‖k‖⁻¹) volume :=
    (hw.measurable.mul (by fun_prop : Measurable (fun k : Point => ‖k‖⁻¹))).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point) 1).exists_bound_of_continuousOn
    hw.continuousOn
  have hlow : IntegrableOn (fun k => w k * ‖k‖⁻¹) (Metric.ball 0 1) := by
    have hdim : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
    have : (volume : Measure Point).IsAddHaarMeasure := by
      change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
      infer_instance
    refine integrableOn_ball_of_norm_le_rpow (by rw [hdim]; norm_num)
      (C := C) (α := 1) (by rw [hdim]; norm_num) ?_ hsm
    filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖⁻¹), Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (hC k (Metric.ball_subset_closedBall hk)) (by positivity)
  have hhigh : IntegrableOn (fun k => w k * ‖k‖⁻¹) (Metric.ball 0 1)ᶜ := by
    unfold IntegrableOn
    apply Integrable.mono' hi.norm.integrableOn hsm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with k hk
    have hk' : 1 ≤ ‖k‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hk)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖⁻¹)]
    exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hk')
  exact integrableOn_univ.mp (by simpa using hlow.union hhigh)

/-- Convergence with any continuous frequency weight having every polynomial
moment. Integrability is stated explicitly for each positive scale. -/
theorem Slowly.frequency (hs : Higher.Slowly m) {w : Point → ℝ} (hw : Continuous w)
    (hi : ∀ d : ℕ, Integrable (fun k => (1+‖k‖)^d * w k)) :
    (∀ L : ℝ, 0 < L → Integrable (fun k =>
      w k * ‖drift (normalized m L) k - drift (doublePower 0) k‖)) ∧
    Tendsto (fun L => ∫ k, w k * ‖drift (normalized m L) k - drift (doublePower 0) k‖)
      atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := drift_majorant hs
  let B := fun k : Point => 2 * ‖(1+‖k‖)^d * w k * ‖k‖⁻¹‖
  let F := fun L k => w k * ‖drift (normalized m L) k - drift (doublePower 0) k‖
  have hb : Integrable B := (inverse_weight (by fun_prop) (hi d)).norm.const_mul 2
  have hm : ∀ L : ℝ, 0 < L → AEStronglyMeasurable (F L) volume := by
    intro L hL
    have hg : Measurable (drift (doublePower 0)) :=
      drift_measurable (by simp only [doublePower, rpow_zero]; fun_prop)
    exact (hw.measurable.mul
      ((drift_measurable (radial_measurable hs hL)).sub hg).norm).aestronglyMeasurable
  have hg : ∀ L : ℝ, 0 < L → ∀ k, ‖F L k‖ ≤ B k := by
    intro L hL k
    dsimp only [F, B]
    rw [norm_mul, norm_norm, norm_mul, norm_mul, Real.norm_of_nonneg
      (by positivity : 0 ≤ (1+‖k‖)^d), Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖⁻¹)]
    exact (mul_le_mul_of_nonneg_left (hd L hL k) (norm_nonneg (w k))).trans_eq (by ring)
  refine ⟨fun L hL => hb.mono' (hm L hL) (Eventually.of_forall (hg L hL)), ?_⟩
  have ht : Tendsto (fun L => ∫ k, F L k) atTop (𝓝 (∫ _ : Point, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hb ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL using hm L hL
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL using Eventually.of_forall (hg L hL)
    · filter_upwards with k
      simpa only [F, sub_self, norm_zero, mul_zero] using
        ((drift_limit hs k).sub (tendsto_const_nhds (x := drift (doublePower 0) k))).norm.const_mul
          (w k)
  simpa only [integral_zero] using ht

private theorem wave_difference (g : ℝ → ℝ) (f : Field) (x k : Point) :
    ‖wave g f x k - wave (doublePower 0) f x k‖ ≤
      2 * ‖transform f k‖ * ‖drift g k - drift (doublePower 0) k‖ := by
  simp only [wave, ← smul_sub, norm_smul, norm_neg]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).trans (norm_fst_le _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).trans (norm_snd_le _)

/-- The normalized velocities converge to Euler uniformly on the whole
plane for a fixed rapid scalar. -/
theorem Slowly.test (hs : Higher.Slowly m) : Test m := by
  intro f u hf hu ε hε
  let w := fun k => 2 * ‖transform f k‖
  have hw : Continuous w := continuous_const.mul hf.continuous_transform.norm
  have hi : ∀ d : ℕ, Integrable (fun k => (1+‖k‖)^d * w k) := by
    intro d
    simpa only [w, mul_left_comm (2:ℝ)] using (hf.moments d).const_mul 2
  obtain ⟨ha, ht⟩ := Slowly.frequency hs hw hi
  have h := ht.const_mul ‖((2*π)^2)⁻¹‖
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop (0:ℝ), h.eventually (ge_mem_nhds hε)] with L hL hlim
  intro v hv x
  rw [(hv.2.2 x).2, (hu.2.2 x).2, ← smul_sub, ← integral_sub (hv.2.2 x).1 (hu.2.2 x).1,
    norm_smul]
  apply le_trans _ hlim
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_integral_le_of_norm_le (ha L hL) (Eventually.of_forall
    (wave_difference (normalized m L) f x))

end LogEuler.Plane.Zoom
