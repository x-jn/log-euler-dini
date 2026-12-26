/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Action
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! Riccati comparison for the cumulative weights and the strain limit. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough.Increments

variable {p : ℕ → ℝ → ℝ} {T s t : ℝ}

private def coef (h : Increments p T) : ℝ := h.2.2.choose

private theorem coef_pos (h : Increments p T) : 0 < h.coef := h.2.2.choose_spec.1

private theorem step (h : Increments p T) (n : ℕ) (hs : s ∈ Icc 0 T) :
    0 ≤ p (n+1) s - p n s ∧
    exp (-h.coef*s) * weight p n s - (1/2:ℝ)^(n+1) ≤ p (n+1) s - p n s ∧
    p (n+1) s - p n s ≤ exp (h.coef*s) * weight p n s + (1/2:ℝ)^(n+1) :=
  h.2.2.choose_spec.2 n s hs

private theorem pmono (h : Increments p T) (hs : s ∈ Icc 0 T) :
    Monotone (fun n => p n s) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (h.step n hs).1

private theorem pnonneg (h : Increments p T) (n : ℕ) (hs : s ∈ Icc 0 T) : 0 ≤ p n s :=
  (h.2.1 s hs).symm.trans_le (h.pmono hs (Nat.zero_le n))

private theorem weight_pos (p : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :
    0 < weight p n s := exp_pos _

private theorem weight_anti (h : Increments p T) (n : ℕ) :
    AntitoneOn (weight p n) (Icc 0 T) := by
  intro a ha b hb hab
  have h₀ : IntervalIntegrable (p n) volume 0 a :=
    ContinuousOn.intervalIntegrable_of_Icc ha.1 ((h.1 n).mono (Icc_subset_Icc_right ha.2))
  have h₁ : IntervalIntegrable (p n) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab ((h.1 n).mono (Icc_subset_Icc ha.1 hb.2))
  have h₂ : 0 ≤ ∫ t in a..b, p n t :=
    intervalIntegral.integral_nonneg hab fun _ ht =>
      h.pnonneg n ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  unfold weight
  rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₁, exp_le_exp]
  exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_right h₂) (by norm_num)

private theorem weight_le (h : Increments p T) (n : ℕ) (hs : s ∈ Icc 0 T) :
    weight p n s ≤ 1 := by
  have he : weight p n 0 = 1 := by simp [weight]
  exact ((h.weight_anti n) ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1).trans_eq he

private theorem model_succ (p : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :
    model p (n+1) s = model p n s + weight p n s := by
  simp only [model, Finset.sum_range_succ]

private theorem model_time_zero (p : ℕ → ℝ → ℝ) (n : ℕ) : model p n 0 = n := by
  simp [model, weight]

private theorem model_nonneg (p : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) : 0 ≤ model p n s :=
  Finset.sum_nonneg fun i _ => (weight_pos p i s).le

private theorem model_pos (p : ℕ → ℝ → ℝ) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    0 < model p n s := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ i =>
    rw [model_succ]
    exact add_pos_of_nonneg_of_pos (model_nonneg p i s) (weight_pos p i s)

private theorem model_mono (p : ℕ → ℝ → ℝ) (s : ℝ) : Monotone (fun n => model p n s) := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [model_succ]
  exact le_add_of_nonneg_right (weight_pos p i s).le

private theorem model_anti (h : Increments p T) (n : ℕ) :
    AntitoneOn (model p n) (Icc 0 T) :=
  fun _ ha _ hb hab => Finset.sum_le_sum fun i _ => h.weight_anti i ha hb hab

private theorem bounds (h : Increments p T) (n : ℕ) (hs : s ∈ Icc 0 T) :
    exp (-h.coef*s) * model p n s - 1 ≤ p n s ∧
      p n s ≤ exp (h.coef*s) * model p n s + 1 := by
  have hi (m : ℕ) : exp (-h.coef*s) * model p m s - (1 - (1/2:ℝ)^m) ≤ p m s ∧
      p m s ≤ exp (h.coef*s) * model p m s + (1 - (1/2:ℝ)^m) := by
    induction m with
    | zero => simp [model, h.2.1 s hs]
    | succ i ih =>
      obtain ⟨_,hl,hu⟩ := h.step i hs
      rw [model_succ, pow_succ]
      rw [pow_succ] at hl hu
      constructor
      · linarith only [ih.1, hl]
      · linarith only [ih.2, hu]
  have he : 0 ≤ (1/2:ℝ)^n := by positivity
  constructor
  · linarith only [(hi n).1, he]
  · linarith only [(hi n).2, he]

/-- The initial strain has no finite bound as the truncation grows. -/
theorem unbounded (h : Increments p T) (ht : 0 < T) : Tendsto (fun n => p n 0) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b+1))] with n hn
  have hm := (h.bounds n ⟨le_rfl, ht.le⟩).1
  simp only [mul_zero, exp_zero, one_mul, model_time_zero] at hm
  change b + 1 ≤ (n : ℝ) at hn
  linarith only [hn, hm]

private def force (p : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, 4 * p i s * weight p i s

private theorem force_succ (p : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :
    force p (n+1) s = force p n s + 4 * p n s * weight p n s := by
  simp only [force, Finset.sum_range_succ]

private theorem model_regular (h : Increments p T) (n : ℕ) :
    ContinuousOn (model p n) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt (model p n) (-force p n t) t := by
  induction n with
  | zero =>
    have he : model p 0 = fun _ => 0 := by ext; simp [model]
    rw [he]
    refine ⟨continuousOn_const, fun t _ => ?_⟩
    simpa [force] using hasDerivAt_const t (0:ℝ)
  | succ i ih =>
    have he : model p (i+1) = fun u => model p i u + weight p i u := funext (model_succ p i)
    have hc : ContinuousOn (fun u => ∫ z in (0:ℝ)..u, p i z) (Icc 0 T) := by
      apply (intervalIntegral.continuousOn_primitive (μ := volume) (h.1 i).integrableOn_Icc).congr
      exact fun _ ht => intervalIntegral.integral_of_le ht.1
    rw [he]
    refine ⟨ih.1.add (continuousOn_const.mul hc).rexp, ?_⟩
    intro u hu
    have hd : HasDerivAt (fun r => ∫ z in (0:ℝ)..r, p i z) (p i u) u := by
      apply intervalIntegral.integral_hasDerivAt_right
      · exact ContinuousOn.intervalIntegrable_of_Icc hu.1.le
          ((h.1 i).mono (Icc_subset_Icc_right hu.2.le))
      · exact ((h.1 i).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu
      · exact (h.1 i).continuousAt (Icc_mem_nhds hu.1 hu.2)
    apply ((ih.2 u hu).add (hd.const_mul (-4)).exp).congr_deriv
    rw [force_succ]
    unfold weight
    ring

private theorem force_bounds (h : Increments p T) (n : ℕ) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 s) :
    2 * exp (-h.coef*s) * model p n t ^ 2 - 6 * model p n t ≤ force p n t ∧
    force p n t ≤ 2 * exp (h.coef*s) * model p n t ^ 2 + 4 * model p n t := by
  induction n with
  | zero => simp [model, force]
  | succ i ih =>
    have hu : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hs.2⟩
    have hw := weight_pos p i t
    have hm := model_nonneg p i t
    have hl : exp (-h.coef*s) * model p i t - 1 ≤ p i t :=
      (sub_le_sub (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr h.coef_pos.le))) hm)
        le_rfl).trans (h.bounds i hu).1
    have hr : p i t ≤ exp (h.coef*s) * model p i t + 1 :=
      (h.bounds i hu).2.trans (add_le_add (mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 h.coef_pos.le)) hm) le_rfl)
    have hsq : exp (-h.coef*s) * weight p i t ^ 2 ≤ weight p i t := by
      apply (mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.coef_pos.le) hs.1))).trans
      rw [sq]
      exact mul_le_of_le_one_left hw.le (h.weight_le i hu)
    have hsqp : 0 ≤ exp (h.coef*s) * weight p i t ^ 2 := by positivity
    rw [model_succ, force_succ]
    constructor
    · linarith only [ih.1, mul_le_mul_of_nonneg_right hl hw.le, hsq]
    · linarith only [ih.2, mul_le_mul_of_nonneg_right hr hw.le, hsqp]

/-- Apply the mean value theorem to the reciprocal. Multiplication by the terminal
weight sum absorbs the linear errors by monotonicity in time. -/
private theorem reciprocal (h : Increments p T) {n : ℕ} (hn : 0 < n)
    (hs : 0 < s) (hst : s ≤ T) :
    (2 * exp (-h.coef*s) * s + (n:ℝ)⁻¹) * model p n s ≤ 1 + 6*s ∧
    1 - 4*s ≤ (2 * exp (h.coef*s) * s + (n:ℝ)⁻¹) * model p n s := by
  have hreg := h.model_regular n
  have hc : ContinuousOn (fun u => (model p n u)⁻¹) (Icc 0 s) :=
    (hreg.1.mono (Icc_subset_Icc_right hst)).inv₀ fun u _ => (model_pos p hn u).ne'
  have hd (u : ℝ) (hu : u ∈ Ioo 0 s) :
      HasDerivAt (fun r => (model p n r)⁻¹) (force p n u / model p n u ^ 2) u := by
    have hi := (hreg.2 u ⟨hu.1, hu.2.trans_le hst⟩).inv (model_pos p hn u).ne'
    rw [neg_neg] at hi
    exact hi
  obtain ⟨u, hu, hmean⟩ := exists_hasDerivAt_eq_slope _ _ hs hc hd
  rw [sub_zero, model_time_zero] at hmean
  have ha : model p n s ≤ model p n u :=
    h.model_anti n ⟨hu.1.le, hu.2.le.trans hst⟩ ⟨hs.le, hst⟩ hu.2.le
  have hu₀ := model_pos p hn u
  have hs₀ := model_pos p hn s
  have hf := h.force_bounds n ⟨hs.le, hst⟩ ⟨hu.1.le, hu.2.le⟩
  have haux := mul_le_mul_of_nonneg_left ha hu₀.le
  have hl : 2 * exp (-h.coef*s) * model p n s - 6 ≤
      force p n u / model p n u ^ 2 * model p n s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hu₀)]
    linarith only [mul_le_mul_of_nonneg_right hf.1 hs₀.le, haux]
  have hr : force p n u / model p n u ^ 2 * model p n s ≤
      2 * exp (h.coef*s) * model p n s + 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hu₀)]
    linarith only [mul_le_mul_of_nonneg_right hf.2 hs₀.le, haux]
  have he : force p n u / model p n u ^ 2 * model p n s * s =
      1 - (n:ℝ)⁻¹ * model p n s := by
    rw [hmean, mul_right_comm, div_mul_cancel₀ _ hs.ne', sub_mul, inv_mul_cancel₀ hs₀.ne']
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_right hl hs.le]
  · linarith only [he, mul_le_mul_of_nonneg_right hr hs.le]

private def total (p : ℕ → ℝ → ℝ) (s : ℝ) : ℝ := ⨆ n, model p n s

private theorem model_bdd (h : Increments p T) (hs : 0 < s) (hst : s ≤ T) :
    BddAbove (range (fun n => model p n s)) := by
  refine ⟨(1+6*s) / (2 * exp (-h.coef*s) * s), ?_⟩
  rintro _ ⟨n, rfl⟩
  apply (le_div_iff₀ (by positivity)).mpr
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [model, Finset.range_zero, Finset.sum_empty, zero_mul]
    positivity
  · have hnn := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)) (model_nonneg p n s)
    linarith only [(h.reciprocal hn hs hst).1, hnn]

private theorem model_limit (h : Increments p T) (hs : 0 < s) (hst : s ≤ T) :
    Tendsto (fun n => model p n s) atTop (𝓝 (total p s)) :=
  tendsto_atTop_ciSup (model_mono p s) (h.model_bdd hs hst)

private theorem model_le (h : Increments p T) (n : ℕ) (hs : 0 < s) (hst : s ≤ T) :
    model p n s ≤ total p s := le_ciSup (h.model_bdd hs hst) n

private theorem total_bounds (h : Increments p T) (hs : 0 < s) (hst : s ≤ T) :
    2 * exp (-h.coef*s) * s * total p s ≤ 1 + 6*s ∧
    1 - 4*s ≤ 2 * exp (h.coef*s) * s * total p s := by
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl (a : ℝ) : Tendsto (fun n : ℕ => (a + (n:ℝ)⁻¹) * model p n s) atTop
      (𝓝 (a * total p s)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := a)).add hi).mul (h.model_limit hs hst)
  constructor
  · apply le_of_tendsto (hl (2 * exp (-h.coef*s) * s))
    filter_upwards [eventually_gt_atTop 0] with n hn using (h.reciprocal hn hs hst).1
  · apply ge_of_tendsto (hl (2 * exp (h.coef*s) * s))
    filter_upwards [eventually_gt_atTop 0] with n hn using (h.reciprocal hn hs hst).2

private theorem p_bdd (h : Increments p T) (hs : 0 < s) (hst : s ≤ T) :
    BddAbove (range (fun n => p n s)) := by
  refine ⟨exp (h.coef*s) * total p s + 1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (h.bounds n ⟨hs.le, hst⟩).2.trans
    (add_le_add (mul_le_mul_of_nonneg_left (h.model_le n hs hst) (exp_pos _).le) le_rfl)

private theorem peak_bounds (h : Increments p T) (hs : 0 < s) (hst : s ≤ T) :
    exp (-h.coef*s) * total p s - 1 ≤ peak p s ∧
    peak p s ≤ exp (h.coef*s) * total p s + 1 := by
  constructor
  · apply le_of_tendsto (((h.model_limit hs hst).const_mul (exp (-h.coef*s))).sub
      (tendsto_const_nhds (x := (1:ℝ))))
    exact Eventually.of_forall fun n => (h.bounds n ⟨hs.le, hst⟩).1.trans
      (le_ciSup (h.p_bdd hs hst) n)
  · exact ciSup_le fun n => (h.bounds n ⟨hs.le, hst⟩).2.trans
      (add_le_add (mul_le_mul_of_nonneg_left (h.model_le n hs hst) (exp_pos _).le) le_rfl)

private theorem total_half (h : Increments p T) (ht : 0 < T) :
    Tendsto (fun s => s * total p s) (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
  have hl : Tendsto (fun s : ℝ => (1-4*s) / (2 * exp (h.coef*s)))
      (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
    have hc : Continuous (fun s : ℝ => (1-4*s) / (2 * exp (h.coef*s))) := by
      fun_prop (disch := intro; positivity)
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
  have hr : Tendsto (fun s : ℝ => (1+6*s) / (2 * exp (-h.coef*s)))
      (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
    have hc : Continuous (fun s : ℝ => (1+6*s) / (2 * exp (-h.coef*s))) := by
      fun_prop (disch := intro; positivity)
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    rw [div_le_iff₀ (by positivity)]
    linarith only [(h.total_bounds hs.1 hs.2).2]
  · filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    rw [le_div_iff₀ (by positivity)]
    linarith only [(h.total_bounds hs.1 hs.2).1]

/-- The strain has the universal coefficient one half on approach to zero. -/
theorem half (h : Increments p T) (ht : 0 < T) :
    Tendsto (fun s => s * peak p s) (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
  have h₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun s => exp (-h.coef*s) * (s * total p s) - s)
      (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
    simpa using (((h₀.const_mul (-h.coef)).rexp.mul (h.total_half ht)).sub h₀)
  have hr : Tendsto (fun s => exp (h.coef*s) * (s * total p s) + s)
      (𝓝[>] 0) (𝓝 (1/2:ℝ)) := by
    simpa using (((h₀.const_mul h.coef).rexp.mul (h.total_half ht)).add h₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    linarith only [mul_le_mul_of_nonneg_left (h.peak_bounds hs.1 hs.2).1 hs.1.le]
  · filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    linarith only [mul_le_mul_of_nonneg_left (h.peak_bounds hs.1 hs.2).2 hs.1.le]

private theorem tail (h : Increments p T) {a : ℝ} (ha : 0 < a)
    (hs : s ∈ Icc a T) {n m : ℕ} (hnm : n ≤ m) :
    p m s - p n s ≤ exp (h.coef*T) * (model p m a - model p n a) +
      ((1/2:ℝ)^n - (1/2:ℝ)^m) := by
  have hs' : s ∈ Icc 0 T := ⟨ha.le.trans hs.1, hs.2⟩
  have ha' : a ∈ Icc 0 T := ⟨ha.le, hs.1.trans hs.2⟩
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ i _ ih =>
    have hw : exp (h.coef*s) * weight p i s ≤ exp (h.coef*T) * weight p i a :=
      mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 h.coef_pos.le))
        (h.weight_anti i ha' hs' hs.1) (weight_pos p i s).le (exp_pos _).le
    have hu := (h.step i hs').2.2
    rw [model_succ, pow_succ]
    rw [pow_succ] at hu
    linarith only [hw, hu, ih]

private theorem distance (h : Increments p T) {a : ℝ} (ha : 0 < a)
    (hs : s ∈ Icc a T) (n : ℕ) :
    dist (peak p s) (p n s) ≤
      exp (h.coef*T) * (total p a - model p n a) + (1/2:ℝ)^n := by
  have hat := hs.1.trans hs.2
  have hs₀ := ha.trans_le hs.1
  have hpn : p n s ≤ peak p s := le_ciSup (h.p_bdd hs₀ hs.2) n
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpn)]
  refine sub_le_iff_le_add.mpr (ciSup_le fun m => ?_)
  have hp (i : ℕ) : 0 ≤ (1/2:ℝ)^i := by positivity
  have hm (i : ℕ) := mul_le_mul_of_nonneg_left (h.model_le i ha hat) (exp_pos (h.coef*T)).le
  rcases le_total n m with hnm | hmn
  · linarith only [h.tail ha hs hnm, hm m, hp m]
  · have hmp : p m s ≤ p n s := h.pmono ⟨hs₀.le, hs.2⟩ hmn
    linarith only [hmp, hm n, hp n]

/-- Away from zero the weights at the left endpoint dominate all strain tails. -/
theorem uniform (h : Increments p T) (ht : 0 < T) {a : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn p (peak p) atTop (Icc a T) := by
  let b := min a T
  have hb : 0 < b := lt_min ha ht
  have hm := h.model_limit hb (min_le_right a T)
  have hp : Tendsto (fun i : ℕ => (1/2:ℝ)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Tendsto (fun n => exp (h.coef*T) * (total p b - model p n b) + (1/2:ℝ)^n)
      atTop (𝓝 0) := by
    simpa using ((((tendsto_const_nhds (x := total p b)).sub hm).const_mul
      (exp (h.coef*T))).add hp)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
  intro s hs
  exact (h.distance hb ⟨(min_le_left a T).trans hs.1, hs.2⟩ n).trans_lt hn

end LogEuler.Plane.Rough.Increments
