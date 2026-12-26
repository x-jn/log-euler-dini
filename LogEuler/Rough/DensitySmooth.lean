/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Sob
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Compact smoothing of a Sobolev-Cauchy family

Use a probability density with shrinking support in the actual planar norm.
All jets of rapid inputs commute with mollification. Contraction in L¹ and
pointwise convergence to the input imply strong convergence, without any
uniform weighted bounds on the successive approximants. The argument also
works on the diagonal of approximants varying with the mollifier.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough
namespace Density

variable {a b : ℝ} {f g : Field} {u : ℕ → Field}

/-- A compactly supported probability kernel for the planar maximum norm. -/
def radius (n : ℕ) := (1:ℝ) / ((n:ℝ)+1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_small : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def bump (n : ℕ) : ContDiffBump (0 : Point) :=
  ⟨radius n/2, radius n, half_pos (radius_pos n), half_lt_self (radius_pos n)⟩

def kernel (n : ℕ) : Field := (bump n).normed volume

theorem kernel_pos (n : ℕ) (x : Point) : 0 ≤ kernel n x := (bump n).nonneg_normed x

theorem kernel_cont (n : ℕ) : Continuous (kernel n) := (bump n).continuous_normed

theorem kernel_diff (n : ℕ) : ContDiff ℝ ∞ (kernel n) := (bump n).contDiff_normed

theorem kernel_int (n : ℕ) : Integrable (kernel n) := (bump n).integrable_normed

theorem kernel_mass (n : ℕ) : (∫ x, kernel n x) = 1 := (bump n).integral_normed

theorem kernel_cpt (n : ℕ) : HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed

theorem kernel_rad {n : ℕ} {y : Point} (hy : kernel n y ≠ 0) : ‖y‖ < radius n := by
  change y ∈ Function.support ((bump n).normed volume) at hy
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at hy
  exact hy

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : Point → E}

/-- We retain the same kernel at every derivative order. -/
def smooth (n : ℕ) (F : Point → E) (x : Point) : E :=
  ∫ y, kernel n y • F (x-y)

theorem integrable_section (n : ℕ) (h : Continuous F) (x : Point) :
    Integrable (fun y => kernel n y • F (x-y)) :=
  ((kernel_cont n).smul (h.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    ((kernel_cpt n).smul_right (f' := fun y => F (x-y)))

theorem smooth_sub (n : ℕ) (h : Continuous F) (k : Continuous G) :
    smooth n (F-G) = smooth n F - smooth n G := by
  funext x
  simp only [smooth, Pi.sub_apply, smul_sub,
    integral_sub (integrable_section n h x) (integrable_section n k x)]

theorem smooth_eq_swap (n : ℕ) (F : Point → E) (x : Point) :
    smooth n F x = ∫ z, kernel n (x-z) • F z := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure Point) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [← integral_sub_left_eq_self (fun z => kernel n (x-z) • F z) volume x]
  simp only [sub_sub_cancel, smooth]

theorem smooth_cap (n : ℕ) (F : Point → E) (x : Point)
    (h : ∀ y : Point, ‖y‖ < radius n → ‖F (x-y)‖ ≤ b) : ‖smooth n F x‖ ≤ b := by
  refine (norm_integral_le_of_norm_le ((kernel_int n).mul_const b) ?_).trans_eq ?_
  · filter_upwards with y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_pos n y)]
    by_cases hy : kernel n y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (h y (kernel_rad hy)) (kernel_pos _ _)
  · rw [integral_mul_const, kernel_mass, one_mul]

theorem smooth_increment (n : ℕ) (h : Continuous F) (x z : Point)
    (hd : ∀ y : Point, ‖F (x-y) - F (z-y)‖ ≤ b) :
    ‖smooth n F x - smooth n F z‖ ≤ b := by
  unfold smooth
  rw [← integral_sub (integrable_section n h x) (integrable_section n h z)]
  refine (norm_integral_le_of_norm_le ((kernel_int n).mul_const b) ?_).trans_eq ?_
  · filter_upwards with y
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_pos n y)]
    exact mul_le_mul_of_nonneg_left (hd y) (kernel_pos _ _)
  · rw [integral_mul_const, kernel_mass, one_mul]

variable [CompleteSpace E]

theorem smooth_error (n : ℕ) (h : Continuous F) (x : Point)
    (hd : ∀ y : Point, ‖y‖ < radius n → ‖F (x-y) - F x‖ ≤ b) :
    ‖smooth n F x - F x‖ ≤ b := by
  have hc : smooth n (fun _ => F x) x = F x := (bump n).integral_normed_smul volume (F x)
  have he := smooth_cap n (F - fun _ => F x) x hd
  rw [smooth_sub n h continuous_const, Pi.sub_apply, hc] at he
  exact he

theorem smooth_tendsto (h : Continuous F) (x : Point) :
    Tendsto (fun n => smooth n F x) atTop (𝓝 (F x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := x)) (ε/2) (half_pos hε)
  filter_upwards [radius_small.eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_eq_norm]
  refine (smooth_error n h x (b := ε/2) ?_).trans_lt (half_lt_self hε)
  intro y hy
  rw [← dist_eq_norm]
  exact (hd (by simpa [dist_eq_norm] using hy.trans hn : dist (x-y) x < δ)).le

local instance : Measure.IsAddRightInvariant (volume : Measure Point) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

omit [CompleteSpace E] in
theorem smooth_l1 (n : ℕ) (h : Continuous F) (hi : Integrable F) :
    Integrable (smooth n F) ∧ (∫ x, ‖smooth n F x‖) ≤ ∫ x, ‖F x‖ := by
  let K (x y : Point) := kernel n y • F (x-y)
  have he (y : Point) : (∫ x, ‖K x y‖) = kernel n y * ∫ x, ‖F x‖ := by
    simp only [K, norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_pos n y), integral_const_mul]
    rw [integral_sub_right_eq_self (fun x => ‖F x‖) y]
  have hi' : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry K) :=
      ((kernel_cont n).comp continuous_snd).smul (h.comp (continuous_fst.sub continuous_snd))
    refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun y => (hi.comp_sub_right y).smul (kernel n y), ?_⟩
    simp only [Function.uncurry_apply_pair, he]
    exact (kernel_int n).mul_const _
  have hs : Integrable (smooth n F) := hi'.integral_prod_left
  refine ⟨hs, (integral_mono hs.norm hi'.norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm (K x))).trans_eq ?_⟩
  have hi'' : Integrable (Function.uncurry fun x y => ‖K x y‖) (volume.prod volume) := hi'.norm
  simp only [Function.uncurry_apply_pair, integral_integral_swap hi'', he, integral_mul_const,
    kernel_mass, one_mul]

/-- An L¹ contraction converging pointwise to its input converges in norm.
The nonnegative defect is dominated by twice the fixed input norm. -/
theorem smooth_l1_limit (h : Continuous F) (hi : Integrable F) :
    Tendsto (fun n => ∫ x, ‖smooth n F x - F x‖) atTop (𝓝 0) := by
  let D (n : ℕ) (x : Point) := ‖F x‖ - ‖smooth n F x‖ + ‖smooth n F x - F x‖
  have hi' (n : ℕ) := smooth_l1 n h hi
  have hd (n : ℕ) : Integrable (D n) :=
    (hi.norm.sub (hi' n).1.norm).add (((hi' n).1.sub hi).norm)
  have ht : Tendsto (fun n => ∫ x, D n x) atTop (𝓝 (∫ _ : Point, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * ‖F x‖)
      (fun n => (hd n).aestronglyMeasurable) (hi.norm.const_mul 2) ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_le]
      have hu := norm_sub_le (smooth n F x) (F x)
      have hl := norm_sub_norm_le (smooth n F x) (F x)
      unfold D
      constructor <;> linarith [norm_nonneg (F x)]
    · filter_upwards with x
      have hx := smooth_tendsto h x
      simpa only [D, sub_self, norm_zero, add_zero] using
        ((tendsto_const_nhds (x := ‖F x‖)).sub hx.norm).add
          (hx.sub (tendsto_const_nhds (x := F x))).norm
  rw [integral_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun _ => norm_nonneg _)
    (Eventually.of_forall fun n => ?_) ht
  unfold D
  rw [integral_add (hi.norm.sub' (hi' n).1.norm) ((hi' n).1.sub' hi).norm,
    integral_sub hi.norm (hi' n).1.norm]
  exact le_add_of_nonneg_left (sub_nonneg.mpr (hi' n).2)

end Smooth

/-- Derivatives pass through the integral with no cost in the kernel scale. -/
theorem smooth_hasDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} (n : ℕ) (h : ContDiff ℝ 1 F)
    (hb : ∀ x, ‖fderiv ℝ F x‖ ≤ b) (x : Point) :
    HasFDerivAt (smooth n F) (smooth n (fderiv ℝ F) x) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y => kernel n y • F (z-y))
    (F' := fun z y => kernel n y • fderiv ℝ F (z-y))
    (s := univ) (bound := fun y => kernel n y * b) univ_mem
    (Eventually.of_forall fun z => (integrable_section n h.continuous z).aestronglyMeasurable)
    (integrable_section n h.continuous x)
    (integrable_section n (h.continuous_fderiv one_ne_zero) x).aestronglyMeasurable
    ?_ ((kernel_int n).mul_const b) ?_
  · filter_upwards with y z _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kernel_pos _ _)]
    exact mul_le_mul_of_nonneg_left (hb _) (kernel_pos _ _)
  · filter_upwards with y z _
    exact ((hasFDerivAt_comp_sub y).mpr (h.differentiable_one (z-y)).hasFDerivAt).const_smul _

private theorem jet_deriv (n : ℕ) (h : Rapid f) (i : ℕ) (x : Point) :
    HasFDerivAt (smooth n (iteratedFDeriv ℝ i f))
      (smooth n (fderiv ℝ (iteratedFDeriv ℝ i f)) x) x := by
  obtain ⟨B, hB⟩ := h.2 0 (i+1)
  refine smooth_hasDeriv (b := B) n (h.1.iteratedFDeriv_right (by simp)) (fun z => ?_) x
  simpa only [norm_fderiv_iteratedFDeriv, pow_zero, one_mul] using hB z

private theorem map_smooth {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (e : E ≃ₗᵢ[ℝ] H) (n : ℕ) (F : Point → E) :
    e ∘ smooth n F = smooth n (e ∘ F) := by
  funext x
  have he := e.toContinuousLinearEquiv.integral_comp_comm (μ := volume)
    (fun y => kernel n y • F (x-y))
  simp only [map_smul] at he
  exact he.symm

theorem smooth_jet (n : ℕ) (h : Rapid f) (i : ℕ) :
    iteratedFDeriv ℝ i (smooth n f) = smooth n (iteratedFDeriv ℝ i f) := by
  induction i with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, map_smooth]
  | succ i ih =>
    have hd : fderiv ℝ (smooth n (iteratedFDeriv ℝ i f)) =
        smooth n (fderiv ℝ (iteratedFDeriv ℝ i f)) := funext fun x => (jet_deriv n h i x).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, ih, hd]
    exact map_smooth (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => Point) ℝ).symm n
      (fderiv ℝ (iteratedFDeriv ℝ i f))

theorem smooth_contDiff (n : ℕ) (h : Rapid f) : ContDiff ℝ ∞ (smooth n f) := by
  refine contDiff_of_differentiable_iteratedFDeriv (fun i _ => ?_)
  rw [smooth_jet n h]
  exact fun x => (jet_deriv n h i x).differentiableAt

theorem smooth_rapid (n : ℕ) (h : Rapid f) : Rapid (smooth n f) := by
  refine ⟨smooth_contDiff n h, fun m i => ?_⟩
  obtain ⟨B, hB⟩ := h.2 m i
  refine ⟨(1+radius n)^m * B, fun x => ?_⟩
  rw [smooth_jet n h, mul_comm]
  have hx : 0 < (1+‖x‖)^m := by positivity
  apply (le_div_iff₀ hx).mp
  refine smooth_cap n _ _ (fun y hy => ?_)
  rw [le_div_iff₀ hx, mul_comm]
  have hr := radius_pos n
  have hxy : 1 + ‖x‖ ≤ (1+radius n) * (1+‖x-y‖) := by
    nlinarith [norm_sub_norm_le x y, norm_nonneg (x-y)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxy m)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB (x-y)) (by positivity)

theorem smooth_sob (n : ℕ) (h : Rapid f) (hb : SobBound f b) :
    SobBound (smooth n f) b := by
  intro i hi
  obtain ⟨fi, fb⟩ := hb i hi
  obtain ⟨hs, hs'⟩ := smooth_l1 n (h.1.continuous_iteratedFDeriv (m := i) (by simp)) fi
  rw [smooth_jet n h]
  exact ⟨hs, hs'.trans fb⟩

private theorem sob_exact (h : Rapid f) : ∃ b, SobBound f b :=
  ⟨_, sobBound_of_rapid h (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem smooth_sob_limit (h : Rapid f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, SobBound (smooth n f - f) ε := by
  obtain ⟨b, hb⟩ := sob_exact h
  have hi (i : ℕ) (hi : i ≤ 2) : ∀ᶠ n in atTop,
      (∫ x, ‖iteratedFDeriv ℝ i (smooth n f - f) x‖) ≤ ε := by
    have ht := smooth_l1_limit (h.1.continuous_iteratedFDeriv (m := i) (by simp)) (hb i hi).1
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    rw [iteratedFDeriv_sub ((smooth_contDiff n h).of_le (by simp)) (h.1.of_le (by simp)),
      smooth_jet n h]
    exact hn.le
  filter_upwards [hi 0 (by decide), hi 1 (by decide), hi 2 le_rfl] with n h₀ h₁ h₂ i hi'
  refine ⟨((smooth_sob n h hb).sub hb (smooth_rapid n h) h i hi').1, ?_⟩
  interval_cases i <;> assumption

/-- Uniform control of the jets follows along the diagonal, even when
the original approximants have no common higher derivative bound. -/
theorem smooth_approx (hu : ApproxSob f u) : ApproxSob f (fun n => smooth n (u n)) := by
  let w (n : ℕ) := smooth n (u n) - u n
  have hw : ApproxSob 0 w := by
    refine (approxSob_zero_iff (fun n => (smooth_rapid n (hu.1 n)).sub (hu.1 n))).mpr ?_
    intro ε hε
    have hδ : 0 < ε/3 := by positivity
    obtain ⟨N,hN⟩ := hu.2.2 (ε/3) hδ
    filter_upwards [eventually_ge_atTop N, smooth_sob_limit (hu.1 N) _ hδ] with n hn h₁
    have h₂ := hN n hn N le_rfl
    have hR := (hu.1 n).sub (hu.1 N)
    have h₃ := (smooth_sob n hR h₂).sub h₂ (smooth_rapid n hR) hR
    have h₄ := h₃.add h₁ ((smooth_rapid n hR).sub hR) ((smooth_rapid n (hu.1 N)).sub (hu.1 N))
    rw [smooth_sub n (hu.1 n).1.continuous (hu.1 N).1.continuous,
      show (smooth n (u n) - smooth n (u N) - (u n - u N)) +
        (smooth n (u N) - u N) = smooth n (u n) - u n by abel] at h₄
    exact h₄.mono (by linarith)
  have he : w + u = fun n => smooth n (u n) := by
    funext n
    simp only [Pi.add_apply, w, sub_add_cancel]
  simpa only [zero_add, he] using hw.add hu

end Density
end LogEuler.Plane.Rough
