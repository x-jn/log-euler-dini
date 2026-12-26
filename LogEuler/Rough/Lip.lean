/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm
public import LogEuler.Rough.LipSlice
public import LogEuler.Rough.LipSpeed
public import LogEuler.Rough.LipWeight
public import LogEuler.Euler.Kernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Summation of heat-time bounds under a positive Laplace law

For heat times near the reciprocal frequency `1/q` the Laplace transform
at `q` bounds the whole contribution of that window. Overlaps cost nothing
because all majorants are nonnegative.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal
namespace LogEuler.Plane.Rough

variable {μ : Measure ℝ} {p b d : ℝ} {f : Field}

/-- Each heat time needs just one majorant. Clipping its norm by the
finite partial sums allows dominated convergence without choosing a
measurable index or assuming pointwise summability of the majorants. -/
private theorem sum_majorants {F : ℝ → Point} {G : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (hF : Integrable F μ) (hi : ∀ j, Integrable (G j) μ)
    (hn : ∀ j h, 0 ≤ G j h) (hs : Summable a)
    (hb : ∀ j, (∫ h, G j h ∂μ) ≤ a j)
    (hd : ∀ᵐ h ∂μ, ∃ j, ‖F h‖ ≤ G j h) :
    ‖∫ h, F h ∂μ‖ ≤ ∑' j, a j := by
  let S := fun (n : ℕ) h => ∑ j ∈ Finset.range n, G j h
  let H := fun n h => min ‖F h‖ (S n h)
  have hS (n : ℕ) : Integrable (S n) μ := integrable_finsetSum _ fun j _ => hi j
  have hH (n : ℕ) : Integrable (H n) μ := hF.norm.inf (hS n)
  have hlim : ∀ᵐ h ∂μ, Tendsto (fun n => H n h) atTop (𝓝 ‖F h‖) := by
    filter_upwards [hd] with h hh
    obtain ⟨j,hj⟩ := hh
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with n hn'
    exact (min_eq_left (hj.trans (Finset.single_le_sum
      (f := fun i => G i h) (fun i _ => hn i h) (Finset.mem_range.mpr hn')))).symm
  have hdom (n : ℕ) : ∀ᵐ h ∂μ, ‖H n h‖ ≤ ‖F h‖ := by
    filter_upwards with h
    have hnn : 0 ≤ H n h :=
      le_min (norm_nonneg _) (Finset.sum_nonneg fun j _ => hn j h)
    rw [Real.norm_of_nonneg hnn]
    exact min_le_left _ _
  have ht := tendsto_integral_of_dominated_convergence
    (fun h => ‖F h‖) (fun n => (hH n).aestronglyMeasurable) hF.norm hdom hlim
  refine (norm_integral_le_integral_norm F).trans
    (le_of_tendsto_of_tendsto ht hs.hasSum.tendsto_sum_nat ?_)
  filter_upwards with n
  refine (integral_mono (hH n) (hS n) (fun _ => min_le_right _ _)).trans ?_
  unfold S
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact Finset.sum_le_sum fun j _ => hb j

private def laplaceEnvelope (q a h : ℝ) : ℝ := (a * exp 1 * q) * exp (-(h*q))

private theorem laplaceEnvelope_nonneg {q a h : ℝ} (hq : 0 < q) (ha : 0 ≤ a) :
    0 ≤ laplaceEnvelope q a h := by unfold laplaceEnvelope; positivity

private theorem laplaceEnvelope_ge {q a h : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hh : h*q ≤ 1) :
    a * q ≤ laplaceEnvelope q a h := by
  calc
    _ ≤ a * q * exp (1 + -(h*q)) := le_mul_of_one_le_right (by positivity)
      (one_le_exp (by linarith))
    _ = _ := by unfold laplaceEnvelope; rw [exp_add]; ring

private theorem laplaceEnvelope_integral {q : ℝ} (hm : HeatLaw (doublePower p) μ)
    (hq : 0 < q) (a : ℝ) :
    Integrable (laplaceEnvelope q a) μ ∧ (∫ h, laplaceEnvelope q a h ∂μ) = a * exp 1 * doublePower p (√q) := by
  obtain ⟨hi,he⟩ := hm.2 q hq
  refine ⟨hi.const_mul _, ?_⟩
  unfold laplaceEnvelope
  rw [integral_const_mul,he]
  field_simp

/-- The first summand covers `4^(-j-1) < h ≤ 4^(-j)`, the second covers
`4^j ≤ h < 4^(j+1)`. Both are defined and nonnegative everywhere. -/
private def cover (f : Field) (b d : ℝ) (j : ℕ) (h : ℝ) : ℝ :=
  laplaceEnvelope (4^j) (408 * Zoom.osc f j * d) h +
  laplaceEnvelope ((4^(j+1))⁻¹) (4 * b * d * (1/4)^j) h

private theorem cover_nonneg (f : Field) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (j : ℕ) (h : ℝ) : 0 ≤ cover f b d j h := by
  have hw := Zoom.osc_nonneg f j
  exact add_nonneg (laplaceEnvelope_nonneg (by positivity) (by positivity))
    (laplaceEnvelope_nonneg (by positivity) (by positivity))

private theorem cover_slice (hf : Rapid f) (hb : ∀ z, |f z| ≤ b)
    (hl : (∫ z, |f z|) ≤ b) (x y : Point) {h : ℝ} (hh : 0 < h) :
    ∃ j, ‖sliceV f h x - sliceV f h y‖ ≤ cover f b ‖x-y‖ j h := by
  have hb' := (abs_nonneg _).trans (hb 0)
  rcases le_total h 1 with hs | hs
  · have ht : 1 ≤ 1 / h := (le_div_iff₀ hh).mpr (by simpa using hs)
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ht (show (1:ℝ) < 4 by norm_num)
    have hw := Zoom.osc_nonneg f j
    have ht' : h * 4^j ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hh).mp hj
    refine ⟨j, ?_⟩
    unfold cover
    refine le_add_of_le_of_nonneg ?_ (laplaceEnvelope_nonneg (by positivity) (by positivity))
    calc
      _ ≤ 102 * Zoom.osc f j * ‖x-y‖ / h := slice_osc hf.1.continuous hb hh ht' x y
      _ = (102 * Zoom.osc f j * ‖x-y‖) * (1 / h) := by ring
      _ ≤ (102 * Zoom.osc f j * ‖x-y‖) * 4^(j+1) :=
        mul_le_mul_of_nonneg_left hj'.le (by positivity)
      _ = 408 * Zoom.osc f j * ‖x-y‖ * 4^j := by rw [pow_succ]; ring
      _ ≤ _ := laplaceEnvelope_ge (by positivity) (by positivity) ht'
  · obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hs (show (1:ℝ) < 4 by norm_num)
    have hw := Zoom.osc_nonneg f j
    have ht' : h * (4^(j+1))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr hj'.le
    refine ⟨j, ?_⟩
    unfold cover
    refine le_add_of_nonneg_of_le (laplaceEnvelope_nonneg (by positivity) (by positivity)) ?_
    calc
      _ ≤ b * ‖x-y‖ / h^2 := slice_mass hf hl hh x y
      _ ≤ b * ‖x-y‖ / (4^j)^2 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by positivity) hj 2)
      _ = 4 * b * ‖x-y‖ * (1/4)^j * (4^(j+1))⁻¹ := by
        rw [div_pow,one_pow,pow_succ (4:ℝ) j]
        field_simp
      _ ≤ _ := laplaceEnvelope_ge (by positivity) (by positivity) ht'

private theorem cover_integral (hp : 0 ≤ p) (hu : p ≤ 1)
    (hm : HeatLaw (doublePower p) μ) (f : Field) (hb : 0 ≤ b) (hd : 0 ≤ d) (j : ℕ) :
    Integrable (cover f b d j) μ ∧ (∫ h, cover f b d j h ∂μ) ≤
      1632 * exp 1 * d * parts p f j + 4 * exp 1 * b * d * (1/4)^j := by
  obtain ⟨hi,he⟩ := laplaceEnvelope_integral hm (show (0:ℝ) < 4^j by positivity)
    (408 * Zoom.osc f j * d)
  obtain ⟨hi',he'⟩ := laplaceEnvelope_integral hm (show (0:ℝ) < (4^(j+1))⁻¹ by positivity)
    (4 * b * d * (1/4)^j)
  refine ⟨hi.add hi', ?_⟩
  unfold cover
  rw [integral_add hi hi',he,he']
  have hw := Zoom.osc_nonneg f j
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (dyadic_weight hp hu j) (by positivity)).trans_eq ?_
    unfold parts
    ring
  · refine (mul_le_mul_of_nonneg_left (dyadic_low hp (j+1)) (by positivity)).trans_eq ?_
    ring

private theorem double_increments {u : Point → Point} (hp : 0 ≤ p) (hu : p ≤ 1)
    [SFinite μ] (hm : HeatLaw (doublePower p) μ)
    (hf : Rapid f) (hv : Velocity (doublePower p) f u)
    (hb : ModBound p f b) (hl : (∫ x, |f x|) ≤ b) (x y : Point) :
    ‖u x - u y‖ ≤ 1640 * exp 1 * b * ‖x-y‖ := by
  have hb' := (abs_nonneg _).trans (hb.1 0)
  obtain ⟨hi,he⟩ := hv.heat_law hf hm x
  obtain ⟨hi',he'⟩ := hv.heat_law hf hm y
  rw [he,he',← integral_sub hi hi']
  have hH := cover_integral hp hu hm f hb' (norm_nonneg (x-y))
  have hs := hb.2.1.mul_left (1632 * exp 1 * ‖x-y‖)
  have ht := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num)
    (by norm_num)).mul_left (4 * exp 1 * b * ‖x-y‖)
  refine (sum_majorants (hi.sub hi') (fun j => (hH j).1)
    (cover_nonneg f hb' (norm_nonneg (x-y))) (hs.add ht) (fun j => (hH j).2) ?_).trans ?_
  · filter_upwards [hm.1] with h hh
    exact cover_slice hf hb.1 hl x y hh
  · rw [hs.tsum_add ht,tsum_mul_left,tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hb.2.2 (by positivity)) le_rfl).trans ?_
    linarith [show 0 ≤ exp 1 * b * ‖x-y‖ by positivity]

/-- The full-plane dyadic weighted Dini estimate, including Euler at `p = 0`.
The constant is uniform in the data and in the observation point. -/
theorem double_lip {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {u : Point → Point} {b : ℝ},
      Rapid f → Velocity (doublePower p) f u → ModBound p f b → (∫ x, |f x|) ≤ b →
      ∀ x, ‖u x‖ ≤ C*b ∧ ‖fderiv ℝ u x‖ ≤ C*b := by
  obtain ⟨C,hC,hv⟩ := double_speed hp hu
  have hm : ∃ μ : Measure ℝ, SFinite μ ∧ HeatLaw (doublePower p) μ := by
    rcases hp.eq_or_lt with h | h
    · subst p
      exact ⟨volume.restrict (Ioi 0), inferInstance, euler_law⟩
    · exact doublePower_law h hu
  obtain ⟨μ,hμ,hm⟩ := hm
  refine ⟨max C (1640 * exp 1), lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro f u b hf hu' hb hl x
  have hb' := (abs_nonneg _).trans (hb.1 0)
  refine ⟨(hv hf hu' hb.1 hl x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hb'), ?_⟩
  have hlip : LipschitzWith ⟨1640 * exp 1 * b, by positivity⟩ u := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm,dist_eq_norm]
    exact double_increments hp hu hm hf hu' hb hl y z
  exact (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hb')

end LogEuler.Plane.Rough
