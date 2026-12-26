/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Core
public import LogEuler.Zoom.One
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The planar Euler velocity, compression at a vacant center and decay at infinity. -/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

variable {f : Field} {v : Point → Point}

/-- Absolutely convergent Euler convolution, with the scalar as a function of
the integration variable. The convention at zero agrees with the heat law. -/
theorem kernel_conv (hf : Rapid f) (hv : Velocity (doublePower 0) f v) (x : Point) :
    Integrable (fun z => f z • K (x-z)) ∧ v x = ∫ z, f z • K (x-z) := by
  have hk : heatKernel (volume.restrict (Ioi 0)) = K :=
    funext fun z => (Euler.kernel_formula z).2
  have hi := (Euler.convolution_integrable hf x).2
  have he := (hv.heat_law hf euler_law x).2.trans (Euler.convolution hf x)
  rw [hk] at hi he
  let G (z : Point) := f (x-z) • K z
  have hj : Integrable (fun z => G (x-z)) ∧ v x = ∫ z, G (x-z) := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hi he ⊢
    exact ⟨hi.comp_sub_left x, he.trans (integral_sub_left_eq_self G _ x).symm⟩
  simpa only [G, sub_sub_cancel] using hj

private theorem norm_sq_le_sq (z : Point) : ‖z‖ ^ 2 ≤ sq z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

private theorem sq_positive {z : Point} (h : 0 < ‖z‖) : 0 < sq z :=
  (sq_pos_of_pos h).trans_le (norm_sq_le_sq z)

private theorem off_origin (hf : Shell f) {z : Point} (hz : z ∈ tsupport f) :
    0 < sq z := by
  obtain ⟨r, hr, h⟩ := hf.2.2.2
  have hsub : tsupport f ⊆ {z | r ≤ ‖z‖} :=
    closure_minimal (fun z hne => le_of_not_gt fun ht => hne (h z ht.le))
      (isClosed_le continuous_const continuous_norm)
  exact sq_positive (hr.trans_le (hsub hz))

private theorem horizontal_kernel {z : Point} (hz : 0 < sq z) :
    HasLineDerivAt ℝ (fun y => (K (0-y)).1) (H z) z (1,0) := by
  have hd : HasDerivAt (fun t : ℝ => 2 * π * ((z.1 + t)^2 + z.2^2))
      (2 * π * (2 * z.1)) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_add z.1).pow 2).add_const
      (z.2^2)).const_mul (2*π)
  have hm : 2 * π * ((z.1 + 0)^2 + z.2^2) ≠ 0 := by
    rw [add_zero]
    exact (mul_pos (by positivity) hz).ne'
  have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hd hm).mul_const (-z.2)
  unfold HasLineDerivAt
  convert h using 1
  · funext t
    simp [K, sq, smul_eq_mul]
    left
    ring
  · unfold H sq
    simp only [add_zero, zero_mul, one_mul, zero_sub]
    field_simp

/-- The moment is an absolutely convergent integral. The Euler kernel is
differentiated only on the topological support of the scalar, away from zero. -/
theorem kernel_rate (hf : Shell f) (hv : Velocity (doublePower 0) f v) :
    Integrable (fun z => f z * H z) ∧ rate v = moment f := by
  have hprod : Continuous (fun z => f z * H z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport f
    · have h := off_origin hf hz
      apply hf.1.1.continuous.continuousAt.mul
      unfold H
      refine ContinuousAt.div ?_ ?_ (by positivity : π * (sq z)^2 ≠ 0)
      · fun_prop
      · unfold sq
        fun_prop
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with x hx
      change f x = 0 at hx
      exact (congrArg (· * H x) hx).trans (zero_mul _)
  have hi : Integrable (fun z => f z * H z) :=
    hprod.integrable_of_hasCompactSupport (hf.2.2.1.mul_right (f' := H))
  have hu := Zoom.velocity_direction hv hf.1 (SymbolBound.doublePower_bound le_rfl) (1,0)
  obtain ⟨hd, he⟩ := kernel_conv (Zoom.rapid_direction hf.1 (1,0)) hu 0
  let g := fun z => (K (0-z)).1
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  have he' : (fderiv ℝ v 0 (1,0)).1 = ∫ z, fderiv ℝ f z (1,0) * g z :=
    (congrArg L he).trans (L.integral_comp_comm hd).symm
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  refine ⟨hi, ?_⟩
  rw [rate, he']
  symm
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (f := f) (f' := fun z => fderiv ℝ f z (1,0)) (g := g) (g' := H) (v := (1,0))
    (B := ContinuousLinearMap.mul ℝ ℝ) hd.fst hi (kernel_conv hf.1 hv 0).1.fst
    (fun z _ => (hf.1.1.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt _)
    (fun _ hz => horizontal_kernel (off_origin hf hz))

/-- Coarse size estimate for the kernel in the coordinate maximum norm. -/
theorem K_far {r : ℝ} (hr : 0 < r) {z : Point} (hz : r ≤ ‖z‖) :
    ‖K z‖ ≤ 1 / r := by
  have hs := sq_positive (hr.trans_le hz)
  have he : ‖(z.2, -z.1)‖ = ‖z‖ := by simp [Prod.norm_def, max_comm]
  rw [K, norm_smul, Real.norm_of_nonneg (by positivity), he, one_div, ← div_eq_inv_mul,
    div_le_div_iff₀ (by positivity) hr, one_mul]
  refine (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans ?_
  rw [← pow_two]
  exact (norm_sq_le_sq z).trans (le_mul_of_one_le_left hs.le (by linarith [Real.two_le_pi]))

/-- Decay outside the support, uniform in the direction of differentiation. -/
theorem decay_bound (hf : Rapid f) (hc : HasCompactSupport f)
    (hv : Velocity (doublePower 0) f v) {R d : ℝ}
    (hR : ∀ z ∈ tsupport f, ‖z‖ ≤ R) (hd : 0 < d) {x : Point} (hx : R + d ≤ ‖x‖) :
    ‖fderiv ℝ v x‖ ≤ (∫ z, ‖fderiv ℝ f z‖) / d := by
  have hi : Integrable (fun z => ‖fderiv ℝ f z‖) :=
    (hf.1.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport (hc.fderiv ℝ).norm
  have hn : 0 ≤ ∫ z, ‖fderiv ℝ f z‖ := integral_nonneg fun _ => norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hn hd.le) ?_
  intro u hu
  have hvu := Zoom.velocity_direction hv hf (SymbolBound.doublePower_bound le_rfl) u
  have he := (kernel_conv (Zoom.rapid_direction hf u) hvu x).2
  change fderiv ℝ v x u = _ at he
  rw [he]
  refine (norm_integral_le_of_norm_le (hi.mul_const (1/d))
    (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · by_cases hz : fderiv ℝ f z = 0
    · simp [hz]
    have hmem := tsupport_fderiv_subset ℝ (subset_tsupport (fderiv ℝ f) hz)
    have hdist : d ≤ ‖x-z‖ :=
      le_trans (by linarith [hR z hmem] : d ≤ ‖x‖ - ‖z‖) (norm_sub_norm_le x z)
    rw [norm_smul]
    exact mul_le_mul (((fderiv ℝ f z).le_opNorm u).trans_eq (by rw [hu, mul_one]))
      (K_far hd hdist) (norm_nonneg _) (norm_nonneg _)
  · rw [integral_mul_const, one_div, div_eq_mul_inv]

theorem decay (hf : Shell f) (hv : Velocity (doublePower 0) f v) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → ‖fderiv ℝ v x‖ ≤ ε := by
  intro ε he
  obtain ⟨R, hR⟩ := hf.2.2.1.isCompact.exists_bound_of_continuousOn continuousOn_id
  let A := ∫ z, ‖fderiv ℝ f z‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  let d := (A+1) / ε
  have hd : 0 < d := by unfold d; positivity
  refine ⟨max 1 (R+d), zero_lt_one.trans_le (le_max_left _ _), fun x hx => ?_⟩
  refine (decay_bound hf.1 hf.2.2.1 hv hR hd ((le_max_right _ _).trans hx)).trans ?_
  rw [div_le_iff₀ hd]
  change A ≤ ε * ((A+1) / ε)
  rw [mul_comm ε, div_mul_cancel₀ _ he.ne']
  exact le_add_of_nonneg_right zero_le_one

end LogEuler.Plane.Pulse
