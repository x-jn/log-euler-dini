/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Plancherel
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A uniform fourth Fourier moment on compact sets

All estimates use the maximum norm on the plane for support and operator
bounds. The frequency weights use the sum of the two coordinate squares.
-/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Zoom

variable {R H : ℝ} {g : Field}

private theorem outside_derivative (hs : ∀ x, R < ‖x‖ → g x = 0) :
    ∀ x, R < ‖x‖ → fderiv ℝ g x = 0 := by
  intro x hx
  have he : g =ᶠ[𝓝 x] Function.const Point (0:ℝ) :=
    (continuousAt_const.eventually_lt continuous_norm.continuousAt hx).mono
      (fun y hy => hs y hy)
  rw [he.fderiv_eq, fderiv_const]
  rfl

private theorem compact_integral_sq {E : Type} [NormedAddCommGroup E]
    {F : Point → E} {B : ℝ} (hr : 0 < R) (hi : Integrable (fun x => ‖F x‖^2))
    (hs : ∀ x, R < ‖x‖ → F x = 0) (hb : ∀ x, ‖F x‖ ≤ B) :
    (∫ x, ‖F x‖^2) ≤ 4*R^2*B^2 := by
  let D := Icc (-R) R ×ˢ Icc (-R) R
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hz (z : Point) (hz : z ∉ D) : ‖F z‖^2 = 0 := by
    have ho : R < ‖z‖ := by
      by_contra! h
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
      exact hz ⟨abs_le.mp h.1, abs_le.mp h.2⟩
    simp [hs z ho]
  have hc : IntegrableOn (fun _ : Point => B^2) D := integrableOn_const hD.measure_ne_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (setIntegral_mono_on hi.integrableOn hc hD.measurableSet
    (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (hb z) 2)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R)]
  ring

private theorem support_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} {B : ℝ} (hr : 0 < R) (hB : 0 ≤ B) (hf : Differentiable ℝ F)
    (hs : ∀ x, R < ‖x‖ → F x = 0) (hb : ∀ x, ‖fderiv ℝ F x‖ ≤ B) (x : Point) :
    ‖F x‖ ≤ B*(2*R+1) := by
  by_cases hx : R < ‖x‖
  · rw [hs x hx, norm_zero]
    positivity
  let y : Point := (R+1,0)
  have hy : ‖y‖ = R+1 := by
    simp only [y, Prod.norm_def, Real.norm_eq_abs, abs_zero,
      abs_of_pos (by positivity : 0 < R+1), max_eq_left (by positivity : 0 ≤ R+1)]
  have he := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) (fun z _ => hb z) (mem_univ y) (mem_univ x)
  rw [hs y (by linarith), sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left ((norm_sub_le x y).trans (by linarith)) hB)

/-- Evaluating the spatial differential at a fixed unit direction is
a linear contraction. The second derivative is taken before evaluation. -/
theorem direction_gradient_le (hg : Rapid g) {d : Point} (hd : ‖d‖ = 1) (x : Point) :
    ‖fderiv ℝ (fun y => fderiv ℝ g y d) x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  let A := ContinuousLinearMap.apply ℝ ℝ d
  have hA : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one ?_
    intro p hp
    exact (p.le_opNorm d).trans_eq (by rw [hp, hd, one_mul])
  have h := ((hg.1.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
  change ‖fderiv ℝ (A ∘ fderiv ℝ g) x‖ ≤ _
  rw [(A.hasFDerivAt.comp x h).fderiv]
  refine (A.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hA).trans_eq ?_)
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

private theorem direction_energy (hr : 0 < R) (hg : Rapid g) (hs : ∀ x, R < ‖x‖ → g x = 0)
    (hb : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ H) {d : Point} (hd : ‖d‖ = 1) :
    gradEnergy (doublePower 0) (fun x => fderiv ℝ g x d) ≤ (2*π)^2 * (4*R^2*H^2) := by
  have h := rapid_direction hg d
  have hz (x : Point) (hx : R < ‖x‖) : fderiv ℝ g x d = 0 := by
    rw [outside_derivative hs x hx]
    rfl
  refine (energy_control_rapid h).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact compact_integral_sq hr (gradient_norm_integrable h) (outside_derivative hz)
    (fun x => (direction_gradient_le hg hd x).trans (hb x))

/-- Summing the two first-derivative Plancherel identities controls the
fourth radial moment by the squared Hessian bound and support area. -/
theorem fourth_moment_bound (hr : 0 < R) (hg : Rapid g) (hs : ∀ x, R < ‖x‖ → g x = 0)
    (hb : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ H) :
    Integrable (fun k => (sq k)^2 * sq (transform g k)) ∧
    (∫ k, (sq k)^2 * sq (transform g k)) ≤ 8*(2*π)^2*R^2*H^2 := by
  let D := fun d : Point => fun x => fderiv ℝ g x d
  have hi (d : Point) := (gradient_plancherel (rapid_direction hg d)).1
  have he : (fun k => (sq k)^2 * sq (transform g k)) =
      fun k => sq k * sq (transform (D (1,0)) k) + sq k * sq (transform (D (0,1)) k) := by
    funext k
    unfold D
    rw [transform_direction hg, transform_direction hg]
    dsimp only [dot, sq]
    ring
  have h (d : Point) (hd : ‖d‖ = 1) :
      (∫ k, sq k * sq (transform (D d) k)) ≤ (2*π)^2 * (4*R^2*H^2) := by
    simpa only [gradEnergy, doublePower, Real.rpow_zero, one_pow, mul_one] using
      direction_energy hr hg hs hb hd
  rw [he]
  refine ⟨(hi (1,0)).add (hi (0,1)), ?_⟩
  rw [integral_add (hi (1,0)) (hi (0,1))]
  exact (add_le_add (h (1,0) (by simp [Prod.norm_def]))
    (h (0,1) (by simp [Prod.norm_def]))).trans_eq (by ring)

private theorem zeroth_moment_bound (hr : 0 < R) (hh : 0 < H)
    (hg : Rapid g) (hs : ∀ x, R < ‖x‖ → g x = 0) (hb : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ H) :
    (∫ k, sq (transform g k)) ≤ (2*π)^2 * (4*R^2*(H*(2*R+1)*(2*R+1))^2) := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.1.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have h1 (x : Point) : ‖fderiv ℝ g x‖ ≤ H*(2*R+1) := by
    refine support_bound hr hh.le hd (outside_derivative hs) (fun y => ?_) x
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hb y
  obtain ⟨hi, _, he⟩ := angular_plancherel hg
  have h2 := support_bound hr (by positivity : 0 ≤ H*(2*R+1))
    (hg.1.differentiable (by simp)) hs h1
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hi' : Integrable (fun x => ‖g x‖^2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hi
  simpa only [Real.norm_eq_abs, sq_abs] using compact_integral_sq hr hi' hs h2

/-- A single constant controls the zeroth and fourth absolute moments
without any further rate of decay for the individual Schwartz seminorms. -/
theorem uniform_fourier_moment (hr : 0 < R) (hh : 0 < H) :
    ∃ M : ℝ, 0 < M ∧ ∀ {g : Field}, Rapid g → (∀ x, R < ‖x‖ → g x = 0) →
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ H) →
      Integrable (fun k => (1+(sq k)^2) * sq (transform g k)) ∧
        (∫ k, (1+(sq k)^2) * sq (transform g k)) ≤ M := by
  refine ⟨(2*π)^2 * (4*R^2*(H*(2*R+1)*(2*R+1))^2) + 8*(2*π)^2*R^2*H^2,
    by positivity, ?_⟩
  intro g hg hs hb
  have h0 := (angular_plancherel hg).2.1
  obtain ⟨h4, he⟩ := fourth_moment_bound hr hg hs hb
  simp only [add_mul (1:ℝ) ((sq _)^2), one_mul]
  refine ⟨h0.add h4, ?_⟩
  rw [integral_add h0 h4]
  exact add_le_add (zeroth_moment_bound hr hh hg hs hb) he

end LogEuler.Plane.Zoom
