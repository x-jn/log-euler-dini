/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.FarVelocityDifference
public import LogEuler.Higher.Velocity
public import LogEuler.Zoom.SpeedMoment

/-! Estimates for the velocity at positive distance from the active scalar.
Repeated increments carry a single derivative bound through both integrals.
No estimates at other derivative orders enter the constant. -/
@[expose] public section
noncomputable section
open MeasureTheory Metric
open scoped ContDiff
namespace LogEuler.Plane.Rough.Far

variable {n j : ℕ} {m : ℝ → ℝ} {μ : Measure ℝ} {f : Field} {u : Point → Point}
  {x : Point} {h C : ℝ}

private theorem translated (hp : ContDiff ℝ ∞ (Higher.profile n h))
    (hb : ∀ z : Point, 1 ≤ ‖z‖ →
      ‖iteratedFDeriv ℝ j (Higher.profile n h) z‖ ≤ C * Zoom.speedWeight h)
    (hsep : ∀ y, f y ≠ 0 → 2 ≤ ‖x-y‖) (y : Point) :
    Differences x j 1 (C * Zoom.speedWeight h * |f y|)
      (fun w => f y • Higher.profile n h (w-y)) := by
  have hd : ContDiff ℝ ∞ (fun w => Higher.profile n h (w-y)) :=
    hp.comp (contDiff_id.sub contDiff_const)
  refine Differences.of_jet zero_lt_one (hd.const_smul (f y)) ?_
  intro w hw
  rw [iteratedFDeriv_const_smul_apply' (hd.contDiffAt.of_le (by simp)),
    iteratedFDeriv_comp_sub, norm_smul, Real.norm_eq_abs, mul_comm |f y|]
  by_cases hy : f y = 0
  · simp [hy]
  have hdxy := dist_triangle x w y
  rw [dist_comm x w, dist_eq_norm x y, dist_eq_norm w y] at hdxy
  have hwy : 1 ≤ ‖w-y‖ := by linarith [hsep y hy, mem_ball.mp hw]
  exact mul_le_mul_of_nonneg_right (hb _ hwy) (abs_nonneg _)

private theorem slice (hv : Velocity m f u) (hh : 0 < h)
    (hp : ContDiff ℝ ∞ (Higher.profile n h))
    (hb : ∀ z : Point, 1 ≤ ‖z‖ →
      ‖iteratedFDeriv ℝ j (Higher.profile n h) z‖ ≤ C * Zoom.speedWeight h)
    (hsep : ∀ y, f y ≠ 0 → 2 ≤ ‖x-y‖) :
    Differences x j 1 (C * Zoom.speedWeight h * ∫ y, |f y|) (Higher.slice n f h) := by
  rw [← integral_const_mul]
  exact Differences.integral (F:=fun y w => f y • Higher.profile n h (w-y))
    (Higher.profile_pair_integrable hv n hh) (hv.1.abs.const_mul (C * Zoom.speedWeight h))
    (Filter.Eventually.of_forall (translated hp hb hsep))

/-- Each fixed profile estimate has the same constant after spatial
convolution and heat superposition, up to the two explicit masses. -/
theorem far_bound [SFinite μ] (hC : 0 < C)
    (hp : ∀ h : ℝ, 0 < h → ContDiff ℝ ∞ (Higher.profile n h) ∧
      ∀ z : Point, 1 ≤ ‖z‖ →
      ‖iteratedFDeriv ℝ j (Higher.profile n h) z‖ ≤ C * Zoom.speedWeight h)
    (hm : Higher.Law n m μ) (hi : Integrable Zoom.speedWeight μ) (hf : Rapid f)
    (hv : Velocity m f u) (hu : ContDiff ℝ ∞ u)
    (hsep : ∀ y, f y ≠ 0 → 2 ≤ ‖x-y‖) :
    ‖iteratedFDeriv ℝ j u x‖ ≤ C * (∫ h, Zoom.speedWeight h ∂μ) * (∫ y, |f y|) := by
  have hn : 0 ≤ ∫ h, Zoom.speedWeight h ∂μ :=
    integral_nonneg_of_ae (hm.1.mono fun h hh => by unfold Zoom.speedWeight; positivity)
  have ha : 0 ≤ ∫ y, |f y| := integral_nonneg (fun _ => abs_nonneg _)
  apply Differences.jet (x:=x) zero_lt_one (by positivity) hu
  have he : u = (fun w => ∫ h, Higher.slice n f h w ∂μ) :=
    funext fun w => (Higher.velocity hv hf hm w).2
  have he' : (∫ h, C * Zoom.speedWeight h * (∫ y, |f y|) ∂μ) =
      C * (∫ h, Zoom.speedWeight h ∂μ) * (∫ y, |f y|) := by
    rw [integral_mul_const, integral_const_mul]
  rw [he, ← he']
  refine Differences.integral (F:=Higher.slice n f) (μ:=μ)
    (fun w => (Higher.velocity hv hf hm w).1) ((hi.const_mul C).mul_const _) ?_
  filter_upwards [hm.1] with h hh
  exact slice hv hh (hp h hh).1 (hp h hh).2 hsep

theorem normalized_far {n : ℕ}
    (hp : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      ContDiff ℝ ∞ (Higher.profile n h) ∧ ∀ z : Point, 1 ≤ ‖z‖ →
      ‖iteratedFDeriv ℝ j (Higher.profile n h) z‖ ≤ C * Zoom.speedWeight h)
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ]
      {f : Field} {u : Point → Point} {x : Point},
      Higher.Law n m μ → Integrable Zoom.speedWeight μ → Rapid f → Velocity m f u →
      ContDiff ℝ ∞ u → (∀ y, f y ≠ 0 → 2 ≤ ‖x-y‖) →
      ‖iteratedFDeriv ℝ j u x‖ ≤ C * (∫ h, Zoom.speedWeight h ∂μ) * (∫ y, |f y|) := by
  obtain ⟨C,hC,h⟩ := hp j
  refine ⟨C,hC,?_⟩
  intro m μ _ f u x
  exact far_bound hC h

end LogEuler.Plane.Rough.Far
