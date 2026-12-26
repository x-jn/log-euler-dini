/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Problem
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue

/-! Estimates by repeated increments. Only values of the integrand need
to be measurable in the parameter, with no assertion on its derivatives. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough.Far

def increment (f : Point → Point) (v : Point) : Point → Point :=
  (fun y => f (y+v)) - f

/-- At each step we reserve half the radius for the remaining increments. -/
def Differences (x : Point) : ℕ → ℝ → ℝ → (Point → Point) → Prop
  | 0, _, C, f => ‖f x‖ ≤ C
  | j+1, r, C, f =>
    ∀ v : Point, ‖v‖ < r/2 → Differences x j (r/2) (C * ‖v‖) (increment f v)

variable {f : Point → Point} {r C : ℝ} {x : Point} {j : ℕ}

private theorem increment_smooth (hf : ContDiff ℝ ∞ f) (v : Point) :
    ContDiff ℝ ∞ (increment f v) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub hf

private theorem increment_jet (hf : ContDiff ℝ ∞ f) (j : ℕ) (v z : Point) :
    iteratedFDeriv ℝ j (increment f v) z =
      iteratedFDeriv ℝ j f (z+v) - iteratedFDeriv ℝ j f z := by
  have h : ContDiff ℝ ∞ (fun y => f (y+v)) := hf.comp (contDiff_id.add contDiff_const)
  rw [increment, iteratedFDeriv_sub_apply (h.contDiffAt.of_le (by simp))
    (hf.contDiffAt.of_le (by simp)), iteratedFDeriv_comp_add_right]

theorem Differences.of_jet (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (hb : ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ j f y‖ ≤ C) :
    Differences x j r C f := by
  induction j generalizing f r C with
  | zero => simpa only [Differences,norm_iteratedFDeriv_zero] using hb x (mem_ball_self hr)
  | succ j ih =>
    rw [Differences]
    intro v hv
    refine ih (half_pos hr) (increment_smooth hf v) ?_
    intro y hy
    rw [increment_jet hf]
    have hxy : dist y x < r/2 := mem_ball.mp hy
    have hy' : y ∈ ball x r := mem_ball.mpr (by linarith)
    have hv' : y+v ∈ ball x r := by
      apply mem_ball.mpr
      have he : dist (y+v) y = ‖v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      linarith [dist_triangle (y+v) y x]
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ j f) :=
      hf.differentiable_iteratedFDeriv (by simp)
    have hder : ∀ z ∈ ball x r, ‖fderiv ℝ (iteratedFDeriv ℝ j f) z‖ ≤ C :=
      fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hb z hz
    simpa only [add_sub_cancel_left] using (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z) hder hy' hv'

theorem Differences.jet (hr : 0 < r) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (h : Differences x j r C f) : ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  induction j generalizing f r C with
  | zero => simpa only [Differences,norm_iteratedFDeriv_zero] using h
  | succ j ih =>
    rw [Differences] at h
    rw [← norm_fderiv_iteratedFDeriv]
    apply norm_fderiv_le_of_lip' ℝ hC
    filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
    have hv : ‖y-x‖ < r/2 := by simpa only [mem_ball,dist_eq_norm] using hy
    have hi := ih (half_pos hr) (mul_nonneg hC (norm_nonneg _)) (increment_smooth hf (y-x))
      (h (y-x) hv)
    rw [increment_jet hf, add_sub_cancel] at hi
    exact hi

theorem Differences.integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → Point → Point} {b : α → ℝ}
    (hi : ∀ y, Integrable (fun a => F a y) μ) (hb : Integrable b μ)
    (h : ∀ᵐ a ∂μ, Differences x j r (b a) (F a)) :
    Differences x j r (∫ a, b a ∂μ) (fun y => ∫ a, F a y ∂μ) := by
  induction j generalizing F b r with
  | zero =>
    rw [Differences]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae (hi x).norm hb h)
  | succ j ih =>
    rw [Differences]
    intro v hv
    have hl : ∀ y, Integrable (fun a => increment (F a) v y) μ :=
      fun y => (hi (y+v)).sub (hi y)
    have hg : increment (fun y => ∫ a, F a y ∂μ) v =
        (fun y => ∫ a, increment (F a) v y ∂μ) := by
      funext y
      exact (integral_sub (hi (y+v)) (hi y)).symm
    rw [hg, ← integral_mul_const]
    apply ih hl (hb.mul_const ‖v‖)
    filter_upwards [h] with a ha
    rw [Differences] at ha
    exact ha v hv

end LogEuler.Plane.Rough.Far
