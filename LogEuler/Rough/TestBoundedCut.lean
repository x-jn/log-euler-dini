/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
import LogEuler.Rough.DensitySmooth
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Truncating a bounded smooth test without losing its uniform first-order bounds. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.TestTrunc

private def base : ContDiffBump (0 : Point) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def cut (n : ℕ) : Field := fun x => base (Density.radius n • x)

private theorem cut_test (n : ℕ) : Test (cut n) := by
  refine ⟨base.contDiff.comp (Density.radius n • (1 : Point →L[ℝ] Point)).contDiff, ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point) (base.rOut / Density.radius n)) ?_
  intro x hx
  change Density.radius n • x ∈ Function.support (⇑base) at hx
  rw [base.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (Density.radius_pos n).le] at hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' (Density.radius_pos n)]
  exact hx.le

private theorem cut_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ n x, ‖fderiv ℝ (cut n) x‖ ≤ D := by
  have hd : ContDiff ℝ ∞ (⇑base) := base.contDiff
  obtain ⟨D,hD⟩ := (base.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hd.continuous_fderiv (by simp))
  have hn := (norm_nonneg _).trans (hD 0)
  refine ⟨D, hn, fun n x => ?_⟩
  let L := Density.radius n • (1 : Point →L[ℝ] Point)
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one ?_
    intro d h
    change ‖Density.radius n • d‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (Density.radius_pos n).le, h, mul_one,
      Density.radius, div_le_one (by positivity)]
    simp
  change ‖fderiv ℝ (⇑base ∘ L) x‖ ≤ D
  rw [((hd.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hL).trans (hD _))

/-- Both the test and its derivative agree exactly on the growing open balls.
The constants control all the truncations, including their transition annuli. -/
theorem cutoff_sequence {φ : Field} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∃ B : ℝ, ∀ x, |φ x| ≤ B ∧ ‖fderiv ℝ φ x‖ ≤ B) :
    ∃ (ψ : ℕ → Field) (K : ℝ), 0 < K ∧ (∀ n, Test (ψ n)) ∧
      (∀ n x, |ψ n x| ≤ K ∧ ‖fderiv ℝ (ψ n) x‖ ≤ K) ∧
      (∀ x, |φ x| ≤ K ∧ ‖fderiv ℝ φ x‖ ≤ K) ∧
      ∀ (n : ℕ) x, ‖x‖ < (n:ℝ) + 1 → ψ n x = φ x ∧ fderiv ℝ (ψ n) x = fderiv ℝ φ x := by
  obtain ⟨B,hB⟩ := hb
  have hB0 := (abs_nonneg _).trans (hB 0).1
  obtain ⟨D,hD0,hD⟩ := cut_bound
  have hle : B ≤ B * D + B + 1 := by linarith [mul_nonneg hB0 hD0]
  refine ⟨fun n => φ * cut n, B * D + B + 1, by positivity,
    fun n => ⟨hφ.mul (cut_test n).1, (cut_test n).2.mul_left⟩, ?_,
    fun x => ⟨(hB x).1.trans hle,(hB x).2.trans hle⟩, ?_⟩
  · intro n x
    have h0 : 0 ≤ cut n x := base.nonneg
    have h1 : cut n x ≤ 1 := base.le_one
    constructor
    · change |φ x * cut n x| ≤ _
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans ((hB x).1.trans hle)
    · rw [fderiv_mul (hφ.differentiable (by simp) x)
        ((cut_test n).1.differentiable (by simp) x)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg h0]
      exact (add_le_add (mul_le_mul (hB x).1 (hD n x) (norm_nonneg _) hB0)
        ((mul_le_of_le_one_left (norm_nonneg _) h1).trans (hB x).2)).trans
          (le_add_of_nonneg_right zero_le_one)
  · intro n x hx
    have he : φ * cut n =ᶠ[𝓝 x] φ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      have hy' : Density.radius n • y ∈ Metric.closedBall (0 : Point) base.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (Density.radius_pos n).le, Density.radius, one_div,
          inv_mul_le_iff₀ (by positivity)]
        change ‖y‖ ≤ ((n:ℝ) + 1) * 1
        rw [mul_one]
        exact le_of_lt hy
      rw [Pi.mul_apply, cut, base.one_of_mem_closedBall hy', mul_one]
    exact ⟨he.eq_of_nhds,he.fderiv_eq⟩

end LogEuler.Plane.Rough.TestTrunc
