/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Dilation
public import LogEuler.Zoom.SpeedMoment
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Transfer of the separated velocity estimate from the normalized heat law.
The inverse dilation multiplies the scalar mass by `m L * L²` and the
velocity derivative of order `j` by `L * (L⁻¹)^j`. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane.Rough.Far

private theorem rapid_expand {L : ℝ} (hL : 0 < L) (c : ℝ) {f : Field} (hf : Rapid f) :
    Rapid (fun y => c • f (L⁻¹ • y)) := by
  refine ⟨Zoom.smooth_rescale _ _ hf.1, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 a b
  refine ⟨((1 + (L⁻¹)⁻¹)^a * ‖c * (L⁻¹)^b‖) * C, fun x => ?_⟩
  exact (Zoom.rescale_bound (inv_pos.mpr hL) c hf.1 a b x).trans
    (mul_le_mul_of_nonneg_left (hC _) (by positivity))

private theorem mass_expand {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (f : Field) :
    (∫ y : Point, |c • f (L⁻¹ • y)|) = c * (L^2 * (∫ y, |f y|)) := by
  simp only [smul_eq_mul, abs_mul, abs_of_pos hc]
  rw [integral_const_mul, Zoom.int_scale (inv_pos.mpr hL) (fun y => |f y|),
    inv_pow, inv_inv, smul_eq_mul]

private theorem jet_expand {L : ℝ} (hL : 0 < L) {u : Point → Point} (hu : ContDiff ℝ ∞ u)
    (j : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ j (Zoom.reduceV L⁻¹ u) (L • x)‖ =
      (L * (L⁻¹)^j) * ‖iteratedFDeriv ℝ j u x‖ := by
  let A := L⁻¹ • (1 : Point →L[ℝ] Point)
  have hcomp : ContDiff ℝ ∞ (u ∘ A) := hu.comp A.contDiff
  have hj : (j : ℕ∞ω) ≤ ∞ := by simp
  have he : iteratedFDeriv ℝ j (L • (u ∘ A)) (L • x) =
      (L * (L⁻¹)^j) • iteratedFDeriv ℝ j u (L⁻¹ • L • x) := by
    rw [iteratedFDeriv_const_smul_apply (hcomp.of_le hj).contDiffAt,
      A.iteratedFDeriv_comp_right hu _ hj, mul_smul]
    congr 1
    apply ContinuousMultilinearMap.ext
    intro v
    change iteratedFDeriv ℝ j u (L⁻¹ • L • x) (fun i => L⁻¹ • v i) =
      ((L⁻¹)^j) • (iteratedFDeriv ℝ j u (L⁻¹ • L • x) v)
    simpa using (iteratedFDeriv ℝ j u (L⁻¹ • L • x)).map_smul_univ (fun _ => L⁻¹) v
  rw [inv_smul_smul₀ hL.ne'] at he
  unfold Zoom.reduceV
  rw [inv_inv]
  change ‖iteratedFDeriv ℝ j (L • (u ∘ A)) (L • x)‖ = _
  rw [he, norm_smul, Real.norm_of_nonneg (show 0 ≤ L * (L⁻¹)^j by positivity)]

/-- The constant and onset of the far-field bound are uniform in the scalar,
the precise Fourier velocity and the observation point. -/
theorem physical_far {m : ℝ → ℝ} {μ : Measure ℝ} [SFinite μ] {n : ℕ}
    (hl : Higher.Law n m μ) (hs : Higher.Slowly m)
    (hn : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℝ → ℝ} {ν : Measure ℝ} [SFinite ν] {g : Field} {v : Point → Point} {z : Point},
        Higher.Law n p ν → Integrable Zoom.speedWeight ν → Rapid g → Velocity p g v →
        ContDiff ℝ ∞ v → (∀ y, g y ≠ 0 → 2 ≤ ‖z - y‖) →
        ‖iteratedFDeriv ℝ j v z‖ ≤ C * (∫ h, Zoom.speedWeight h ∂ν) * (∫ y, |g y|))
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {f : Field} {u : Point → Point} {x : Point}, Rapid f → Velocity m f u →
        ContDiff ℝ ∞ u → (∀ y, f y ≠ 0 → 2 ≤ L * ‖x - y‖) →
        ‖iteratedFDeriv ℝ j u x‖ ≤ C * m L * L^(1+j) * (∫ y, |f y|) := by
  obtain ⟨C, hC, hnorm⟩ := hn j
  obtain ⟨D, hD, hmom⟩ := Zoom.uniform_speed_moment hl hs
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hmom] with L hL hm
  obtain ⟨ν, _, hν, hint, hmass⟩ := hm
  intro f u x hf hv hu hfar
  have hp := hs.1 L hL
  let g : Field := fun y => m L • f (L⁻¹ • y)
  have hg : Rapid g := rapid_expand hL _ hf
  have hv' : Velocity (Zoom.normalized m L) g (Zoom.reduceV L⁻¹ u) := by
    apply Zoom.velocity_rescale (inv_pos.mpr hL) _ hv
    intro r
    rw [Zoom.normalized, mul_inv_cancel_left₀ hL.ne', mul_div_cancel₀ _ hp.ne']
  have hu' : ContDiff ℝ ∞ (Zoom.reduceV L⁻¹ u) :=
    (hu.comp (L⁻¹ • (1 : Point →L[ℝ] Point)).contDiff).const_smul (L⁻¹)⁻¹
  have hfar' : ∀ y, g y ≠ 0 → 2 ≤ ‖L • x - y‖ := by
    intro y hy
    have hf' : f (L⁻¹ • y) ≠ 0 := fun h => hy (by simp [g, h])
    calc
      2 ≤ L * ‖x - L⁻¹ • y‖ := hfar _ hf'
      _ = ‖L • (x - L⁻¹ • y)‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
      _ = ‖L • x - y‖ := by rw [smul_sub, smul_inv_smul₀ hL.ne']
  have hb := (hnorm hν hint hg hv' hu' hfar').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hC.le)
      (integral_nonneg fun y => abs_nonneg (g y)))
  rw [jet_expand hL hu, show (∫ y, |g y|) = m L * (L^2 * (∫ y, |f y|)) from
    mass_expand hp hL f] at hb
  apply (mul_le_mul_iff_right₀ (show 0 < L * (L⁻¹)^j by positivity)).mp
  refine hb.trans_eq ?_
  rw [pow_add, pow_one, inv_pow]
  field_simp

end LogEuler.Plane.Rough.Far
