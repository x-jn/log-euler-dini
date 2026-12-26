/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
public import LogEuler.Rough.SpectralSob
public import LogEuler.Rough.ReferenceWeakSpec

/-! A first Fourier moment in L² for the completed reference class. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough

variable {a b : ℝ} {f : Field}

/-- The bound is nonnegative even for an empty time interval. -/
theorem XCont.uniform_bound {S : ℝ} {θ : History} (h : XCont a (Icc 0 S) θ) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 S, XBound a (θ t) B := by
  obtain ⟨B, hB⟩ := h.compact_xbound isCompact_Icc
  exact ⟨max B 0, le_max_right _ _, fun t ht => (hB t ht).mono (le_max_left _ _)⟩

namespace Weak

private theorem spec_norm_sq (g : Field) (k : Point) :
    ‖spec g k‖ ^ 2 = Plane.sq (transform g k) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [spec, Plane.sq, pow_two]

private theorem rapid_spec (hg : Rapid f) (hb : SobBound f b) :
    Integrable (fun k => (‖k‖ * ‖spec f k‖)^2) ∧
    (∫ k, (‖k‖ * ‖spec f k‖)^2) ≤ (2 * π * b)^2 := by
  have h₁ := (Zoom.gradient_plancherel hg).1
  have h₂ (k : Point) : (‖k‖ * ‖spec f k‖)^2 ≤ Plane.sq k * Plane.sq (transform f k) := by
    rw [mul_pow, spec_norm_sq]
    refine mul_le_mul_of_nonneg_right ?_ (by rw [← spec_norm_sq]; exact sq_nonneg _)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Plane.sq]
    rcases le_total |k.1| |k.2| with h | h
    · rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hc := Reference.spec_continuous hg.integrable
  have hi : Integrable (fun k => (‖k‖ * ‖spec f k‖)^2) := by
    refine h₁.mono' ((continuous_id.norm.mul hc.norm).pow 2).aestronglyMeasurable ?_
    filter_upwards with k
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h₂ k
  exact ⟨hi, (integral_mono hi h₁ h₂).trans
    ((sob_energy_diag hg (hb.abs hg) hb).trans_eq (by ring))⟩

/-- Uniform Hessian control on the approximants gives the L² frequency
moment for the actual transform. The frequency norm here is the maximum
norm, bounded by the Euclidean radius in the Plancherel identity. -/
theorem x_spectral (hf : XBound a f b) :
    L2 (spec f) ∧ Integrable (fun k => (‖k‖ * ‖spec f k‖)^2) ∧
    Real.sqrt (∫ k, (‖k‖ * ‖spec f k‖)^2) ≤ 2 * π * b := by
  obtain ⟨u, hu, hb⟩ := hf.2.2
  have hs (k : Point) : Tendsto (fun n => spec (u n) k) atTop (𝓝 (spec f k)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hu.l1.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_eq_norm]
    exact (Reference.spec_diff (hu.1 n).integrable hf.l1.1 k).trans_lt hn
  have hp (n : ℕ) := rapid_spec (hu.1 n) (hb n)
  obtain ⟨hi, h⟩ := sobFatou (l := atTop (α := ℕ))
    (F := fun n k => (‖k‖ * ‖spec (u n) k‖)^2)
    (G := fun k => (‖k‖ * ‖spec f k‖)^2)
    (b := (2 * π * b)^2) (fun n => (hp n).1)
    (fun k => ((hs k).norm.const_mul ‖k‖).pow 2)
    (Eventually.of_forall fun n => by
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (hp n).2)
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)] at h
  refine ⟨(Reference.spec_L2 hf).1, hi, ?_⟩
  have hb' := hf.nonneg
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h⟩

end Weak
end LogEuler.Plane.Rough
