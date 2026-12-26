/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Curl
public import LogEuler.Zoom.Modulus
public import LogEuler.Zoom.Inflation

/-! Physical control of the curl and scalar amplitude on the entire observation interval. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {u v : Point → Point} {A : ℝ} {x : Point}

private theorem skew_bound (g : Point →L[ℝ] Point) (h : ‖g‖ ≤ A) :
    |(g (1,0)).2 - (g (0,1)).1| ≤ 2*A := by
  have h₁ : |(g (1,0)).2| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans (by
      simpa [Prod.norm_def] using g.le_of_opNorm_le h ((1,0):Point))
  have h₂ : |(g (0,1)).1| ≤ A := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le _).trans (by
      simpa [Prod.norm_def] using g.le_of_opNorm_le h ((0,1):Point))
  exact (abs_sub _ _).trans (by linarith)

theorem curl_diff (h : ‖fderiv ℝ v x - fderiv ℝ u x‖ ≤ A) :
    |curl v x - curl u x| ≤ 2*A := by
  have h' := skew_bound _ h
  unfold curl
  rw [sub_sub_sub_comm]
  exact h'

theorem reference_small {f : Field} {θ : History} {w : ℝ → Point → Point} {S : ℝ}
    (h : Closed (doublePower 0) f S θ w) (ha : 0 < A)
    (h0 : ∀ y, ‖fderiv ℝ (w 0) y‖ ≤ A) :
    (∀ y, |f y| ≤ 2*A) ∧ ∀ t ∈ Icc (0:ℝ) S, ∀ y, |curl (w t) y| ≤ 2*A := by
  have hf (t) (ht : t ∈ Icc 0 S) (y) : |curl (w t) y| = |θ t y| := by
    rw [euler_curl (h.rapid_at ht) (h.2.2.2.2.2 t ht).2.1, abs_neg]
  have hs (y : Point) : |f y| ≤ 2*A := by
    rw [← h.2.1, ← hf 0 ⟨le_rfl,h.1.le⟩]
    exact skew_bound _ (h0 y)
  exact ⟨hs,fun t ht y => (hf t ht y).trans_le
    ((h.bound_iff ht (by positivity : 0 ≤ 2*A)).mpr hs y)⟩

theorem curl_dilated {L : ℝ} (hL : 0 < L) (hv : Differentiable ℝ v) (y : Point) :
    curl (reduceV L v) y = curl v (L • y) := by
  rw [curl,deriv_reduceV hL hv,curl]

end LogEuler.Plane.Zoom
