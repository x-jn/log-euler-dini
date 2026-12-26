/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PhysicalTail
public import LogEuler.Rough.Continuity
public import LogEuler.Rough.CompletionBasic
public import LogEuler.Rough.Pull

/-! Cauchy stability on a smooth time slab in the full spatial norm. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

open Saddle

variable {p a b T : ℝ} {f : ℕ → Field} {θ : ℕ → History} {u : ℕ → Wind} {Φ : ℕ → Flow}

/-- The full solution map on a bounded Cauchy family of rapid initial
data is Cauchy on the whole closed time slab, including the Hessian in L¹. -/
theorem double_x_cauchy (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hΦ : ∀ n, Tracks (u n) T (Φ n))
    (hf : ∀ n, XBound a (f n) b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, XBound a (f n - f j) ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t - θ j t) ε ∧ OneBound (u n t - u j t) ε := by
  exact double_x_of_pull hp hpa ha h hΦ hf hc
    (double_pull_cauchy_of_XBound hp hpa ha h hΦ hf hc)

/-- The flow itself is constructed from each classical solution. -/
theorem double_x_cauchy_auto (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hf : ∀ n, XBound a (f n) b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, XBound a (f n - f j) ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t - θ j t) ε ∧ OneBound (u n t - u j t) ε := by
  choose Φ hΦ hA using (fun n => double_tracks hp (hpa.trans ha) (h n))
  exact double_x_cauchy hp hpa ha h hΦ hf hc

/-- Cauchy data in the intersection space automatically share a finite bound. -/
theorem cauchy_X_bound (hi : ∀ n, InX a (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, XBound a (f n - f j) ε) :
    ∃ b : ℝ, ∀ n, XBound a (f n) b := by
  choose B hB using hi
  obtain ⟨N,hN⟩ := hc 1 one_pos
  let C := ∑ n ∈ Finset.range N, B n
  refine ⟨max C (1+B N), fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · have hn' : B n ≤ C := Finset.single_le_sum
      (fun i _ => (hB i).nonneg) (Finset.mem_range.mpr hn)
    exact (hB n).mono (hn'.trans (le_max_left _ _))
  have h := (hN n hn N le_rfl).add (hB N)
  rw [sub_add_cancel] at h
  exact h.mono (le_max_right _ _)

/-- With the classical solutions supplied, the Cauchy assumption on the data
alone implies the mixed-norm conclusion. -/
theorem double_x_cauchy_of_closed (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, XBound a (f n - f j) ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t - θ j t) ε ∧ OneBound (u n t - u j t) ε := by
  have hi (n : ℕ) : InX a (f n) := by
    rw [← (h n).2.1]
    exact (smooth_xcont (hp.trans hpa) ha (h n)).1 0 (left_mem_Icc.mpr (h n).1.le)
  obtain ⟨B,hB⟩ := cauchy_X_bound hi hc
  exact double_x_cauchy_auto hp hpa ha h hB hc

end LogEuler.Plane.Rough
