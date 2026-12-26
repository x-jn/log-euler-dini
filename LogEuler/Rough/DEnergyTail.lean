/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.DEnergyDiff
public import LogEuler.Rough.SpectralSob
public import LogEuler.Rough.SpectralSinc
import LogEuler.Zoom.PlancherelPair

/-! A dyadic tail estimate for the unweighted frequency energy. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Rough.Dini

variable {f : Field} {b A : ℝ}

/-- Squared Fourier amplitude of the gradient, before the angular Parseval factor. -/
def base (f : Field) (k : Point) : ℝ := sq k * sq (transform f k)

theorem base_nonneg (f : Field) (k : Point) : 0 ≤ base f k := by
  unfold base sq
  positivity

theorem base_integrable (hf : Rapid f) : Integrable (base f) :=
  (Zoom.gradient_plancherel hf).1

/-- One translated difference controls the corresponding phase-weighted energy. -/
private theorem difference (hf : Rapid f) (hb : ∀ x, |f x| ≤ b) (ha : SobBound f A)
    {j : ℕ} {v : Point} (hv : ‖v‖ ≤ ((2:ℝ)^j)⁻¹) :
    (∫ k, base f k * (1 - cos (dot k v))) ≤ (2*π)^2 * Zoom.osc f j * A := by
  have h := sob_energy_diag (jump_rapid hf v) (jump_osc hb hv) (jump_sob hf ha v)
  have he : (fun k => sq k * sq (transform (jump f v) k)) =
      fun k => 2 * (base f k * (1 - cos (dot k v))) := by
    funext k
    rw [jump_sq hf, base]
    ring
  rw [he, integral_const_mul] at h
  linarith only [h]

private def strip (v : Point) : Set Point := {k | 2 ≤ |dot k v|}

private theorem strip_measurable (v : Point) : MeasurableSet (strip v) := by
  apply measurableSet_le measurable_const
  unfold dot
  fun_prop

private theorem strip_bound (hf : Rapid f) (hb : ∀ x, |f x| ≤ b) (ha : SobBound f A)
    {j : ℕ} {v : Point} (hv : ‖v‖ ≤ ((2:ℝ)^j)⁻¹) :
    (∫ k in strip v, base f k) ≤ 2 * ((2*π)^2 * Zoom.osc f j * A) := by
  apply sinc_average (base_integrable hf) (base_nonneg f)
  intro t ht
  have hd (k : Point) : dot k (t • v) = t * dot k v := by
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hs : ‖t • v‖ ≤ ((2:ℝ)^j)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
  simpa only [hd] using difference hf hb ha hs

/-- Weight of frequencies beyond the dyadic threshold in the coordinate maximum norm. -/
def tail (f : Field) (j : ℕ) : Field :=
  {k : Point | 2 * (2:ℝ)^j ≤ ‖k‖}.indicator (base f)

theorem tail_eq (f : Field) (j : ℕ) (k : Point) :
    tail f j k = (if 2 * (2:ℝ)^j ≤ ‖k‖ then (1:ℝ) else 0) * base f k := by
  simp only [tail, Set.indicator, mem_ofPred_eq]
  split <;> simp

theorem tail_nonneg (f : Field) (j : ℕ) (k : Point) : 0 ≤ tail f j k :=
  indicator_nonneg (fun z _ => base_nonneg f z) _

theorem tail_integrable (hf : Rapid f) (j : ℕ) : Integrable (tail f j) :=
  (base_integrable hf).indicator (measurableSet_le measurable_const continuous_norm.measurable)

/-- At least one of the two coordinate phases is large. Both translations
are taken at distances no greater than the same dyadic modulus scale. -/
theorem tail_bound (hf : Rapid f) (hb : ∀ x, |f x| ≤ b) (ha : SobBound f A) (j : ℕ) :
    (∫ k, tail f j k) ≤ 4 * (2*π)^2 * Zoom.osc f j * A := by
  let u : Point := (((2:ℝ)^j)⁻¹, 0)
  let v : Point := (0, ((2:ℝ)^j)⁻¹)
  have hu : ‖u‖ ≤ ((2:ℝ)^j)⁻¹ := by simp [u, Prod.norm_def]
  have hv : ‖v‖ ≤ ((2:ℝ)^j)⁻¹ := by simp [v, Prod.norm_def]
  have cover (k : Point) (hk : 2 * (2:ℝ)^j ≤ ‖k‖) : k ∈ strip u ∨ k ∈ strip v := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff] at hk
    simp only [strip, mem_ofPred_eq, u, v, dot, mul_zero, add_zero, zero_add,
      ← div_eq_mul_inv, abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^j),
      le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)]
    exact hk
  have hdom (k : Point) :
      tail f j k ≤ (strip u).indicator (base f) k + (strip v).indicator (base f) k := by
    have hn (w : Point) : 0 ≤ (strip w).indicator (base f) k :=
      indicator_nonneg (fun z _ => base_nonneg f z) _
    by_cases hk : 2 * (2:ℝ)^j ≤ ‖k‖
    · rw [tail, indicator_of_mem hk]
      rcases cover k hk with h|h
      · rw [indicator_of_mem h]
        exact le_add_of_nonneg_right (hn v)
      · rw [indicator_of_mem h]
        exact le_add_of_nonneg_left (hn u)
    · rw [tail, indicator_of_notMem hk]
      exact add_nonneg (hn u) (hn v)
  have hi (w : Point) := (base_integrable hf).indicator (strip_measurable w)
  refine (integral_mono (tail_integrable hf j) ((hi u).add (hi v)) hdom).trans ?_
  refine (integral_add (hi u) (hi v)).trans_le ?_
  rw [integral_indicator (strip_measurable u), integral_indicator (strip_measurable v)]
  exact (add_le_add (strip_bound hf hb ha hu) (strip_bound hf hb ha hv)).trans_eq (by ring)

end LogEuler.Plane.Rough.Dini
