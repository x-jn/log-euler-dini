/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateNorm
public import LogEuler.Rough.RateDivergence
public import LogEuler.Rough.TransportReverse
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Exact terminal rates for the reversed velocity. The trace-free conversion
does not change the leading coefficient of the spatial supremum. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {Q : ℝ → ℝ} {T C : ℝ} {u : Wind}

@[simp] theorem opEuclid_neg (D : Point →L[ℝ] Point) : opEuclid (-D) = opEuclid D := by
  have he (x : Point) : (-D) x = -(D x) := rfl
  simp only [opEuclid, he, Plane.sq, Prod.fst_neg, Prod.snd_neg, neg_sq]

@[simp] theorem peakEuclid_neg (v : VectorField) : peakEuclid (-v) = peakEuclid v := by
  simp only [peakEuclid, fderiv_neg, opEuclid_neg]

theorem center_stretch {v : VectorField} {q : ℝ}
    (hc : fderiv ℝ v 0 (1,0) = (-q,0) ∧ fderiv ℝ v 0 (0,1) = (0,q)) :
    fderiv ℝ (-v) 0 = q • stretch := by
  rw [fderiv_neg]
  apply ContinuousLinearMap.ext
  intro x
  change -(fderiv ℝ v 0 x) = q • (x.1,-x.2)
  rw [Euclidean.expand (fderiv ℝ v 0) x, hc.1, hc.2]
  ext <;> simp [mul_comm]

theorem reverse_time_tendsto (T : ℝ) :
    Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hid : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [sub_self] using hid.const_sub T
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.mpr ht

/-- A pointwise Euclidean upper estimate and the exact central matrix determine
both limiting quantities. Only positive values of the reversed time are used. -/
theorem reverse_rate_of_euclidean (ht : 0 < T)
    (hQ : Tendsto (fun s => s * Q s) (𝓝[>] 0) (𝓝 (1/2 : ℝ)))
    (hc : ∀ s ∈ Ioc 0 T, fderiv ℝ (u s) 0 (1,0) = (-Q s,0) ∧
      fderiv ℝ (u s) 0 (0,1) = (0,Q s))
    (hb : ∀ s ∈ Ioc 0 T, ∀ x, opEuclid (fderiv ℝ (u s) x) ≤ Q s + C) :
    Tendsto (fun t => (T-t) • fderiv ℝ (-u (T-t)) 0) (𝓝[<] T)
        (𝓝 ((1/2 : ℝ) • stretch)) ∧
    Tendsto (fun t => (T-t) * peakEuclid (-u (T-t))) (𝓝[<] T) (𝓝 (1/2 : ℝ)) := by
  have hr := reverse_time_tendsto T
  have hs : ∀ᶠ t in 𝓝[<] T, T-t ∈ Ioc 0 T := hr.eventually (Ioc_mem_nhdsGT ht)
  have hq : Tendsto (fun t => (T-t) * Q (T-t)) (𝓝[<] T) (𝓝 (1/2 : ℝ)) := hQ.comp hr
  constructor
  · refine (hq.smul (tendsto_const_nhds (x := stretch))).congr' ?_
    filter_upwards [hs] with t ht'
    rw [center_stretch (hc _ ht'), smul_smul]
  have h0 := (tendsto_nhdsWithin_iff.mp hr).1
  have hsum : Tendsto (fun t => (T-t) * (Q (T-t) + C)) (𝓝[<] T) (𝓝 (1/2 : ℝ)) := by
    simpa only [mul_add, zero_mul, add_zero] using hq.add (h0.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq hsum ?_ ?_
  · filter_upwards [hs] with t ht'
    apply mul_le_mul_of_nonneg_left _ ht'.1.le
    rw [peakEuclid_neg]
    have hi := (peakEuclid_bounds (hb _ ht')).1
    rw [(hc _ ht').1] at hi
    exact (le_abs_self _).trans (by simpa only [abs_neg] using hi)
  · filter_upwards [hs] with t ht'
    rw [peakEuclid_neg]
    exact mul_le_mul_of_nonneg_left (peakEuclid_bounds (hb _ ht')).2 ht'.1.le

/-- The spatial derivative estimate may be obtained entirely in the product
operator norm. Divergence freedom gives the exact Euclidean coefficient. -/
theorem reverse_rate (ht : 0 < T)
    (hQ : Tendsto (fun s => s * Q s) (𝓝[>] 0) (𝓝 (1/2 : ℝ)))
    (hc : ∀ s ∈ Ioc 0 T, fderiv ℝ (u s) 0 (1,0) = (-Q s,0) ∧
      fderiv ℝ (u s) 0 (0,1) = (0,Q s))
    (htr : ∀ s ∈ Ioc 0 T, ∀ x, (fderiv ℝ (u s) x (1,0)).1 +
      (fderiv ℝ (u s) x (0,1)).2 = 0)
    (hb : ∀ s ∈ Ioc 0 T, ∀ x, ‖fderiv ℝ (u s) x‖ ≤ Q s + C) :
    Tendsto (fun t => (T-t) • fderiv ℝ (-u (T-t)) 0) (𝓝[<] T)
        (𝓝 ((1/2 : ℝ) • stretch)) ∧
    Tendsto (fun t => (T-t) * peakEuclid (-u (T-t))) (𝓝[<] T) (𝓝 (1/2 : ℝ)) :=
  reverse_rate_of_euclidean ht hQ hc
    (fun s hs x => (opEuclid_le_of_trace (htr s hs x)).trans (hb s hs x))

end LogEuler.Plane.Rough
