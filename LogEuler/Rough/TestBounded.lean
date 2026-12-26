/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.TestBoundedCut
public import LogEuler.Rough.TestBoundedTail
import all LogEuler.Rough.TransportLimit
import LogEuler.Rough.Sob
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bounded smooth tests on the whole plane

A single spatial radius controls the tails of all scalar slices on a
compact time interval. Consequently the transition annuli of the cutoffs
make uniformly vanishing contributions even after taking a derivative.
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {θ : History} {u : Wind} {S a : ℝ}

namespace TestTrunc

private theorem integrate {K : ℝ} {F : ℕ → History} {G : History}
    (hθ : XCont a (Icc 0 S) θ) (hK : 0 < K)
    (hF : ∀ n t, t ∈ Icc 0 S → Continuous (F n t) ∧
      ∀ x, ‖F n t x‖ ≤ ‖θ t x‖ * K)
    (hG : ∀ t ∈ Icc 0 S, Continuous (G t) ∧
      ∀ x, ‖G t x‖ ≤ ‖θ t x‖ * K)
    (he : ∀ (n : ℕ) t, t ∈ Icc 0 S → ∀ x, ‖x‖ < (n:ℝ) + 1 → F n t x = G t x) :
    (∀ t ∈ Icc 0 S, Integrable (G t)) ∧
    TendstoUniformlyOn (fun n t => ∫ x, F n t x) (fun t => ∫ x, G t x) atTop (Icc 0 S) := by
  have hi (t : ℝ) (ht : t ∈ Icc 0 S) := (hθ.1 t ht).choose_spec.l1.1
  have hint (t : ℝ) (ht : t ∈ Icc 0 S) (f : Field)
      (hf : Continuous f ∧ ∀ x, ‖f x‖ ≤ ‖θ t x‖ * K) : Integrable f :=
    ((hi t ht).norm.mul_const K).mono' hf.1.aestronglyMeasurable (ae_of_all _ hf.2)
  refine ⟨fun t ht => hint t ht _ (hG t ht), Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨R,_,hR⟩ := hθ.compact_tight isCompact_Icc (ε/2 / (K+K)) (by positivity)
  let A := {x : Point | R < ‖x‖}
  have hm : MeasurableSet A := measurableSet_lt measurable_const continuous_norm.measurable
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with n hn
  intro t ht
  rw [dist_comm, dist_eq_norm, ← integral_sub (hint t ht _ (hF n t ht)) (hint t ht _ (hG t ht))]
  refine (norm_integral_le_of_norm_le (((hi t ht).norm.mul_const (K+K)).indicator hm)
    (ae_of_all _ ?_)).trans_lt ?_
  · intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      refine (norm_sub_le _ _).trans ?_
      change _ ≤ ‖θ t x‖ * (K+K)
      rw [mul_add]
      exact add_le_add ((hF n t ht).2 x) ((hG t ht).2 x)
    · have hle : ‖x‖ ≤ R := le_of_not_gt hx
      rw [indicator_of_notMem hx, he n t ht x (by linarith), sub_self, norm_zero]
  · rw [integral_indicator hm, integral_mul_const]
    exact ((le_div_iff₀ (by positivity : 0 < K + K)).mp (hR t ht)).trans_lt (half_lt_self hε)

private theorem flux_bound {φ : Field} {K U : ℝ} (hK : 0 < K)
    (hφ : ContDiff ℝ ∞ φ) (hb : ∀ x, ‖fderiv ℝ φ x‖ ≤ K)
    {t : ℝ} (hc : Continuous (θ t)) (hu : Continuous (u t)) (hz : ZeroBound (u t) U) :
    Continuous (flux θ u φ t) ∧ ∀ x, ‖flux θ u φ t x‖ ≤ ‖θ t x‖ * (K * U) := by
  refine ⟨hc.mul ((hφ.continuous_fderiv (by simp)).clm_apply hu), fun x => ?_⟩
  rw [flux, norm_mul]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ φ x).le_opNorm _).trans
    (mul_le_mul (hb x) (hz x) (norm_nonneg _) hK.le)) (norm_nonneg _)

private theorem pair_bound {φ q : Field} {K : ℝ} (hφ : Continuous φ)
    (hb : ∀ x, |φ x| ≤ K) (hc : Continuous q) :
    Continuous (fun x => q x * φ x) ∧ ∀ x, ‖q x * φ x‖ ≤ ‖q x‖ * K := by
  refine ⟨hc.mul hφ, fun x => ?_⟩
  rw [norm_mul, Real.norm_eq_abs (φ x)]
  exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)

end TestTrunc

open TestTrunc

/-- The weak equation holds for smooth tests with bounded values and bounded
first derivatives, with no decay assumption on the test at infinity. -/
theorem Solves.bounded_test {m : ℝ → ℝ} {f : Field} {a S : ℝ} {θ : History} {u : Wind}
    (h : Solves m a f S θ u) {φ : Field} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∃ B : ℝ, ∀ x, |φ x| ≤ B ∧ ‖fderiv ℝ φ x‖ ≤ B) :
    (∀ s ∈ Icc 0 S, Integrable (flux θ u φ s)) ∧
    ContinuousOn (fun s => ∫ x, flux θ u φ s x) (Icc 0 S) ∧
    ∀ t ∈ Icc 0 S, (∫ x, θ t x * φ x) = (∫ x, θ 0 x * φ x) +
      ∫ s in (0:ℝ)..t, ∫ x, flux θ u φ s x := by
  obtain ⟨hS,_,hθ,hu,_,htr⟩ := h
  obtain ⟨ψ,K,hK,hψ,hbψ,hbφ,he⟩ := cutoff_sequence hφ hb
  obtain ⟨U,hU,hz⟩ := hu.compact_zeroBound isCompact_Icc
  have hc (t : ℝ) (ht : t ∈ Icc 0 S) := (hθ.1 t ht).choose_spec.1
  obtain ⟨hi,hf⟩ := TestTrunc.integrate (F := fun n => flux θ u (ψ n)) (G := flux θ u φ)
    hθ (mul_pos hK hU)
    (fun n t ht => flux_bound hK (hψ n).1 (fun x => (hbψ n x).2)
      (hc t ht) (hu.1 t ht).1 (hz t ht))
    (fun t ht => flux_bound hK hφ (fun x => (hbφ x).2) (hc t ht) (hu.1 t ht).1 (hz t ht))
    (fun n t _ x hx => by simp only [flux,(he n x hx).2])
  have hfn (n : ℕ) := (htr _ (hψ n)).2.1
  have hfc := hf.continuousOn (Eventually.of_forall hfn).frequently
  refine ⟨hi,hfc,fun t ht => ?_⟩
  have hp := (TestTrunc.integrate (F := fun n t x => θ t x * ψ n x)
    (G := fun t x => θ t x * φ x) hθ hK
    (fun n t ht => pair_bound (hψ n).1.continuous (fun x => (hbψ n x).1) (hc t ht))
    (fun t ht => pair_bound hφ.continuous (fun x => (hbφ x).1) (hc t ht))
    (fun n t _ x hx => by rw [(he n x hx).1])).2
  have h0 : 0 ∈ Icc 0 S := ⟨le_rfl,hS.le⟩
  exact tendsto_nhds_unique ((hp.tendsto_at ht).congr'
    (Eventually.of_forall fun n => (htr _ (hψ n)).2.2 t ht))
    ((hp.tendsto_at h0).add (uniform_time_integral hfn hfc hf ht))

end LogEuler.Plane.Rough
