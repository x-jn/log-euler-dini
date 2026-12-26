/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WindLimit
public import LogEuler.Rough.TransportReverse
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Spatial derivative convergence away from the singular time. The Cauchy
cutoff may depend on the distance of the time interval from zero. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {T : ℝ} {u : Wind} {v : ℕ → Wind}

theorem OneCont.restrict_set {s r : Set ℝ} (h : OneCont s u) (hs : r ⊆ s) :
    OneCont r u :=
  ⟨fun t ht => h.1 t (hs ht),
    fun t ht ε hε => (h.2 t (hs ht) ε hε).filter_mono (nhdsWithin_mono _ hs)⟩

theorem OneCont.of_positive_slabs (h : ∀ a ∈ Ioc 0 T, OneCont (Icc a T) u) :
    OneCont (Ioc 0 T) u := by
  refine ⟨fun t ht => (h t ht).1 t ⟨le_rfl,ht.2⟩, ?_⟩
  intro t ht ε hε
  obtain ⟨a,ha,ha'⟩ := exists_between ht.1
  have hc := h a ⟨ha,ha'.le.trans ht.2⟩
  apply (hc.2 t ⟨ha'.le,ht.2⟩ ε hε).filter_mono
  apply nhdsWithin_le_of_mem
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ha')]
    with r hr hr'
  exact ⟨hr',hr.2⟩

/-- Pointwise convergence of velocities identifies the uniform limits of
their derivatives on each closed slab away from zero. -/
theorem oneCont_positive_limit
    (h : ∀ n, OneCont (Icc 0 T) (v n))
    (hc : ∀ a ∈ Ioc 0 T, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N,
      ∀ t ∈ Icc a T, OneBound (v n t - v j t) ε)
    (hv : ∀ t ∈ Ioc 0 T, ∀ x, Tendsto (fun n => v n t x) atTop (𝓝 (u t x))) :
    OneCont (Ioc 0 T) u ∧
    (∀ t ∈ Ioc 0 T, ∀ x, Tendsto (fun n => fderiv ℝ (v n t) x) atTop
      (𝓝 (fderiv ℝ (u t) x))) ∧
    (∀ a ∈ Ioc 0 T, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ t ∈ Icc a T, OneBound (v n t - u t) ε) := by
  have hs (a : ℝ) (ha : a ∈ Ioc 0 T) : OneCont (Icc a T) u ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a T, ∀ x,
        ‖v n t x-u t x‖ ≤ ε ∧ ‖fderiv ℝ (v n t) x-fderiv ℝ (u t) x‖ ≤ ε := by
    have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1.le
    have hd (n : ℕ) (t : ℝ) (ht : t ∈ Icc a T) :=
      ((h n).1 t (hsub ht)).1.differentiable_one
    refine oneCont_of_pointwise (Icc a T) (fun n => (h n).restrict_set hsub) ?_
      (fun t ht => hv t ⟨ha.1.trans_le ht.1, ht.2⟩)
    intro ε hε
    obtain ⟨N,hN⟩ := hc a ha ε hε
    refine ⟨N, fun n hn j hj t ht x => ?_⟩
    have hb := hN n hn j hj t ht
    rw [← fderiv_sub (hd n t ht x) (hd j t ht x)]
    exact ⟨hb.1 x,hb.2 x⟩
  refine ⟨OneCont.of_positive_slabs (fun a ha => (hs a ha).1), ?_, ?_⟩
  · intro t ht x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := (hs t ht).2 (ε/2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dist_eq_norm]
    exact (hN n hn t ⟨le_rfl,ht.2⟩ x).2.trans_lt (half_lt_self hε)
  · intro a ha ε hε
    obtain ⟨N,hN⟩ := (hs a ha).2 ε hε
    refine ⟨N, fun n hn t ht => ⟨fun x => (hN n hn t ht x).1, fun x => ?_⟩⟩
    have hd := ((h n).1 t ⟨ha.1.le.trans ht.1,ht.2⟩).1.differentiable_one
    have hg := ((hs a ha).1.1 t ht).1.differentiable_one
    rw [fderiv_sub (hd x) (hg x)]
    exact (hN n hn t ht x).2

end LogEuler.Plane.Rough
