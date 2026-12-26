/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ReferenceWeak
public import LogEuler.Rough.WeakForm

/-! Restriction of weak solutions and recovery of both endpoint traces.
A countable dense set of interior times suffices to obtain equality
at every time on a single full-measure set of frequencies. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

namespace Weak

variable {m : ℝ → ℝ} {p S T : ℝ} {g h : Path} {f : Field}

/-- Restricting time preserves joint measurability of the zero extension
and the same Euler bound. -/
theorem Class.restrict (hg : Class p S g) (hT : T ≤ S) : Class p T g := by
  have hs : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT
  refine ⟨?_, ae_restrict_of_ae_restrict_of_subset hs hg.2.1, hg.2.2.1.mono_set hs, ?_⟩
  · have he : Function.uncurry ((Icc 0 T).indicator g) =
        (Icc 0 T ×ˢ (univ : Set Point)).indicator (Function.uncurry ((Icc 0 S).indicator g)) := by
      funext z
      by_cases hz : z.1 ∈ Icc 0 T
      · simp [Function.uncurry, hz, hs hz]
      · simp [Function.uncurry, hz]
    rw [he]
    exact hg.1.indicator (measurableSet_Icc.prod MeasurableSet.univ)
  · intro hp
    obtain ⟨B,hB⟩ := hg.2.2.2 hp
    exact ⟨B,ae_restrict_of_ae_restrict_of_subset hs hB⟩

theorem Solution.restrict (hg : Solution m p S f g) (hT : 0 < T) (hTS : T ≤ S) :
    Solution m p T f g := by
  have hs : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hTS
  refine ⟨hT, hg.2.1.restrict hTS, ae_restrict_of_ae_restrict_of_subset hs hg.2.2.1, ?_⟩
  filter_upwards [hg.2.2.2] with k hk
  exact ⟨hk.1.mono_set hs,fun t ht => hk.2 t (hs ht)⟩

theorem dynamics.continuousOn {F : Spec} (hg : dynamics m S g F) :
    ∀ᵐ k ∂volume, ContinuousOn (fun t => g t k) (Icc 0 S) := by
  filter_upwards [hg] with k hk
  apply ((continuousOn_const (c := F k)).add
    (intervalIntegral.continuousOn_primitive (μ := volume) hk.1)).congr
  intro t ht
  simpa only [Pi.add_apply, intervalIntegral.integral_of_le ht.1] using hk.2 t ht

/-- The common exceptional set is independent of time, including the endpoints.
No pointwise time continuity was required in the weak class. -/
theorem dynamics.eqOn_of_interior {F G : Spec} (hg : dynamics m S g F)
    (hh : dynamics m S h G) (hS : 0 < S)
    (he : ∀ t ∈ Ioo 0 S, g t =ᵐ[volume] h t) :
    ∀ᵐ k ∂volume, EqOn (fun t => g t k) (fun t => h t k) (Icc 0 S) := by
  obtain ⟨D,hD,hsub,hd⟩ := TopologicalSpace.exists_countable_dense_subset (Ioo 0 S)
  have hd' : Icc 0 S ⊆ closure D := by
    rw [← closure_Ioo hS.ne]
    exact closure_minimal hd isClosed_closure
  have htimes : ∀ᵐ k ∂volume, ∀ t ∈ D, g t k = h t k :=
    (ae_ball_iff hD).mpr fun t ht => he t (hsub ht)
  filter_upwards [hg.continuousOn, hh.continuousOn, htimes] with k hc hc' he'
  have hD' : EqOn (fun t => g t k) (fun t => h t k) D := fun t ht => he' t ht
  exact hD'.of_subset_closure hc hc' (hsub.trans Ioo_subset_Icc_self) hd'

/-- Uniqueness on every strictly shorter slab identifies the trace at
the final time by the integral equation for each frequency. -/
theorem uniqueTrace_of_lt {a : ℝ} {θ : History} {u : Wind}
    (hm : good m p) (hs : Solves m a f S θ u)
    (hu : ∀ t ∈ Ioo (0:ℝ) S, UniqueTrace m p t f θ) : UniqueTrace m p S f θ := by
  have hr := reference_solution hm.1 hm.2 hs
  refine ⟨hr, fun g hg => ?_⟩
  have he (t : ℝ) (ht : t ∈ Ioo 0 S) : g t =ᵐ[volume] spec (θ t) :=
    (hu t ht).2 g (hg.restrict ht.1 ht.2.le) t ⟨ht.1.le, le_rfl⟩
  have hall := hg.2.2.2.eqOn_of_interior hr.2.2.2 hs.1 he
  intro t ht
  filter_upwards [hall] with k hk
  exact hk ht

end Weak

end LogEuler.Plane.Rough
