/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakZero
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.DenseEmbedding

/-! Equality of weak Fourier paths outside one frequency-null set. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace LogEuler.Plane.Rough.Weak

variable {m : ℝ → ℝ} {p S : ℝ} {f : Field} {g h : Path}

/-- Intersect the full-measure sets at a countable dense set of times
and use the time primitive for almost every frequency. -/
theorem simultaneous_of_same (hg : Solution m p S f g) (hh : Solution m p S f h)
    (he : ∀ t ∈ Icc 0 S, g t =ᵐ[volume] h t) :
    ∀ᵐ k ∂volume, ∀ t ∈ Icc 0 S, g t k = h t k := by
  let T := Icc (0 : ℝ) S
  let _ : Nonempty T := ⟨⟨0, left_mem_Icc.mpr hg.1.le⟩⟩
  let d := TopologicalSpace.denseSeq T
  have ha : ∀ᵐ k ∂volume, ∀ n, g (d n).1 k = h (d n).1 k :=
    ae_all_iff.mpr fun n => he _ (d n).2
  filter_upwards [ha, delta_dynamics hg hh] with k hk hd
  have hc : ContinuousOn (fun t => (g-h) t k) T := by
    refine (intervalIntegral.continuousOn_primitive hd.1).congr ?_
    intro t ht
    exact (hd.2 t ht).trans (intervalIntegral.integral_of_le ht.1)
  have hc' : Continuous (fun t : T => (g-h) t.1 k) :=
    continuousOn_iff_continuous_domRestrict.mp hc
  have hz : (fun t : T => (g-h) t.1 k) = fun _ => (0 : ℂ) :=
    (TopologicalSpace.denseRange_denseSeq T).equalizer hc' continuous_const
      (funext fun n => sub_eq_zero.mpr (hk n))
  intro t ht
  exact sub_eq_zero.mp (show g t k - h t k = 0 from congrFun hz ⟨t,ht⟩)

/-- The relative-energy hypotheses give equality at all times outside
a single null set of frequencies. -/
theorem simultaneous_of_rate (hm : good m p) (hg : Solution m p S f g) (hh : Solution m p S f h)
    (hi : Integrable (Function.uncurry fun t k =>
      Q m p k * ‖deltaRhs m g h t k‖ * ‖(g-h) t k‖)
      ((volume.restrict (Icc 0 S)).prod volume))
    {L : ℝ → ℝ} (hL : IntegrableOn L (Icc 0 S))
    (hn : ∀ᵐ t ∂volume.restrict (Icc 0 S), 0 ≤ L t)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 S),
      |timeRate (Q m p) (deltaRhs m g h) (g-h) t| ≤ L t * energy (Q m p) ((g-h) t)) :
    ∀ᵐ k ∂volume, ∀ t ∈ Icc 0 S, g t k = h t k :=
  simultaneous_of_same hg hh (same_of_rate hm hg hh hi hL hn hb)

end LogEuler.Plane.Rough.Weak

