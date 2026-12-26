/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.EnvelopeIntegral
public import LogEuler.Rough.EnvelopeEnergy

/-! Uniform propagation of the full Sobolev bound through a closed slab.
The initial budgets and horizon are fixed before choosing the solution. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough
open Saddle

variable {T t b B S a p K : ℝ} {m : ℝ → ℝ} {u : Wind} {Φ : Flow} {f : Field} {θ : History}

/-- The absolute Fubini estimate after pulling a space-time source
back to the common initial label space. -/
theorem along_fubini {F : History} {D : ℝ → ℝ} (hf : Tracks u S Φ) (hv : Area Φ S)
    (ht : t ∈ Icc 0 S) (hc : ContinuousOn (Function.uncurry F) (Icc 0 S ×ˢ univ))
    (hn : ∀ s ∈ Icc 0 S, ∀ x, 0 ≤ F s x) (hi : ∀ s ∈ Icc 0 S, Integrable (F s))
    (hD : ContinuousOn D (Icc 0 S)) (hb : ∀ s ∈ Icc 0 S, (∫ x, F s x) ≤ D s) :
    Integrable (fun x => ∫ s in (0:ℝ)..t, F s (Φ 0 x s)) ∧
      (∫ x, ∫ s in (0:ℝ)..t, F s (Φ 0 x s)) ≤ ∫ s in (0:ℝ)..t, D s := by
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, ht.1.trans ht.2⟩
  refine slab_fubini (F := fun s x => F s (Φ 0 x s)) ht ?_
    (fun s hs x => hn s hs _) ?_ hD ?_
  · exact hc.comp (f := fun z : ℝ × Point => (z.1,Φ 0 z.2 z.1))
      (continuousOn_fst.prodMk (track_joint hf h0))
      (fun _ hx => ⟨hx.1, mem_univ _⟩)
  · intro s hs
    exact ((Dipole.pull_meas hf hv h0 hs).integrable_comp
      (hi s hs).aestronglyMeasurable).mpr (hi s hs)
  · intro s hs
    exact (Dipole.pull_int hf hv h0 hs (F s)).trans_le (hb s hs)

namespace Envelope

theorem total_evolution {D : ℝ → ℝ} (h : Closed m f S θ u) (hf : Tracks u S Φ)
    (hv : Area Φ S) (hD : ContinuousOn D (Icc 0 S))
    (hs : ∀ s ∈ Icc 0 S, Integrable (source (θ s) (u s)) ∧
      (∫ x, source (θ s) (u s) x) ≤ D s)
    (ht : t ∈ Icc 0 S) :
    total (θ t) ≤ total f + ∫ s in (0:ℝ)..t, D s := by
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl, h.1.le⟩
  have hr : Rapid f := by
    rw [← h.2.1]
    exact h.rapid_at h0
  have hi := density_integrable (h.rapid_at ht)
  have hp := ((Dipole.pull_meas hf hv h0 ht).integrable_comp hi.aestronglyMeasurable).mpr hi
  have ha := along_fubini (F := fun s => source (θ s) (u s)) hf hv ht (source_continuous h)
    (fun s _ => source_nonneg (θ s) (u s)) (fun s hs' => (hs s hs').1)
    hD (fun s hs' => (hs s hs').2)
  rw [total, ← Dipole.pull_int hf hv h0 ht]
  refine (integral_mono hp ((density_integrable hr).add ha.1) ?_).trans ?_
  · intro x
    obtain ⟨hx,he⟩ := hf.1 0 h0 x
    have ht' := along h hx ht
    rw [he] at ht'
    exact ht'
  · simp only [Pi.add_apply]
    rw [integral_add (density_integrable hr) ha.1]
    exact add_le_add le_rfl ha.2

/-- A linear integral estimate for the Sobolev bound. The scalar mass is fixed
and the same energy is used in the cost on the right. -/
theorem growth (h : Closed m f S θ u) (hf : Tracks u S Φ) (hv : Area Φ S)
    (hh : SobBound f b) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hl : ∀ s ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (u s) x‖ ≤ B)
    (hc : ∀ s ∈ Icc 0 S, Cost (θ s) (u s) (K*B*(b+total (θ s))))
    (ht : t ∈ Icc 0 S) :
    b + total (θ t) ≤ exp (((2+K)*B)*t)*(3*b) := by
  let Y := fun r => b + total (θ r)
  have hY : ContinuousOn Y (Icc 0 S) := continuousOn_const.add (total_continuous h)
  have hb := hh.nonneg
  have hs (s : ℝ) (hs : s ∈ Icc 0 S) :
      Integrable (source (θ s) (u s)) ∧
      (∫ x, source (θ s) (u s) x) ≤ (2+K)*B * Y s := by
    have hm : Continuous (source (θ s) (u s)) :=
      (source_continuous h).comp_continuous (f := fun x => (s,x)) (by fun_prop)
        (fun _ => ⟨hs, mem_univ _⟩)
    have hp := source_bound (h.rapid_at hs) hm (hl s hs) (hc s hs)
    refine ⟨hp.1, hp.2.trans ?_⟩
    unfold Y
    linarith only [mul_nonneg hB hb]
  refine integral_gronwall (Y := Y) hY (by positivity) ?_ ht
  intro s hs'
  have hr : Rapid f := by
    rw [← h.2.1]
    exact h.rapid_at ⟨le_rfl,h.1.le⟩
  have hv' := total_evolution (D := fun r => (2+K)*B * Y r) h hf hv
    (continuousOn_const.mul hY) hs hs'
  change b + total (θ s) ≤ _
  linarith only [total_le hr hh, hv']

end Envelope

open Envelope

/-- Uniform Sobolev control for all slabs up to the prescribed horizon.
The same scalar bound applies at orders zero, one and two. -/
theorem double_envelope (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1) (b T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {S : ℝ} {θ : History} {u : Wind},
      Closed (doublePower p) f S θ u → S ≤ T → ModBound a f b → SobBound f b →
      ∀ t ∈ Icc 0 S, SobBound (θ t) C := by
  obtain ⟨B,hB,hbud⟩ := double_budget hp hpa ha b T
  obtain ⟨K,hK,hcost⟩ := double_cost hp (hpa.trans ha)
  refine ⟨1 + exp (((2+K)*B)*T)*(3*|b|), by positivity, ?_⟩
  intro f S θ u h hST hm hs t ht
  have hb := hs.nonneg
  have hl : (∫ x, |f x|) ≤ b := by simpa only [Real.norm_eq_abs] using hs.l1.2
  have hd := hbud h hST hm hl
  have hS (s : ℝ) (hs : s ∈ Icc 0 S) : SobBound (θ s) (b + total (θ s)) := by
    refine sob_of_total (h.rapid_at hs) hb ?_
    simp only [Real.norm_eq_abs, h.mass_of_symbol (SymbolBound.doublePower_bound hp) hs]
    exact hl
  have hc (s : ℝ) (hs : s ∈ Icc 0 S) :
      Cost (θ s) (u s) (K*B*(b + total (θ s))) :=
    hcost (h.rapid_at hs) (h.2.2.2.2.2 s hs).2.1
      ((hd s hs).1.of_le_exp (hp.trans hpa)) (hS s hs)
  obtain ⟨Φ,hf⟩ := tracks h hB.le (fun s hs => (hd s hs).2.2.1)
  have hv := double_area hp (hpa.trans ha) h hf
  have hg := growth h hf hv hs hB.le hK.le (fun s hs x => ((hd s hs).2.1 x).2) hc ht
  refine (hS t ht).mono (hg.trans ?_)
  rw [abs_of_nonneg hb]
  exact le_add_of_nonneg_of_le zero_le_one (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hST) (by positivity))) (by positivity))

end LogEuler.Plane.Rough
