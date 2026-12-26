/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Transport
public import LogEuler.Rough.CompletionBasic
import LogEuler.All.Window
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Reversing the time variable while negating both fields. The two signs in the spatial
flux cancel. Reversal exchanges the initial and terminal traces, including the open
endpoint for velocity gradient continuity. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane

theorem Velocity.neg {m : ℝ → ℝ} {f : Field} {v : Point → Point} (h : Velocity m f v) :
    Velocity m (-f) (-v) := by
  simpa only [sub_self, zero_sub] using (h.sub h).sub h

namespace Rough

variable {a b T : ℝ} {s s' : Set ℝ} {m : ℝ → ℝ} {f : Field} {θ : History}
  {u : Wind} {v : VectorField}

theorem InX.neg (h : InX a f) : InX a (-f) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,hb.neg⟩

theorem ZeroBound.neg (h : ZeroBound v b) : ZeroBound (-v) b := by
  intro x
  simpa only [Pi.neg_apply, norm_neg] using h x

theorem OneBound.neg (h : OneBound v b) : OneBound (-v) b := by
  refine ⟨h.1.neg, fun x => ?_⟩
  simpa only [fderiv_neg, norm_neg] using h.2 x

private theorem reverse_maps (T : ℝ) : MapsTo (fun t => T-t) (Icc 0 T) (Icc 0 T) :=
  fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

private theorem reverse_tendsto (hs : MapsTo (fun t => T-t) s' s) (t : ℝ) :
    Tendsto (fun r => T-r) (𝓝[s'] t) (𝓝[s] (T-t)) :=
  (continuous_const.sub continuous_id).continuousWithinAt.tendsto_nhdsWithin hs

theorem XCont.reverse_mapsTo (h : XCont a s θ) (hs : MapsTo (fun t => T-t) s' s) :
    XCont a s' (fun t => -θ (T-t)) := by
  refine ⟨fun t ht => (h.1 _ (hs ht)).neg, ?_⟩
  intro t ht ε hε
  filter_upwards [(reverse_tendsto hs t).eventually (h.2 _ (hs ht) ε hε)] with r hr
  rw [show -θ (T-r) - -θ (T-t) = -(θ (T-r) - θ (T-t)) by rw [neg_sub_neg, neg_sub]]
  exact hr.neg

theorem XCont.reverse (h : XCont a (Icc 0 T) θ) : XCont a (Icc 0 T) (fun t => -θ (T-t)) :=
  h.reverse_mapsTo (reverse_maps T)

theorem BCont.reverse_mapsTo (h : BCont s u) (hs : MapsTo (fun t => T-t) s' s) :
    BCont s' (fun t => -u (T-t)) := by
  constructor
  · intro t ht
    obtain ⟨hc,b,hb⟩ := h.1 _ (hs ht)
    exact ⟨hc.neg, b, hb.neg⟩
  intro t ht ε hε
  filter_upwards [(reverse_tendsto hs t).eventually (h.2 _ (hs ht) ε hε)] with r hr
  rw [show -u (T-r) - -u (T-t) = -(u (T-r) - u (T-t)) by rw [neg_sub_neg, neg_sub]]
  exact hr.neg

theorem BCont.reverse (h : BCont (Icc 0 T) u) : BCont (Icc 0 T) (fun t => -u (T-t)) :=
  h.reverse_mapsTo (reverse_maps T)

theorem OneCont.reverse_mapsTo (h : OneCont s u) (hs : MapsTo (fun t => T-t) s' s) :
    OneCont s' (fun t => -u (T-t)) := by
  constructor
  · intro t ht
    obtain ⟨hc,b,hb⟩ := h.1 _ (hs ht)
    exact ⟨hc.neg, b, hb.neg⟩
  intro t ht ε hε
  filter_upwards [(reverse_tendsto hs t).eventually (h.2 _ (hs ht) ε hε)] with r hr
  rw [show -u (T-r) - -u (T-t) = -(u (T-r) - u (T-t)) by rw [neg_sub_neg, neg_sub]]
  exact hr.neg

theorem OneCont.reverse (h : OneCont (Ioc 0 T) u) : OneCont (Ico 0 T) (fun t => -u (T-t)) :=
  h.reverse_mapsTo fun _ ht => ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩

theorem OneCont.reverse_closed (h : OneCont (Icc 0 T) u) :
    OneCont (Icc 0 T) (fun t => -u (T-t)) :=
  h.reverse_mapsTo (reverse_maps T)

/-- Negating both fields leaves the instantaneous spatial flux unchanged. -/
theorem flux_reverse (θ : History) (u : Wind) (T : ℝ) (φ : Field) (t : ℝ) :
    flux (fun s => -θ (T-s)) (fun s => -u (T-s)) φ t = flux θ u φ (T-t) := by
  funext x
  simp only [flux, Pi.neg_apply, map_neg, neg_mul_neg]

/-- Weak time reversal, including both endpoint identities. -/
theorem Transport.reverse (h : Transport T θ u) :
    Transport T (fun t => -θ (T-t)) (fun t => -u (T-t)) := by
  intro φ hφ
  obtain ⟨hi,hc,he⟩ := h φ hφ
  simp only [flux_reverse]
  refine ⟨fun s hs => hi _ (reverse_maps T hs),
    hc.comp (continuousOn_const.sub continuousOn_id) (reverse_maps T), ?_⟩
  intro t ht
  have ht' := reverse_maps T ht
  have hT : T ∈ Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
  let q : ℝ → ℝ := fun s => ∫ x, flux θ u φ s x
  have ha : IntervalIntegrable q volume 0 (T-t) :=
    (hc.mono (Icc_subset_Icc_right ht'.2)).intervalIntegrable_of_Icc ht'.1
  have hb : IntervalIntegrable q volume (T-t) T :=
    (hc.mono (Icc_subset_Icc_left ht'.1)).intervalIntegrable_of_Icc ht'.2
  simp only [Pi.neg_apply, neg_mul, integral_neg, sub_zero]
  rw [intervalIntegral.integral_comp_sub_left q T, sub_zero, he (T-t) ht', he T hT,
    ← intervalIntegral.integral_add_adjacent_intervals ha hb]
  ring

/-- The new initial trace is the negative of the old terminal trace. No positive-time
velocity derivative or Lagrangian hypothesis enters this step. -/
theorem Solves.reverse (h : Solves m a f T θ u) :
    Solves m a (-θ T) T (fun t => -θ (T-t)) (fun t => -u (T-t)) := by
  obtain ⟨hT,-,hθ,hu,hv,htr⟩ := h
  exact ⟨hT, by simp, hθ.reverse, hu.reverse,
    fun t ht => (hv _ (reverse_maps T ht)).neg, htr.reverse⟩

end Rough
end LogEuler.Plane
