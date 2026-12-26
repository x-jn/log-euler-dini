/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.TransportReverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Time reversal of the smooth approximations, with the original one-sided
time derivative at both faces of the closed slab. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane

theorem Closed.reverse {m : ℝ → ℝ} {f : Field} {T : ℝ} {θ : History}
    {u : ℝ → Point → Point} (h : Closed m f T θ u) :
    Closed m (-θ T) T (fun t => -θ (T-t)) (fun t => -u (T-t)) := by
  let r := fun t : ℝ => T-t
  let F := fun z : ℝ × Point => (r z.1,z.2)
  have hr : MapsTo r (Icc 0 T) (Icc 0 T) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hF : MapsTo F (Icc 0 T ×ˢ (univ : Set Point)) (Icc 0 T ×ˢ univ) :=
    fun _ hz => ⟨hr hz.1,mem_univ _⟩
  have hd : ContDiff ℝ ∞ F := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  refine ⟨h.1, by simp, (h.2.2.1.comp hd.contDiffOn hF).neg,
    (h.2.2.2.1.comp hd.contDiffOn hF).neg, ?_, ?_⟩
  · intro a b
    obtain ⟨C,hC⟩ := h.2.2.2.2.1 a b
    refine ⟨C, fun t ht x => ?_⟩
    rw [iteratedFDeriv_neg_apply,norm_neg]
    exact hC _ (hr ht) x
  intro t ht
  obtain ⟨hc,hv,he⟩ := h.2.2.2.2.2 _ (hr ht)
  refine ⟨hc.neg, hv.neg, ?_⟩
  intro x
  have dr : HasDerivWithinAt r (-1) (Icc 0 T) t := by
    have hr' := (hasDerivAt_const t T).sub (hasDerivAt_id t)
    rw [zero_sub] at hr'
    exact hr'.hasDerivWithinAt
  have dy := ((he x).comp t dr hr).neg
  change HasDerivWithinAt (-((fun s => θ s x) ∘ r))
    (-(fderiv ℝ (-θ (r t)) x ((-u (r t)) x))) (Icc 0 T) t
  rw [fderiv_neg, Pi.neg_apply]
  change HasDerivWithinAt _ (-(-fderiv ℝ (θ (r t)) x (-(u (r t) x)))) _ _
  simpa only [map_neg, neg_neg, mul_neg_one] using dy

end LogEuler.Plane
