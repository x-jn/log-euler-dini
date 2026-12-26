/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertExistContinuity
public import LogEuler.Rough.InsertSymmetry
import LogEuler.Stability.Slab
import LogEuler.Powers
import Mathlib.Analysis.Calculus.MeanValue

/-! Full smooth time slab for the insertion. The strict velocity improvement
first controls every existing prefix, then gives a uniform scalar slope cap
for the continuation theorem. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U : ℝ} {f g : Field} {θ ψ : History} {u v : Wind}

/-- Any smooth solution of the perturbed equation on a prefix satisfies
the strict improvement at every time, including time zero. -/
theorem bound_on_prefix (hm : Enhanced m) (he : Exterior m T f θ u)
    (hstep : ∀ {U S : ℝ} {ψ : History} {v : Wind} {Φ : Saddle.Flow},
      Trial m T f g u U S ψ v Φ → OneBound (v S - u S) (3/2))
    (h : Closed m (f+g) U ψ v) (hUT : U ≤ T) :
    ∀ t ∈ Icc 0 U, OneBound (v t-u t) (3/2) := by
  obtain ⟨Φ,hΦ,hA⟩ := tracks_area hm h
  refine one_bootstrap hUT (smooth_onecont hm.symb he.1) (smooth_onecont hm.symb h) h.1 ?_
  exact fun s hs hb => hstep (U := U) (S := s) (ψ := ψ) (v := v) (Φ := Φ)
    ⟨h,hUT,hs,hΦ,hA,hb⟩

/-- The constant depends on the reference velocity and the initial slope.
No norm of the unknown perturbed solution enters the cap. -/
theorem cap_on_prefix (hm : Enhanced m) (he : Exterior m T f θ u) (hg : Rapid (f+g))
    (hstep : ∀ {U S : ℝ} {ψ : History} {v : Wind} {Φ : Saddle.Flow},
      Trial m T f g u U S ψ v Φ → OneBound (v S - u S) (3/2)) :
    ∃ D : ℝ, ∀ {U : ℝ} {ψ : History} {v : Wind}, Closed m (f+g) U ψ v → U ≤ T →
      ∀ t ∈ Icc 0 U, slope (ψ t) ≤ D := by
  obtain ⟨L,hL,hsep⟩ := hm.separates he.1
  let M := slope (f+g)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg.le_slope 0)
  have hA : 0 ≤ 3/2+L := by positivity
  refine ⟨M * exp ((3/2+L)*T),?_⟩
  intro U ψ v h hUT
  have hb := bound_on_prefix hm he hstep h hUT
  have hlip (s : ℝ) (hs : s ∈ Icc 0 U) (x y : Point) :
      ‖v s x - v s y‖ ≤ (3/2+L) * ‖x-y‖ := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans hUT⟩
    have hd : Differentiable ℝ (v s-u s) :=
      ((smooth_onecont hm.symb h).1 s hs).1.differentiable_one.sub
        ((smooth_onecont hm.symb he.1).1 s hs').1.differentiable_one
    have h1 : ‖(v s-u s) x - (v s-u s) y‖ ≤ 3/2 * ‖x-y‖ :=
      (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hd z) (fun z _ => (hb s hs).2 z) (mem_univ y) (mem_univ x)
    rw [add_mul,show v s x - v s y = ((v s-u s) x - (v s-u s) y) + (u s x-u s y)
      by simp only [Pi.sub_apply]; abel]
    exact (norm_add_le _ _).trans (add_le_add h1 (hsep s hs' x y))
  intro t ht
  exact (slope_le (h.gradient_growth hM hA hg.le_slope hlip t ht)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ht.2.trans hUT) hA)) hM)

/-- A strict endpoint gain on every admissible test implies existence
on the entire prescribed interval of a smooth solution and an area-preserving
tracking flow satisfying the test. -/
theorem exists_trial (hm : Enhanced m) (he : Exterior m T f θ u) (hg : Rapid (f+g))
    (hstep : ∀ {U S : ℝ} {ψ : History} {v : Wind} {Φ : Saddle.Flow},
      Trial m T f g u U S ψ v Φ → OneBound (v S - u S) (3/2)) :
    ∃ ψ v Φ, Trial m T f g u T T ψ v Φ := by
  have hlc : Local m ∧ Continues m := by
    obtain ⟨p,hp,rfl|rfl⟩ := hm
    · exact logPower_theory hp
    · exact doublePower_theory hp
  obtain ⟨_,hcap⟩ := cap_on_prefix hm he hg hstep
  obtain ⟨ψ,v,h⟩ := exists_closed_of_cap hlc.1 hlc.2 hg he.1.1 hcap
  obtain ⟨Φ,hΦ,hA⟩ := tracks_area hm h
  refine ⟨ψ,v,Φ,h,le_rfl,⟨h.1.le,le_rfl⟩,hΦ,hA,?_⟩
  intro t ht
  have hb := bound_on_prefix hm he hstep h le_rfl t ⟨ht.1.le,ht.2⟩
  exact ⟨fun x => (hb.1 x).trans (by norm_num),fun x => (hb.2 x).trans (by norm_num)⟩

end LogEuler.Plane.Rough.Insert
