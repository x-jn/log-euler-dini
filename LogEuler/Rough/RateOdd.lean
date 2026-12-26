/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
public import LogEuler.Symmetry
import LogEuler.Differentiation
import LogEuler.Moments
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Odd-odd scalars, stagnation, and the central matrix. These spatial
identities require no uniqueness theorem for the evolution. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane

variable {m : ℝ → ℝ} {f : Field} {v : Point → Point}

theorem OddOdd.neg (h : OddOdd f) : OddOdd (-f) := by
  intro x y
  exact ⟨congrArg Neg.neg (h x y).1,congrArg Neg.neg (h x y).2⟩

theorem OddOdd.of_tendsto {g : ℕ → Field} (h : ∀ n, OddOdd (g n))
    (hl : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : OddOdd f := by
  intro x y
  exact ⟨tendsto_nhds_unique ((hl (-x,y)).congr'
      (Eventually.of_forall fun n => (h n x y).1)) (hl (x,y)).neg,
    tendsto_nhds_unique ((hl (x,-y)).congr'
      (Eventually.of_forall fun n => (h n x y).2)) (hl (x,y)).neg⟩

theorem Velocity.axes_of_odd (h : Velocity m f v) (ho : OddOdd f) (r : ℝ) :
    (v (0,r)).1 = 0 ∧ (v (r,0)).2 = 0 := by
  have he (b : Bool) (x : Point) : axisFlip b (v (axisFlip b x)) = v x := by
    have hv := h.reflect b
    rw [ho.reflect_eq b] at hv
    exact ((hv.2.2 x).2).trans (h.2.2 x).2.symm
  constructor
  · have hh := congrArg Prod.fst (he true (0,r))
    simp only [axisFlip_first,neg_zero] at hh
    linarith
  · have hh := congrArg Prod.snd (he false (r,0))
    simp only [axisFlip_second,neg_zero] at hh
    linarith

theorem Velocity.stagnation_of_odd (h : Velocity m f v) (ho : OddOdd f) : v 0 = 0 :=
  Prod.ext (h.axes_of_odd ho 0).1 (h.axes_of_odd ho 0).2

/-- A single diagonal entry determines both columns of the derivative. -/
theorem Velocity.central_of_odd (h : Velocity m f v) (ho : OddOdd f)
    (hm : SymbolBound m) (hr : Rapid f) {q : ℝ}
    (hq : (fderiv ℝ v 0 (0,1)).2 = q) :
    fderiv ℝ v 0 (1,0) = (-q,0) ∧ fderiv ℝ v 0 (0,1) = (0,q) := by
  have hM := hr.moments
  have hd := ((h.smooth_of_bound hm hM).differentiable (by simp) 0).hasFDerivAt
  have h₁ : HasDerivAt (fun x : ℝ => (v (x,0)).2) (fderiv ℝ v 0 (1,0)).2 0 :=
    hd.snd.comp_hasDerivAt (f := fun x : ℝ => (x,(0:ℝ))) 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
  have h₂ : HasDerivAt (fun y : ℝ => (v (0,y)).1) (fderiv ℝ v 0 (0,1)).1 0 :=
    hd.fst.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' 0))
  rw [show (fun x : ℝ => (v (x,0)).2) = fun _ => 0 from
    funext fun x => (h.axes_of_odd ho x).2] at h₁
  rw [show (fun y : ℝ => (v (0,y)).1) = fun _ => 0 from
    funext fun x => (h.axes_of_odd ho x).1] at h₂
  have he := h.divergence_of_bound hm hM 0
  rw [hq] at he
  exact ⟨Prod.ext (add_eq_zero_iff_eq_neg.mp he) (h₁.unique (hasDerivAt_const _ _)),
    Prod.ext (h₂.unique (hasDerivAt_const _ _)) hq⟩

end LogEuler.Plane
