/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.EvolveEquation

/-! Operator-norm bounds for the sources in the gradient and Hessian
transport equations and for their differences at two particle positions. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

section Norms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_iso_diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (x y : E) : ‖e x - e y‖ = ‖x-y‖ := by
  rw [← map_sub, LinearIsometryEquiv.norm_map]

private theorem iter_diff_succ (n : ℕ) (f g : Point → E) (x y : Point) :
    ‖iteratedFDeriv ℝ (n+1) f x - iteratedFDeriv ℝ (n+1) g y‖ =
    ‖iteratedFDeriv ℝ n (fderiv ℝ f) x - iteratedFDeriv ℝ n (fderiv ℝ g) y‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right (f := g)]
  exact norm_iso_diff (continuousMultilinearCurryRightEquiv' ℝ n Point E).symm
    (iteratedFDeriv ℝ n (fderiv ℝ f) x) (iteratedFDeriv ℝ n (fderiv ℝ g) y)

private theorem iter_diff_zero (f g : Point → E) (x y : Point) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g y‖ = ‖f x - g y‖ :=
  norm_iso_diff (continuousMultilinearCurryFin0 ℝ Point E).symm (f x) (g y)

/-- Conversion from the twice iterated linear differential to Mathlib's
bilinear norm works also for differences at distinct base points. -/
theorem norm_hess_diff (f g : Point → E) (x y : Point) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 g y‖ =
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) y‖ := by
  exact (iter_diff_succ 1 f g x y).trans
    ((iter_diff_succ 0 (fderiv ℝ f) (fderiv ℝ g) x y).trans
      (iter_diff_zero (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) x y))

theorem norm_hess (f : Point → E) (x : Point) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

end Norms

section Algebra

variable (G G' : Point →L[ℝ] ℝ) (H H' : Point →L[ℝ] Point →L[ℝ] ℝ)
  (B B' : Point →L[ℝ] Point) (J J' : Point →L[ℝ] Point →L[ℝ] Point)

theorem gradSource_le : ‖gradSource G B‖ ≤ ‖B‖ * ‖G‖ := by
  rw [gradSource, norm_neg, mul_comm]
  exact G.opNorm_comp_le B

theorem hessSource_le :
    ‖hessSource G H B J‖ ≤ 2 * ‖B‖ * ‖H‖ + ‖G‖ * ‖J‖ := by
  let L := ContinuousLinearMap.compL ℝ Point Point ℝ
  have hg : ‖L G‖ ≤ ‖G‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun _ => G.opNorm_comp_le _)
  have hb : ‖L.flip B‖ ≤ ‖B‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro g
    exact (g.opNorm_comp_le B).trans_eq (mul_comm _ _)
  change ‖-((L G).comp J + (L.flip B).comp H) - H.comp B‖ ≤ _
  refine (norm_sub_le (-((L G).comp J + (L.flip B).comp H)) (H.comp B)).trans ?_
  rw [norm_neg ((L G).comp J + (L.flip B).comp H)]
  have h₁ := ((L G).opNorm_comp_le J).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have h₂ := ((L.flip B).opNorm_comp_le H).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  refine (add_le_add ((norm_add_le ((L G).comp J) ((L.flip B).comp H)).trans (add_le_add h₁ h₂))
    (H.opNorm_comp_le B)).trans_eq ?_
  ring

theorem gradSource_diff_le :
    ‖gradSource G B - gradSource G' B'‖ ≤
      ‖B‖ * ‖G-G'‖ + ‖B-B'‖ * ‖G'‖ := by
  have h : gradSource G B - gradSource G' B' =
      gradSource (G-G') B + gradSource G' (B-B') := by
    apply ContinuousLinearMap.ext
    intro a
    simp [gradSource]
    abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (gradSource_le _ _) (gradSource_le _ _))

theorem hessSource_diff_le :
    ‖hessSource G H B J - hessSource G' H' B' J'‖ ≤
      (2 * ‖B‖ * ‖H-H'‖ + ‖G-G'‖ * ‖J‖) +
      (2 * ‖B-B'‖ * ‖H'‖ + ‖G'‖ * ‖J-J'‖) := by
  have h : hessSource G H B J - hessSource G' H' B' J' =
      hessSource (G-G') (H-H') B J + hessSource G' H' (B-B') (J-J') := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    simp [hessSource_apply]
    abel
  rw [h]
  exact (norm_add_le (hessSource (G-G') (H-H') B J) (hessSource G' H' (B-B') (J-J'))).trans
    (add_le_add (hessSource_le _ _ _ _) (hessSource_le _ _ _ _))

end Algebra

end LogEuler.Plane.Rough
