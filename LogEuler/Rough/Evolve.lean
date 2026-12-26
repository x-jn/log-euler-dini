/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.EvolveSingle
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Stability of the full gradient and Hessian equations along two
independent trajectories. All fields are evaluated at their respective
particle positions, with no regularity condition on the flow as a map
of labels. The two symbols can differ. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

variable {m n : ℝ → ℝ} {f g : Field} {T t : ℝ} {θ η : History}
  {u v : ℝ → Point → Point} {X Y : ℝ → Point}

/-- Joint smoothness of the spatial jets up to the time faces. In
particular the Hessians in the two-path estimate are continuous in
position and time with values in the space of bilinear maps. -/
theorem smooth_iterated_space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → Point → E} (hT : 0 < T)
    (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ)) (r : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun s => iteratedFDeriv ℝ r (A s)))
      (Icc 0 T ×ˢ univ) := by
  induction r generalizing E with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Point E).symm.contDiff.comp_contDiffOn h
  | succ r ih =>
    have hd := ih (smooth_space hT h)
    let L := (continuousMultilinearCurryRightEquiv' ℝ r Point E).symm
    refine (L.contDiff.comp_contDiffOn hd).congr ?_
    rintro ⟨s,x⟩ _
    exact iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := A s) (x := x)

theorem grad_pair (h : Closed m f T θ u) (k : Closed n g T η v)
    (hX : Characteristic u T X) (hY : Characteristic v T Y) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => fderiv ℝ (θ s) (X s) - fderiv ℝ (η s) (Y s))
      (gradSource (fderiv ℝ (θ t) (X t)) (fderiv ℝ (u t) (X t)) -
        gradSource (fderiv ℝ (η t) (Y t)) (fderiv ℝ (v t) (Y t))) t :=
  (grad_along h hX ht).sub (grad_along k hY ht)

private theorem derivative_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} {P Q : E} (h : HasDerivAt F P t) (k : HasDerivAt G Q t) :
    HasDerivAt (fun s => F s - G s) (P-Q) t := h.sub k

theorem hess_pair (h : Closed m f T θ u) (k : Closed n g T η v)
    (hX : Characteristic u T X) (hY : Characteristic v T Y) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => fderiv ℝ (fderiv ℝ (θ s)) (X s) -
      fderiv ℝ (fderiv ℝ (η s)) (Y s))
      (hessSource (fderiv ℝ (θ t) (X t)) (fderiv ℝ (fderiv ℝ (θ t)) (X t))
        (fderiv ℝ (u t) (X t)) (fderiv ℝ (fderiv ℝ (u t)) (X t)) -
      hessSource (fderiv ℝ (η t) (Y t)) (fderiv ℝ (fderiv ℝ (η t)) (Y t))
        (fderiv ℝ (v t) (Y t)) (fderiv ℝ (fderiv ℝ (v t)) (Y t))) t := by
  refine derivative_sub (F := fun s => fderiv ℝ (fderiv ℝ (θ s)) (X s))
    (G := fun s => fderiv ℝ (fderiv ℝ (η s)) (Y s)) ?_ ?_
  · exact hess_along h hX ht
  · exact hess_along k hY ht

private theorem pair_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D : E} {F G : ℝ → E} {r : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hF : ContinuousOn F (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (h₁ : A-B = ∫ s in (0:ℝ)..t, F s) (h₂ : C-D = ∫ s in (0:ℝ)..t, G s)
    (hr : ContinuousOn r (Icc 0 T)) (hb : ∀ s, ‖F s - G s‖ ≤ r s) :
    ‖A-C‖ ≤ ‖B-D‖ + ∫ s in (0:ℝ)..t, r s := by
  have hF' : IntervalIntegrable F volume 0 t :=
    (hF.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hG' : IntervalIntegrable G volume 0 t :=
    (hG.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have he : A-C = (B-D) + ∫ s in (0:ℝ)..t, F s - G s := by
    rw [intervalIntegral.integral_sub hF' hG', ← h₁, ← h₂]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s _ => hb s)
      ((hr.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)))

theorem grad_pair_le (h : Closed m f T θ u) (k : Closed n g T η v)
    (hX : Characteristic u T X) (hY : Characteristic v T Y) (ht : t ∈ Icc 0 T) :
    ‖fderiv ℝ (θ t) (X t) - fderiv ℝ (η t) (Y t)‖ ≤
    ‖fderiv ℝ f (X 0) - fderiv ℝ g (Y 0)‖ +
      ∫ s in (0:ℝ)..t,
        ‖fderiv ℝ (u s) (X s)‖ * ‖fderiv ℝ (θ s) (X s) - fderiv ℝ (η s) (Y s)‖ +
        ‖fderiv ℝ (u s) (X s) - fderiv ℝ (v s) (Y s)‖ * ‖fderiv ℝ (η s) (Y s)‖ := by
  have hG := grad_path_continuous h.1 h.2.2.1 hX.1
  have hB := grad_path_continuous h.1 h.2.2.2.1 hX.1
  have hG' := grad_path_continuous k.1 k.2.2.1 hY.1
  have hB' := grad_path_continuous k.1 k.2.2.2.1 hY.1
  refine pair_bound ht (gradSource_continuous h hX) (gradSource_continuous k hY)
    (grad_integral h hX ht) (grad_integral k hY ht) ?_ (fun _ => gradSource_diff_le _ _ _ _)
  exact (hB.norm.mul (hG.sub hG').norm).add ((hB.sub hB').norm.mul hG'.norm)

/-- At distinct particle positions the terms with velocity Hessians
only require products of first and second derivatives. No modulus of the
transported scalar Hessian at an intermediate spatial point is used. -/
theorem hess_pair_le (h : Closed m f T θ u) (k : Closed n g T η v)
    (hX : Characteristic u T X) (hY : Characteristic v T Y) (ht : t ∈ Icc 0 T) :
    ‖iteratedFDeriv ℝ 2 (θ t) (X t) - iteratedFDeriv ℝ 2 (η t) (Y t)‖ ≤
    ‖iteratedFDeriv ℝ 2 f (X 0) - iteratedFDeriv ℝ 2 g (Y 0)‖ +
      ∫ s in (0:ℝ)..t,
        (2 * ‖fderiv ℝ (u s) (X s)‖ *
          ‖iteratedFDeriv ℝ 2 (θ s) (X s) - iteratedFDeriv ℝ 2 (η s) (Y s)‖ +
        ‖fderiv ℝ (θ s) (X s) - fderiv ℝ (η s) (Y s)‖ * ‖iteratedFDeriv ℝ 2 (u s) (X s)‖) +
        (2 * ‖fderiv ℝ (u s) (X s) - fderiv ℝ (v s) (Y s)‖ * ‖iteratedFDeriv ℝ 2 (η s) (Y s)‖ +
        ‖fderiv ℝ (η s) (Y s)‖ *
          ‖iteratedFDeriv ℝ 2 (u s) (X s) - iteratedFDeriv ℝ 2 (v s) (Y s)‖) := by
  simp only [norm_hess_diff, norm_hess]
  have hG := grad_path_continuous h.1 h.2.2.1 hX.1
  have hH := hess_path_continuous h.1 h.2.2.1 hX.1
  have hB := grad_path_continuous h.1 h.2.2.2.1 hX.1
  have hJ := hess_path_continuous h.1 h.2.2.2.1 hX.1
  have hG' := grad_path_continuous k.1 k.2.2.1 hY.1
  have hH' := hess_path_continuous k.1 k.2.2.1 hY.1
  have hB' := grad_path_continuous k.1 k.2.2.2.1 hY.1
  have hJ' := hess_path_continuous k.1 k.2.2.2.1 hY.1
  have hc := continuousOn_const (s := Icc 0 T) (c := (2:ℝ))
  refine pair_bound (E := Point →L[ℝ] Point →L[ℝ] ℝ) ht
    (hessSource_continuous h hX) (hessSource_continuous k hY)
    (hess_integral h hX ht) (hess_integral k hY ht) ?_ ?_
  · exact (((hc.mul hB.norm).mul (hess_cont_norm_diff hH hH')).add
      ((hG.sub hG').norm.mul (hess_cont_norm hJ))).add
      (((hc.mul (hB.sub hB').norm).mul (hess_cont_norm hH')).add (hG'.norm.mul (hess_cont_norm_diff hJ hJ')))
  · intro s
    exact hessSource_diff_le _ _ _ _ _ _ _ _

end LogEuler.Plane.Rough
