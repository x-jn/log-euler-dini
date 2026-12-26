/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.EvolveAlgebra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Endpoint identities and estimates for the pulled-back derivatives
of a smooth scalar on a closed time slab. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

variable {m n : ℝ → ℝ} {f g : Field} {T t : ℝ} {θ η : History}
  {u v : ℝ → Point → Point} {X Y : ℝ → Point}

section Continuity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℝ → Point → E}

/-- Smoothness within the slab provides continuity of spatial
derivatives at both endpoints of an arbitrary continuous path. -/
theorem grad_path_continuous (hT : 0 < T)
    (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ))
    (hX : ContinuousOn X (Icc 0 T)) :
    ContinuousOn (fun s => fderiv ℝ (A s) (X s)) (Icc 0 T) :=
  (smooth_space hT h).continuousOn.comp (continuousOn_id.prodMk hX)
    (fun _ hs => ⟨hs, mem_univ _⟩)

theorem hess_path_continuous (hT : 0 < T)
    (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ))
    (hX : ContinuousOn X (Icc 0 T)) :
    ContinuousOn (fun s => fderiv ℝ (fderiv ℝ (A s)) (X s)) (Icc 0 T) :=
  grad_path_continuous hT (smooth_space hT h) hX

theorem gradSource_continuous (h : Closed m f T θ u) (hX : Characteristic u T X) :
    ContinuousOn (fun s => gradSource (fderiv ℝ (θ s) (X s))
      (fderiv ℝ (u s) (X s))) (Icc 0 T) :=
  ((grad_path_continuous h.1 h.2.2.1 hX.1).clm_comp
    (grad_path_continuous h.1 h.2.2.2.1 hX.1)).neg

theorem hessSource_continuous (h : Closed m f T θ u) (hX : Characteristic u T X) :
    ContinuousOn (fun s => hessSource (fderiv ℝ (θ s) (X s))
      (fderiv ℝ (fderiv ℝ (θ s)) (X s)) (fderiv ℝ (u s) (X s))
      (fderiv ℝ (fderiv ℝ (u s)) (X s))) (Icc 0 T) := by
  have hG := grad_path_continuous h.1 h.2.2.1 hX.1
  have hH := hess_path_continuous h.1 h.2.2.1 hX.1
  have hB := grad_path_continuous h.1 h.2.2.2.1 hX.1
  have hJ := hess_path_continuous h.1 h.2.2.2.1 hX.1
  let L := ContinuousLinearMap.compL ℝ Point Point ℝ
  have h₁ := (L.continuous.comp_continuousOn hG).clm_comp hJ
  have h₂ := (L.flip.continuous.comp_continuousOn hB).clm_comp hH
  exact (h₁.add h₂).neg.sub (hH.clm_comp hB)

end Continuity

private theorem trajectory_integral {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F S : ℝ → E}
    (hc : ContinuousOn F (Icc 0 T)) (hs : ContinuousOn S (Icc 0 T))
    (hd : ∀ r ∈ Ioo 0 T, HasDerivAt F (S r) r) (ht : t ∈ Icc 0 T) :
    F t - F 0 = ∫ s in (0:ℝ)..t, S s :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun r hr => hd r ⟨hr.1,hr.2.trans_le ht.2⟩)
    ((hs.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)).symm

theorem grad_integral (h : Closed m f T θ u) (hX : Characteristic u T X)
    (ht : t ∈ Icc 0 T) :
    fderiv ℝ (θ t) (X t) - fderiv ℝ f (X 0) =
    ∫ s in (0:ℝ)..t, gradSource (fderiv ℝ (θ s) (X s)) (fderiv ℝ (u s) (X s)) := by
  rw [← h.2.1]
  exact trajectory_integral (grad_path_continuous h.1 h.2.2.1 hX.1)
    (gradSource_continuous h hX) (fun _ hr => grad_along h hX hr) ht

theorem hess_integral (h : Closed m f T θ u) (hX : Characteristic u T X)
    (ht : t ∈ Icc 0 T) :
    fderiv ℝ (fderiv ℝ (θ t)) (X t) - fderiv ℝ (fderiv ℝ f) (X 0) =
      ∫ s in (0:ℝ)..t, hessSource (fderiv ℝ (θ s) (X s))
        (fderiv ℝ (fderiv ℝ (θ s)) (X s)) (fderiv ℝ (u s) (X s))
        (fderiv ℝ (fderiv ℝ (u s)) (X s)) := by
  rw [← h.2.1]
  refine trajectory_integral (F := fun s => fderiv ℝ (fderiv ℝ (θ s)) (X s))
    (S := fun s => hessSource (fderiv ℝ (θ s) (X s))
      (fderiv ℝ (fderiv ℝ (θ s)) (X s)) (fderiv ℝ (u s) (X s))
      (fderiv ℝ (fderiv ℝ (u s)) (X s))) ?_ ?_ ?_ ht
  · exact hess_path_continuous h.1 h.2.2.1 hX.1
  · exact hessSource_continuous h hX
  · intro r hr
    exact hess_along h hX hr

end LogEuler.Plane.Rough
