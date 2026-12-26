/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Transport
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The commutator between material and spatial differentiation. We use
derivatives within the slab at its faces and ordinary derivatives in
the interior, where the second space-time derivative is symmetric. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T t : ℝ} {A : ℝ → Point → E} {u : ℝ → Point → Point} {X : ℝ → Point}

/-- Spatial differentiation preserves joint smoothness up to both time faces. -/
theorem smooth_space (hT : 0 < T)
    (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun s => fderiv ℝ (A s))) (Icc 0 T ×ˢ univ) := by
  have hd := h.fderivWithin (m := ∞) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
    (by simp)
  refine (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ Point))).congr ?_
  rintro ⟨s,x⟩ hp
  have hs := ((h.differentiableOn (by simp)) (s,x) hp).hasFDerivWithinAt
  exact (hs.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
    (Eventually.of_forall fun y => ⟨hp.1, mem_univ y⟩)).fderiv

theorem smooth_time_slice
    (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (A t) :=
  h.comp_contDiff (f := fun x => (t,x)) (by fun_prop) (fun _ => ⟨ht, mem_univ _⟩)

private theorem at_interior
    (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ))
    (ht : t ∈ Ioo 0 T) (x : Point) :
    ContDiffAt ℝ ∞ (Function.uncurry A) (t,x) :=
  h.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)

private theorem space_eq (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ))
    (ht : t ∈ Ioo 0 T) (x : Point) :
    fderiv ℝ (A t) x = (fderiv ℝ (Function.uncurry A) (t,x)).comp
      (ContinuousLinearMap.inr ℝ ℝ Point) :=
  (((at_interior h ht x).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv

/-- The space-time differential applied to the material direction. -/
def material (A : ℝ → Point → E) (u : ℝ → Point → Point) (t : ℝ) (x : Point) : E :=
  fderiv ℝ (Function.uncurry A) (t,x) (1,u t x)

theorem material_path (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ))
    (hX : Characteristic u T X) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => A s (X s)) (material A u t (X t)) t :=
  ((at_interior h ht (X t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (l := Function.uncurry A) t ((hasDerivAt_id' t).prodMk (hX.2 t ht))

/-- Spatial differentiation of a material evolution subtracts the
composition of the spatial differential with the velocity gradient. -/
theorem material_space
    (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (ht : t ∈ Ioo 0 T) (x : Point) :
    material (fun s => fderiv ℝ (A s)) u t x =
    fderiv ℝ (material A u t) x - (fderiv ℝ (A t) x).comp (fderiv ℝ (u t) x) := by
  let D := fderiv ℝ (Function.uncurry A)
  let P := ContinuousLinearMap.inr ℝ ℝ Point
  have hn := at_interior h ht x
  have hd : HasFDerivAt D (fderiv ℝ D (t,x)) (t,x) :=
    ((hn.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have he : Function.uncurry (fun s => fderiv ℝ (A s)) =ᶠ[𝓝 (t,x)]
      (fun p => (D p).comp P) := by
    filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (univ_mem : univ ∈ 𝓝 x)]
      with p hp using space_eq h hp.1 p.2
  have hs := hd.clm_comp (hasFDerivAt_const (𝕜 := ℝ) P (t,x))
  have hu' := ((smooth_time_slice hu (Ioo_subset_Icc_self ht)).differentiable (by simp) x)
  have hm := (hd.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).clm_apply
    ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).prodMk hu'.hasFDerivAt)
  change fderiv ℝ (Function.uncurry (fun s => fderiv ℝ (A s))) (t,x) (1,u t x) =
    fderiv ℝ (fun y => (D (t,y)) (1,u t y)) x - _
  rw [he.fderiv_eq, hs.fderiv, space_eq h ht x]
  have hm' : fderiv ℝ (fun y => (D (t,y)) (1,u t y)) x = _ := hm.fderiv
  rw [hm']
  apply ContinuousLinearMap.ext
  intro b
  have hsym := hn.isSymmSndFDerivAt (by simp) (1,u t x) (0,b)
  change fderiv ℝ D (t,x) (1,u t x) (0,b) = fderiv ℝ D (t,x) (0,b) (1,u t x) at hsym
  simp [P, D]
  exact hsym

end LogEuler.Plane.Rough
