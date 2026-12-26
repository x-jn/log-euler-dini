/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.EvolveMaterial
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The smooth transport equation differentiated once and twice. The
second differential acts on its two arguments successively. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

variable {m n : ℝ → ℝ} {f g : Field} {T t : ℝ} {θ η : History}
  {u v : ℝ → Point → Point} {X Y : ℝ → Point}

/-- The source in the equation for the first spatial differential. -/
def gradSource (G : Point →L[ℝ] ℝ) (B : Point →L[ℝ] Point) : Point →L[ℝ] ℝ :=
  -(G.comp B)

/-- The three terms in the Hessian equation, with the undifferentiated
advection already included in the material derivative. -/
def hessSource (G : Point →L[ℝ] ℝ) (H : Point →L[ℝ] Point →L[ℝ] ℝ)
    (B : Point →L[ℝ] Point) (J : Point →L[ℝ] Point →L[ℝ] Point) :
    Point →L[ℝ] Point →L[ℝ] ℝ :=
  -((ContinuousLinearMap.compL ℝ Point Point ℝ G).comp J +
    ((ContinuousLinearMap.compL ℝ Point Point ℝ).flip B).comp H) - H.comp B

theorem hessSource_apply (G : Point →L[ℝ] ℝ) (H : Point →L[ℝ] Point →L[ℝ] ℝ)
    (B : Point →L[ℝ] Point) (J : Point →L[ℝ] Point →L[ℝ] Point) (a b : Point) :
    hessSource G H B J a b = -(G (J a b) + H a (B b)) - H (B a) b := by
  simp [hessSource]

private theorem material_scalar (h : Closed m f T θ u)
    (ht : t ∈ Ioo 0 T) (x : Point) : material θ u t x = 0 := by
  let D := fderiv ℝ (Function.uncurry θ) (t,x)
  have hN := Icc_mem_nhds ht.1 ht.2
  have hD : HasFDerivAt (Function.uncurry θ) D (t,x) :=
    ((h.2.2.1.contDiffAt (prod_mem_nhds hN univ_mem)).differentiableAt (by simp)).hasFDerivAt
  have htime : D (1,0) = -fderiv ℝ (θ t) x (u t x) :=
    (hD.comp_hasDerivAt (l := Function.uncurry θ) (l' := D) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).unique
      (((h.2.2.2.2.2 t (Ioo_subset_Icc_self ht)).2.2 x).hasDerivAt hN)
  have hspace : D (0,u t x) = fderiv ℝ (θ t) x (u t x) := by
    have hc := hD.comp (g := Function.uncurry θ) (g' := D) x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    exact DFunLike.congr_fun hc.fderiv.symm (u t x)
  change D (1,u t x) = 0
  rw [show ((1 : ℝ),u t x) = (1,0) + (0,u t x) by simp,
    map_add, htime, hspace, neg_add_cancel]

theorem material_grad (h : Closed m f T θ u)
    (ht : t ∈ Ioo 0 T) (x : Point) :
    material (fun s => fderiv ℝ (θ s)) u t x =
      gradSource (fderiv ℝ (θ t) x) (fderiv ℝ (u t) x) := by
  have he : material θ u t = Function.const Point 0 := funext (material_scalar h ht)
  rw [material_space h.2.2.1 h.2.2.2.1 ht x, he, fderiv_const, Pi.zero_apply, zero_sub]
  rfl

theorem material_hess (h : Closed m f T θ u)
    (ht : t ∈ Ioo 0 T) (x : Point) :
    material (fun s => fderiv ℝ (fderiv ℝ (θ s))) u t x =
      hessSource (fderiv ℝ (θ t) x) (fderiv ℝ (fderiv ℝ (θ t)) x)
        (fderiv ℝ (u t) x) (fderiv ℝ (fderiv ℝ (u t)) x) := by
  have hθ := smooth_space h.1 h.2.2.1
  have hu := smooth_space h.1 h.2.2.2.1
  have hd := ((smooth_time_slice hθ (Ioo_subset_Icc_self ht)).differentiable (by simp) x)
  have hb := ((smooth_time_slice hu (Ioo_subset_Icc_self ht)).differentiable (by simp) x)
  have he : material (fun s => fderiv ℝ (θ s)) u t =
      -(fun y => (fderiv ℝ (θ t) y).comp (fderiv ℝ (u t) y)) := funext (material_grad h ht)
  rw [material_space hθ h.2.2.2.1 ht x, he,
    (hd.hasFDerivAt.clm_comp hb.hasFDerivAt).neg.fderiv]
  rfl

/-- The full first spatial differential along a characteristic. -/
theorem grad_along (h : Closed m f T θ u) (hX : Characteristic u T X)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => fderiv ℝ (θ s) (X s))
      (gradSource (fderiv ℝ (θ t) (X t)) (fderiv ℝ (u t) (X t))) t := by
  rw [← material_grad h ht]
  exact material_path (smooth_space h.1 h.2.2.1) hX ht

/-- The full second spatial differential along a characteristic. -/
theorem hess_along (h : Closed m f T θ u) (hX : Characteristic u T X)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => fderiv ℝ (fderiv ℝ (θ s)) (X s))
      (hessSource (fderiv ℝ (θ t) (X t)) (fderiv ℝ (fderiv ℝ (θ t)) (X t))
        (fderiv ℝ (u t) (X t)) (fderiv ℝ (fderiv ℝ (u t)) (X t))) t := by
  rw [← material_hess h ht]
  exact material_path (smooth_space h.1 (smooth_space h.1 h.2.2.1)) hX ht

end LogEuler.Plane.Rough
