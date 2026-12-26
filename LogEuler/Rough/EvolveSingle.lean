/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.EvolveIntegral

/-! Changes in the full spatial derivatives between the initial and
current position on any trajectory. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

variable {m n : ℝ → ℝ} {f g : Field} {T t : ℝ} {θ η : History}
  {u v : ℝ → Point → Point} {X Y : ℝ → Point}

section Norms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H K : ℝ → Point →L[ℝ] Point →L[ℝ] E}

theorem hess_cont_norm (h : ContinuousOn H (Icc 0 T)) :
    ContinuousOn (fun s => ‖H s‖) (Icc 0 T) := by
  exact ContinuousOn.norm (f := H) (by exact h)

private theorem cont_norm_sub {F : Type} [NormedAddCommGroup F] {A B : ℝ → F}
    (h : ContinuousOn A (Icc 0 T)) (k : ContinuousOn B (Icc 0 T)) :
    ContinuousOn (fun s => ‖A s - B s‖) (Icc 0 T) := (h.sub k).norm

theorem hess_cont_norm_diff (h : ContinuousOn H (Icc 0 T)) (k : ContinuousOn K (Icc 0 T)) :
    ContinuousOn (fun s => ‖H s - K s‖) (Icc 0 T) :=
  cont_norm_sub (A := H) (B := K) (by exact h) (by exact k)

end Norms

theorem grad_along_le (h : Closed m f T θ u) (hX : Characteristic u T X)
    (ht : t ∈ Icc 0 T) :
    ‖fderiv ℝ (θ t) (X t) - fderiv ℝ f (X 0)‖ ≤
      ∫ s in (0:ℝ)..t, ‖fderiv ℝ (u s) (X s)‖ * ‖fderiv ℝ (θ s) (X s)‖ := by
  rw [grad_integral h hX ht]
  have hG := grad_path_continuous h.1 h.2.2.1 hX.1
  have hB := grad_path_continuous h.1 h.2.2.2.1 hX.1
  exact intervalIntegral.norm_integral_le_of_norm_le ht.1
    (Eventually.of_forall fun _ _ => gradSource_le _ _)
    (((hB.norm.mul hG.norm).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)

/-- Lipschitz stretching affects both slots of the Hessian.
The last product is the forcing term involving the Hessian of the velocity. -/
theorem hess_along_le (h : Closed m f T θ u) (hX : Characteristic u T X)
    (ht : t ∈ Icc 0 T) :
    ‖iteratedFDeriv ℝ 2 (θ t) (X t) - iteratedFDeriv ℝ 2 f (X 0)‖ ≤
      ∫ s in (0:ℝ)..t, 2 * ‖fderiv ℝ (u s) (X s)‖ * ‖iteratedFDeriv ℝ 2 (θ s) (X s)‖ +
        ‖fderiv ℝ (θ s) (X s)‖ * ‖iteratedFDeriv ℝ 2 (u s) (X s)‖ := by
  rw [norm_hess_diff, hess_integral h hX ht]
  simp only [norm_hess]
  have hG := grad_path_continuous h.1 h.2.2.1 hX.1
  have hH := hess_path_continuous h.1 h.2.2.1 hX.1
  have hB := grad_path_continuous h.1 h.2.2.2.1 hX.1
  have hJ := hess_path_continuous h.1 h.2.2.2.1 hX.1
  have hc := (((continuousOn_const (c := (2:ℝ))).mul hB.norm).mul (hess_cont_norm hH)).add
    (hG.norm.mul (hess_cont_norm hJ))
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
    ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  exact Eventually.of_forall fun _ _ => hessSource_le _ _ _ _

end LogEuler.Plane.Rough
