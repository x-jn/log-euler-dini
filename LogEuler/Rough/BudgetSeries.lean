/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Mod
public import LogEuler.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! Continuity of the full weighted Dini series on a closed smooth slab.
The a priori gradient bound is used for summable domination only. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

variable {a b S : ℝ} {m : ℝ → ℝ} {f g : Field} {θ : History} {u : ℝ → Point → Point}

private theorem osc_of_gradient (hf : Differentiable ℝ f)
    (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ b) (j : ℕ) :
    Zoom.osc f j ≤ b * ((2:ℝ)^j)⁻¹ := by
  have hb' := (norm_nonneg _).trans (hb 0)
  refine Zoom.osc_le fun x y hxy => ?_
  rw [← Real.norm_eq_abs]
  exact ((convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) (fun z _ => hb z) (mem_univ y) (mem_univ x)).trans
      (mul_le_mul_of_nonneg_left hxy hb')

private theorem osc_comparison {d : ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hb : ∀ x, |g x| ≤ b)
    (hd : ∀ x, dist (fderiv ℝ f x) (fderiv ℝ g x) ≤ d) (j : ℕ) :
    Zoom.osc f j - Zoom.osc g j ≤ d := by
  have h₁ (x : Point) : ‖fderiv ℝ (f-g) x‖ ≤ d := by
    rw [fderiv_sub (hf x) (hg x),← dist_eq_norm]
    exact hd x
  have hd' := (dist_nonneg.trans (hd 0))
  apply sub_le_iff_le_add.mpr
  refine Zoom.osc_le (fun x y hxy => ?_)
  have hxy' := hxy.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have ht := ((convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (f := f-g) (fun z _ => (hf z).sub (hg z)) (fun z _ => h₁ z) (mem_univ y) (mem_univ x))
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm] at ht
  have hsmall := ht.trans (mul_le_of_le_one_right hd' hxy')
  exact (abs_le.mp (abs_abs_sub_abs_le_abs_sub (f x-f y) (g x-g y))).2.trans
    hsmall |> fun hle => (sub_le_iff_le_add.mp hle).trans
      (add_le_add le_rfl (Zoom.le_osc hb hxy))

private theorem osc_continuous (h : Closed m f S θ u) (hb : ∀ x, |f x| ≤ b) (j : ℕ) :
    ContinuousOn (fun t => Zoom.osc (θ t) j) (Icc 0 S) := by
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := h.uniform_spatial_derivative (half_pos hε)
  have hs (s : ℝ) (hs : s ∈ Icc 0 S) := (h.rapid_at hs).1.differentiable (by simp)
  have hv (s : ℝ) (hs : s ∈ Icc 0 S) :=
    (h.bound_iff hs ((abs_nonneg _).trans (hb 0))).mpr hb
  refine ⟨δ,hδ,fun t ht s hs' hts => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨?_,?_⟩) (half_lt_self hε)
  · exact osc_comparison (hs t ht) (hs s hs') (hv s hs') (fun x => (hd t ht s hs' hts x).le) j
  · exact osc_comparison (hs s hs') (hs t ht) (hv t ht)
      (fun x => (hd s hs' t ht ((dist_comm _ _).trans_lt hts) x).le) j

theorem series_on_slab (ha : a ≤ 1) (h : Closed m f S θ u) (hb : ∀ x, |f x| ≤ b) :
    (∀ t ∈ Icc 0 S, Summable (parts a (θ t))) ∧
    ContinuousOn (fun t => ∑' j, parts a (θ t) j) (Icc 0 S) := by
  obtain ⟨L,hL,hb'⟩ := h.gradient_bound
  have hs₁ := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2:ℝ)⁻¹ < 1)).mul_left (exp 1)
  have hs₂ := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2:ℝ)⁻¹‖ < 1)
  have hs : Summable (fun j : ℕ => L * ((exp 1 + j) * ((2:ℝ)^j)⁻¹)) := by
    simpa only [pow_one,inv_pow,add_mul] using (hs₁.add hs₂).mul_left L
  have hl (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 S) :
      parts a (θ t) j ≤ L * ((exp 1 + j) * ((2:ℝ)^j)⁻¹) := by
    have hw : wt a j ≤ exp 1 + j :=
      ((rpow_le_rpow_of_exponent_le (log_weight_ge_one (Nat.cast_nonneg j)) ha).trans_eq
        (rpow_one _)).trans ((log_le_sub_one_of_pos (by positivity)).trans
          (sub_le_self _ zero_le_one))
    have ho := osc_of_gradient ((h.rapid_at ht).1.differentiable (by simp)) (hb' t ht) j
    exact (mul_le_mul hw ho (Zoom.osc_nonneg _ _) (by positivity)).trans_eq (by ring)
  refine ⟨fun t ht => Summable.of_nonneg_of_le (parts_nonneg _ _) (fun j => hl j t ht) hs,?_⟩
  refine continuousOn_tsum (f := fun j t => parts a (θ t) j)
    (fun j => continuousOn_const.mul (osc_continuous h hb j)) hs (fun j t ht => ?_)
  rw [Real.norm_of_nonneg (parts_nonneg _ _ _)]
  exact hl j t ht

end LogEuler.Plane.Rough
