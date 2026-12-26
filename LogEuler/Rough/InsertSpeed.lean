/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore
import LogEuler.Zoom.One
import LogEuler.Zoom.Speed
import LogEuler.Zoom.Dilation
import LogEuler.Stability.Speed

/-!
# Uniform velocity jet bounds for compactly supported scalar sources

The scalar speed estimate applies to every fixed list of directions.
The support radius is unchanged by these differentiations, and the
multilinear operator norm retains the original speed constant at every
order. Only the zeroth-order speed estimate is rescaled.
-/

@[expose] public section
noncomputable section
open Filter Real
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {R C L A : ℝ} {f : Field} {u : VectorField}

private theorem last_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Point → E} (hg : ContDiff ℝ ∞ g) {i : ℕ} (v : Fin (i+1) → Point) :
    (fun x => iteratedFDeriv ℝ (i+1) g x v) =
      fun x => iteratedFDeriv ℝ i (fun y => fderiv ℝ g y (v (Fin.last i))) x (Fin.init v) := by
  let e := ContinuousLinearMap.apply ℝ E (v (Fin.last i))
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  funext x
  rw [iteratedFDeriv_succ_apply_right]
  change _ = iteratedFDeriv ℝ i (e ∘ fderiv ℝ g) x (Fin.init v)
  rw [e.iteratedFDeriv_comp_left hd.contDiffAt (by simp)]
  rfl

private theorem directions (hb : SymbolBound m) (hf : Rapid f)
    (hs : ∀ x, R < ‖x‖ → f x = 0) (hv : Velocity m f u) (i : ℕ) (v : Fin i → Point) :
    Rapid (fun x => iteratedFDeriv ℝ i f x v) ∧
    (∀ x, R < ‖x‖ → iteratedFDeriv ℝ i f x v = 0) ∧
    Velocity m (fun x => iteratedFDeriv ℝ i f x v) (fun x => iteratedFDeriv ℝ i u x v) := by
  induction i generalizing f u with
  | zero =>
    simp only [iteratedFDeriv_zero_apply]
    exact ⟨hf, hs, hv⟩
  | succ i ih =>
    have hu := hv.smooth_of_bound hb hf.moments
    let d := v (Fin.last i)
    have hs' (x : Point) (hx : R < ‖x‖) : fderiv ℝ f x d = 0 := by
      have he : f =ᶠ[𝓝 x] Function.const Point (0:ℝ) :=
        (continuousAt_const.eventually_lt continuous_norm.continuousAt hx).mono
          (fun y hy => hs y hy)
      rw [he.fderiv_eq, fderiv_const]
      rfl
    have he (x : Point) := congrFun (last_direction hf.1 v) x
    simp_rw [he, last_direction hu v]
    exact ih (Zoom.rapid_direction hf d) hs' (Zoom.velocity_direction hv hf hb d) (Fin.init v)

private theorem speed_lift (hs : Zoom.SpeedAt m R C) (hc : 0 < C) (hb : SymbolBound m)
    (hL : 0 < L) (hA : 0 < A) (hf : Rapid f)
    (hR : ∀ x, R < ‖x‖ → f x = 0) (hv : Velocity m f u) {k : ℕ} (hj : Jets k L A f) :
    Jets k L (C*A) u := by
  intro i hi x
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  have hp : 0 ≤ ∏ a, ‖v a‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  rcases hp.eq_or_lt with he | hp
  · exact ((iteratedFDeriv ℝ i u x).le_opNorm v).trans_eq (by rw [← he, mul_zero, mul_zero])
  obtain ⟨hg,hr,hw⟩ := directions hb hf hR hv i v
  have hbound (z : Point) : |iteratedFDeriv ℝ i f z v| ≤ A * L^i * ∏ a, ‖v a‖ := by
    rw [← Real.norm_eq_abs]
    exact ((iteratedFDeriv ℝ i f z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hj i hi z) hp.le)
  exact (hs hw hg hr _ (by positivity) hbound x).trans_eq (by ring)

private theorem scale_speed (hL : 0 < L) (hm : 0 < m L)
    (hs : Zoom.SpeedAt (Zoom.normalized m L) R C) :
    Zoom.SpeedAt m (R/L) (C * m L / L) := by
  intro f u hv hf hR a ha hb x
  let g : Field := fun y => m L • f (L⁻¹ • y)
  have hg : Rapid g := by
    simpa only [Zoom.shrink_eq, inv_inv] using
      Zoom.rapid_shrink (m := fun _ => (m L)⁻¹) (inv_pos.mpr hL) hf
  have hu : Velocity (Zoom.normalized m L) g (Zoom.reduceV L⁻¹ u) := by
    apply Zoom.velocity_rescale (inv_pos.mpr hL) _ hv
    intro r
    rw [Zoom.normalized, mul_inv_cancel_left₀ hL.ne', mul_div_cancel₀ _ hm.ne']
  have hr (y : Point) (hy : R < ‖y‖) : g y = 0 := by
    have h' : R/L < ‖L⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, ← div_eq_inv_mul]
      exact div_lt_div_of_pos_right hy hL
    simp only [g, hR _ h', smul_zero]
  have hbound (y : Point) : |g y| ≤ m L * a := by
    rw [show g y = m L * f (L⁻¹ • y) by rfl, abs_mul, abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left (hb _) hm.le
  have he := hs hu hg hr _ (mul_pos hm ha) hbound (L • x)
  rw [Zoom.reduceV, inv_inv, inv_smul_smul₀ hL.ne', norm_smul, Real.norm_of_nonneg hL.le] at he
  apply (mul_le_mul_iff_right₀ hL).mp
  exact he.trans_eq (by field_simp)

private theorem enhanced_speed (hm : Enhanced m) : Zoom.Speed m := by
  obtain ⟨p,hp,rfl|rfl⟩ := hm
  · exact Zoom.log_speed hp
  · exact Zoom.double_speed hp

private theorem enhanced_compact (hm : Enhanced m) : CompactSpeed m := by
  obtain ⟨p,hp,rfl|rfl⟩ := hm
  · exact log_compact_speed hp
  · exact double_compact_speed hp

/-- Uniformly at small spatial scales, the same velocity constant
works for every jet order and every source of the specified radius. -/
theorem Enhanced.speed_jets (hm : Enhanced m) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {f : Field} {u : VectorField} {A : ℝ} {k : ℕ}, 0 < A → Rapid f →
        (∀ x, f x ≠ 0 → L*‖x‖ ≤ R) → Velocity m f u → Jets k L (cost m A L) f →
          Jets k L (C*A/L) u := by
  obtain ⟨C,hC,hS⟩ := enhanced_speed hm R (zero_lt_one.trans_le hR)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), hS] with L hL hs
  intro f u A k hA hf hr hv hj
  have hp := hm.slow.1 L hL
  have hr' (x : Point) (hx : R/L < ‖x‖) : f x = 0 := by
    by_contra hn
    exact (not_lt.mpr (hr x hn)) (by rwa [mul_comm, ← div_lt_iff₀ hL])
  have he := speed_lift (scale_speed hL hp hs) (by positivity) hm.symb
    hL (cost_pos hm hA hL) hf hr' hv hj
  rwa [show C * m L / L * cost m A L = C * A / L by unfold cost; field_simp] at he

/-- The fixed-radius estimate has no dilation restriction and no
dependence on the largest derivative order being estimated. -/
theorem Enhanced.fixed_jets (hm : Enhanced m) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : Field} {u : VectorField} {A : ℝ} {k : ℕ}, 0 < A → Rapid f →
        (∀ x, R < ‖x‖ → f x = 0) → Velocity m f u → Jets k 1 A f → Jets k 1 (C*A) u := by
  obtain ⟨C,hC,hS⟩ := enhanced_compact hm R (zero_lt_one.trans_le hR)
  exact ⟨C,hC,fun hA hf hr hv hj => speed_lift hS hC hm.symb zero_lt_one hA hf hr hv hj⟩

end LogEuler.Plane.Rough.Insert
