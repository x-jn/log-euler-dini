/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Core
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Spatial derivatives of the rescaled velocity law

A directional derivative of a rapid scalar is again rapid. Fourier integration
by parts identifies its velocity with the same derivative of the velocity.
Unit directions preserve the speed constant, while two fixed directions
suffice for convergence of the differential in operator norm.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
namespace LogEuler.Plane.Zoom

variable {f : Field} {u : Point → Point} {m : ℝ → ℝ}

/-- Differentiation along a constant vector preserves all rapid-decay bounds. -/
theorem rapid_direction (hf : Rapid f) (d : Point) :
    Rapid (fun x => fderiv ℝ f x d) := by
  let g := SchwartzMap.evalCLM ℝ Point ℝ d (SchwartzMap.fderivCLM ℝ Point ℝ hf.schwartz)
  change Rapid g
  exact ⟨g.smooth ⊤, fun a b => ⟨_, fun x =>
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (a,b)) le_rfl le_rfl g x⟩⟩

private theorem phase_integrable (hf : Rapid f) (k : Point) :
    Integrable (fun x => f x * cos (dot k x)) ∧
    Integrable (fun x => f x * sin (dot k x)) := by
  have hd : Continuous (fun x => dot k x) := by unfold dot; fun_prop
  exact ⟨hf.integrable.mul_bdd (continuous_cos.comp hd).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using abs_cos_le_one (dot k x)),
    hf.integrable.mul_bdd (continuous_sin.comp hd).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using abs_sin_le_one (dot k x))⟩

private theorem by_parts (hf : Rapid f) (d : Point) {g g' : Field}
    (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x d)
    (h₁ : Integrable (fun x => fderiv ℝ f x d * g x))
    (h₂ : Integrable (fun x => f x * g' x))
    (h₃ : Integrable (fun x => f x * g x)) :
    (∫ x, fderiv ℝ f x d * g x) = -∫ x, f x * g' x := by
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have he : (∫ x, f x * g' x) = -∫ x, fderiv ℝ f x d * g x :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (f := f) (f' := fun x => fderiv ℝ f x d) (g := g) (g' := g') (v := d)
      (B := ContinuousLinearMap.mul ℝ ℝ) h₁ h₂ h₃
      (fun x _ => (hf.1.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt d)
      (fun x _ => hg x)
  rw [he, neg_neg]

/-- The original real-coordinate transform of the directional derivative
is multiplication by i times the angular frequency paired with d. -/
theorem transform_direction (hf : Rapid f) (d k : Point) :
    transform (fun x => fderiv ℝ f x d) k =
      (-(transform f k).2 * dot k d, (transform f k).1 * dot k d) := by
  let p : Point →L[ℝ] ℝ :=
    k.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + k.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hd (x : Point) : HasFDerivAt (fun y => dot k y) p x := p.hasFDerivAt
  obtain ⟨hc,hs⟩ := phase_integrable hf k
  obtain ⟨hdc,hds⟩ := phase_integrable (rapid_direction hf d) k
  have hcos := by_parts hf d (g := fun x => cos (dot k x))
    (g' := fun x => -sin (dot k x) * dot k d)
    (fun x => (hd x).cos.hasLineDerivAt d) hdc
    (by simpa only [← mul_assoc, mul_neg, neg_mul] using! (hs.mul_const (dot k d)).neg) hc
  have hsin := by_parts hf d (g := fun x => sin (dot k x))
    (g' := fun x => cos (dot k x) * dot k d)
    (fun x => (hd x).sin.hasLineDerivAt d) hds
    (by simpa only [← mul_assoc] using hc.mul_const (dot k d)) hs
  apply Prod.ext
  · dsimp only [transform]
    rw [hcos]
    simp only [← mul_assoc, mul_neg, neg_mul, integral_neg, integral_mul_const, neg_neg]
  · dsimp only [transform]
    rw [integral_neg, hsin, neg_neg]
    simp only [← mul_assoc, integral_mul_const]

/-- The constitutive law commutes with every fixed spatial direction. -/
theorem velocity_direction (hu : Velocity m f u) (hf : Rapid f)
    (hm : SymbolBound m) (d : Point) :
    Velocity m (fun x => fderiv ℝ f x d) (fun x => fderiv ℝ u x d) := by
  have hg := rapid_direction hf d
  obtain ⟨v,hv,_⟩ := hg.moments.existsUnique_velocity_of_bound hm hg.integrable
  have h (x : Point) (p : Point →L[ℝ] ℝ) : p (fderiv ℝ u x d) = p (v x) := by
    rw [hu.fderiv_entry_of_bound hm hf.moments, (hv.2.2 x).2, map_smul, smul_eq_mul,
      ← p.integral_comp_comm (hv.2.2 x).1]
    congr 1
    apply integral_congr_ae
    filter_upwards with k
    dsimp only [wave]
    rw [transform_direction hf d k, map_smul, smul_eq_mul]
    dsimp only
    ring
  have he : (fun x => fderiv ℝ u x d) = v := funext fun x =>
    Prod.ext (h x (ContinuousLinearMap.fst ℝ ℝ ℝ)) (h x (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [he]
  exact hv

/-- The same speed constant controls all unit directional derivatives.
At points strictly outside the prescribed box, f vanishes on a neighborhood. -/
theorem SpeedAt.one {R C : ℝ} (hs : SpeedAt m R C) (hm : SymbolBound m) :
    SpeedOneAt m R C := by
  intro f u hu hf hR a ha h₀ h₁ x
  have hx := hs hu hf hR a ha h₀ x
  refine ⟨hx, ContinuousLinearMap.opNorm_le_of_unit_norm ((norm_nonneg _).trans hx) ?_⟩
  intro d hd
  refine hs (velocity_direction hu hf hm d) (rapid_direction hf d) ?_ a ha ?_ x
  · intro z hz
    have he : f =ᶠ[𝓝 z] Function.const Point (0:ℝ) :=
      (continuousAt_const.eventually_lt continuous_norm.continuousAt hz).mono
        (fun y hy => hR y hy)
    change fderiv ℝ f z d = 0
    rw [he.fderiv_eq, fderiv_const]
    rfl
  · intro z
    change ‖fderiv ℝ f z d‖ ≤ a
    exact ((fderiv ℝ f z).le_opNorm d).trans (by rw [hd, mul_one]; exact h₁ z)

private theorem norm_le_of_axes {A : Point →L[ℝ] Point} {ε : ℝ} (he : 0 ≤ ε)
    (h₁ : ‖A (1,0)‖ ≤ ε/2) (h₂ : ‖A (0,1)‖ ≤ ε/2) : ‖A‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm he ?_
  intro d hd
  have hd₁ : ‖d.1‖ ≤ 1 := (norm_fst_le d).trans_eq hd
  have hd₂ : ‖d.2‖ ≤ 1 := (norm_snd_le d).trans_eq hd
  have hv : d.1 • ((1,0):Point) + d.2 • ((0,1):Point) = d := by ext <;> simp
  calc
    _ = ‖d.1 • A (1,0) + d.2 • A (0,1)‖ := by rw [← map_smul, ← map_smul, ← map_add, hv]
    _ ≤ ‖d.1 • A (1,0)‖ + ‖d.2 • A (0,1)‖ := norm_add_le _ _
    _ ≤ ε/2 + ε/2 := by
      rw [norm_smul, norm_smul]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans h₁)
        ((mul_le_of_le_one_left (norm_nonneg _) hd₂).trans h₂)
    _ = ε := by ring

/-- Uniform convergence for one fixed rapid test scalar extends to convergence
of the velocity and its spatial differential with a common scale threshold. -/
theorem test_one (ht : Test m) (hb : ∀ L : ℝ, 0 < L → SymbolBound (normalized m L))
    {f : Field} {u : Point → Point} (hf : Rapid f) (hu : Velocity (doublePower 0) f u)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ v, Velocity (normalized m L) f v → ∀ x,
      ‖v x - u x‖ ≤ ε ∧ ‖fderiv ℝ v x - fderiv ℝ u x‖ ≤ ε := by
  have hd (d : Point) := ht (rapid_direction hf d)
    (velocity_direction hu hf (SymbolBound.doublePower_bound le_rfl) d) (ε/2) (by positivity)
  filter_upwards [ht hf hu ε he, hd (1,0), hd (0,1), eventually_gt_atTop (0:ℝ)]
    with L hv h₁ h₂ hL
  intro v h x
  refine ⟨hv v h x, norm_le_of_axes he.le ?_ ?_⟩
  · exact h₁ _ (velocity_direction h hf (hb L hL) (1,0)) x
  · exact h₂ _ (velocity_direction h hf (hb L hL) (0,1)) x

end LogEuler.Plane.Zoom
