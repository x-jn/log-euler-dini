/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.EvolveSingle
public import LogEuler.Rough.Cost
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! Integrable first and second spatial derivatives on a closed smooth slab. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Envelope

variable {m : ℝ → ℝ} {f : Field} {θ : History} {u : ℝ → Point → Point} {v : Point → Point}
  {T t b B A : ℝ}

/-- We use linear maps at both orders so that the mixed term has
the physical norms appearing in the Cauchy-Schwarz estimate. -/
def density (f : Field) (x : Point) : ℝ :=
  ‖fderiv ℝ f x‖ + ‖fderiv ℝ (fderiv ℝ f) x‖

def total (f : Field) : ℝ := ∫ x, density f x

def source (f : Field) (v : Point → Point) (x : Point) : ℝ :=
  ‖fderiv ℝ v x‖ * ‖fderiv ℝ f x‖ +
    (2 * ‖fderiv ℝ v x‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ +
      ‖fderiv ℝ f x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖)

theorem density_nonneg (f : Field) (x : Point) : 0 ≤ density f x := by
  unfold density
  positivity

theorem total_nonneg (f : Field) : 0 ≤ total f := integral_nonneg (density_nonneg f)

theorem source_nonneg (f : Field) (v : Point → Point) (x : Point) : 0 ≤ source f v x := by
  unfold source
  positivity

private theorem derivative_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SchwartzMap Point E) : Integrable (fun x => ‖fderiv ℝ (⇑g) x‖) := by
  let _ : Measure.HasTemperateGrowth (volume : Measure Point) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact (SchwartzMap.fderivCLM ℝ Point E g).integrable.norm

private theorem hess_integrable (hf : Rapid f) :
    Integrable (fun x => ‖fderiv ℝ (fderiv ℝ f) x‖) :=
  derivative_integrable (SchwartzMap.fderivCLM ℝ Point ℝ hf.schwartz)

theorem density_integrable (hf : Rapid f) : Integrable (density f) :=
  (rapid_integrable_first hf).norm.add (hess_integrable hf)

theorem total_le (hf : Rapid f) (hb : SobBound f b) : total f ≤ 2*b := by
  unfold total density
  rw [integral_add (rapid_integrable_first hf).norm (hess_integrable hf),
    two_mul]
  exact add_le_add hb.first hb.second

theorem sob_of_total (hf : Rapid f) (hb : 0 ≤ b) (hl : (∫ x, ‖f x‖) ≤ b) :
    SobBound f (b + total f) := by
  have hi := density_integrable hf
  refine sobBound_of_rapid hf (hl.trans (le_add_of_nonneg_right (total_nonneg f))) ?_ ?_
  · exact (integral_mono (rapid_integrable_first hf).norm hi
      (fun x => le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)))).trans
      (le_add_of_nonneg_left hb)
  · exact (integral_mono (hess_integrable hf) hi
      (fun x => le_add_of_nonneg_left (norm_nonneg (fderiv ℝ f x)))).trans
      (le_add_of_nonneg_left hb)

theorem density_continuous (h : Closed m f T θ u) :
    ContinuousOn (Function.uncurry (fun s => density (θ s))) (Icc 0 T ×ˢ univ) := by
  have hg := smooth_space h.1 h.2.2.1
  exact hg.continuousOn.norm.add (smooth_space h.1 hg).continuousOn.norm

theorem source_continuous (h : Closed m f T θ u) :
    ContinuousOn (Function.uncurry (fun s => source (θ s) (u s))) (Icc 0 T ×ˢ univ) := by
  have hg := smooth_space h.1 h.2.2.1
  have hv := smooth_space h.1 h.2.2.2.1
  have a := hg.continuousOn.norm
  have b := hv.continuousOn.norm
  have c := (smooth_space h.1 hg).continuousOn.norm
  have d := (smooth_space h.1 hv).continuousOn.norm
  exact (b.mul a).add ((((continuousOn_const (c := (2:ℝ))).mul b).mul c).add (a.mul d))

/-- The dominating Schwartz seminorm here may depend on the individual
smooth solution. It is used only for continuity, before the uniform bound. -/
theorem total_continuous (h : Closed m f T θ u) :
    ContinuousOn (fun t => total (θ t)) (Icc 0 T) := by
  have hi : Integrable (fun x : Point => (1 + ‖x‖)^(-(3:ℝ))) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact integrable_one_add_norm (E := Point) (μ := (volume : Measure ℝ).prod volume)
      (r := 3) (by norm_num [Point, Module.finrank_prod])
  obtain ⟨G,hG⟩ := h.2.2.2.2.1 3 1
  obtain ⟨H,hH⟩ := h.2.2.2.2.1 3 2
  refine continuousOn_of_dominated (F := fun s => density (θ s))
    (fun _ hs => (density_integrable (h.rapid_at hs)).aestronglyMeasurable)
    ?_ (hi.const_mul (G+H)) ?_
  · intro s hs
    filter_upwards with x
    have hg := hG s hs x
    have hh := hH s hs x
    rw [norm_iteratedFDeriv_one] at hg
    rw [norm_hess] at hh
    rw [Real.norm_of_nonneg (density_nonneg _ _), Real.rpow_neg (by positivity),
      Real.rpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (by positivity), density, mul_comm, mul_add]
    exact add_le_add hg hh
  · filter_upwards with x
    exact (density_continuous h).comp (f := fun s => (s,x)) (by fun_prop)
      (fun _ hs => ⟨hs, mem_univ x⟩)

/-- One factor of the strain acts on each Hessian slot. The remaining
term is the mixed product estimated in Cost. -/
theorem source_bound (hf : Rapid f) (hc : Continuous (source f v))
    (hv : ∀ x, ‖fderiv ℝ v x‖ ≤ B) (hm : Cost f v A) :
    Integrable (source f v) ∧ (∫ x, source f v x) ≤ 2*B*total f + A := by
  let M : Field := fun x => ‖fderiv ℝ f x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖
  have hi := ((density_integrable hf).const_mul (2*B)).add hm.2.2.1
  have hp (x : Point) : source f v x ≤ 2*B*density f x + M x := by
    have hb := (norm_nonneg (fderiv ℝ v x)).trans (hv x)
    have hg := mul_le_mul_of_nonneg_right
      (show ‖fderiv ℝ v x‖ ≤ 2*B by linarith [hv x]) (norm_nonneg (fderiv ℝ f x))
    have hh := mul_le_mul_of_nonneg_right (hv x) (norm_nonneg (fderiv ℝ (fderiv ℝ f) x))
    unfold source density M
    linarith only [hg,hh]
  have hs : Integrable (source f v) := by
    refine hi.mono' hc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (source_nonneg _ _ _)]
    exact hp x
  refine ⟨hs, (integral_mono hs hi hp).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ((density_integrable hf).const_mul (2*B)) hm.2.2.1, integral_const_mul]
  exact add_le_add le_rfl hm.2.2.2

/-- The scalar inequality on one physical trajectory, before averaging in the label. -/
theorem along {X : ℝ → Point} (h : Closed m f T θ u) (hX : Characteristic u T X)
    (ht : t ∈ Icc 0 T) :
    density (θ t) (X t) ≤ density f (X 0) + ∫ s in (0:ℝ)..t, source (θ s) (u s) (X s) := by
  have h₁ := grad_along_le h hX ht
  have h₂ := hess_along_le h hX ht
  simp only [norm_hess_diff, norm_hess] at h₂
  have hg := (grad_path_continuous h.1 h.2.2.1 hX.1).norm
  have hh := hess_cont_norm (hess_path_continuous h.1 h.2.2.1 hX.1)
  have hB := (grad_path_continuous h.1 h.2.2.2.1 hX.1).norm
  have hJ := hess_cont_norm (hess_path_continuous h.1 h.2.2.2.1 hX.1)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi := ((hB.mul hg).mono hsub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hj := (((((continuousOn_const (c := (2:ℝ))).mul hB).mul hh).add
    (hg.mul hJ)).mono hsub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have ha := (norm_sub_norm_le (fderiv ℝ (θ t) (X t)) (fderiv ℝ f (X 0))).trans h₁
  have hb := (norm_sub_norm_le (fderiv ℝ (fderiv ℝ (θ t)) (X t))
    (fderiv ℝ (fderiv ℝ f) (X 0))).trans h₂
  unfold density source
  have hsum := intervalIntegral.integral_add hi hj
  simp only [Pi.mul_apply, Pi.add_apply] at hsum
  linarith only [ha,hb,hsum]

end LogEuler.Plane.Rough.Envelope
