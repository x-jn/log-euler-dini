/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Uniqueness
public import LogEuler.Rough.ReferenceWeak
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pointwise uniqueness of the scalar and the velocity on the closed slab

The weak trace theorem gives equality almost everywhere in frequency,
at each time separately. Plancherel applies to the scalar difference
since both fields are integrable and bounded. Spatial continuity then
identifies the representatives, including at the final time.
-/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a b p T : ℝ} {f g : Field} {θ ϑ : History} {u v : Wind}

/-- The weighted Dini exponents of the two representatives can differ.
Only their continuity, boundedness and integrability enter this argument. -/
theorem Weak.eq_of_spec_ae (hf : InX a f) (hg : InX b g)
    (he : Weak.spec f =ᵐ[volume] Weak.spec g) : f = g := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  let F : Point → ℂ := fun x => ↑(f x - g x)
  have hi : Integrable F := (hC.l1.1.sub hD.l1.1).ofReal
  have hb (x : Point) : ‖F x‖ ≤ C + D := by
    rw [show F x = ↑(f x - g x) from rfl,Complex.norm_real]
    exact (norm_sub_le _ _).trans (add_le_add
      (by rw [Real.norm_eq_abs]; exact hC.2.1.1 x)
      (by rw [Real.norm_eq_abs]; exact hD.2.1.1 x))
  have hi₂ : Integrable (fun x => ‖F x‖^2) := by
    refine (hi.norm.const_mul (C+D)).mono' ?_ ?_
    · simp_rw [pow_two]
      exact hi.aestronglyMeasurable.norm.mul hi.aestronglyMeasurable.norm
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have hphase (k : Point) : oscillation F k = Weak.spec f k - Weak.spec g k := by
    rw [oscillation,Reference.spec_eq hC.l1.1,Reference.spec_eq hD.l1.1,
      ← integral_sub (Reference.phase_integrable hC.l1.1 k)
        (Reference.phase_integrable hD.l1.1 k)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Reference.phase,F,show dot x k = dot k x by unfold dot; ring,
      Complex.ofReal_sub,mul_sub]
  have hz : (∫ k, ‖oscillation F k‖^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [he] with k hk
    simp [hphase,hk]
  have hzero : (∫ x, ‖F x‖^2) = 0 := by
    rw [(oscillation_norm hi hi₂).2] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)
  have heq := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi₂).mp hzero
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [heq] with x hx
    have hx' : ‖F x‖^2 = 0 := hx
    have hF : F x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx')
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hF)
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  exact Measure.eq_of_ae_eq hfg hC.1 hD.1

/-- Physical uniqueness up to the closed endpoint. Only the first
velocity needs bounded continuous first derivatives on compact
subintervals strictly preceding the endpoint. -/
theorem Solves.unique (hm : Weak.good m p) (hs : Solves m a f T θ u)
    (hu : OneCont (Ico 0 T) u) (hs' : Solves m b f T ϑ v) :
    ∀ t ∈ Icc 0 T, ϑ t = θ t ∧ v t = u t := by
  have htrace := Weak.uniqueTrace hm hs hu
  have hspec := htrace.2 _ (reference_solution hm.1 hm.2 hs')
  intro t ht
  have he := Weak.eq_of_spec_ae (hs'.2.2.1.1 t ht) (hs.2.2.1.1 t ht) (hspec t ht)
  have hv := hs'.2.2.2.2.1 t ht
  rw [he] at hv
  exact ⟨he,funext fun x => (hv.2.2 x).2.trans ((hs.2.2.2.2.1 t ht).2.2 x).2.symm⟩

end LogEuler.Plane.Rough
