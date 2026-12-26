/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Sob
public import LogEuler.Zoom.EnergyUniformMoment
public import LogEuler.Zoom.One

/-! A uniform bound for the Fourier transform of the smooth Sobolev
approximants. The L¹ limit transfers the bound to the original scalar. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace LogEuler.Plane.Rough

variable {f g : Field} {a b : ℝ}

namespace Fourier

theorem phase_integrable (hf : Integrable f) (k : Point) :
    Integrable (fun x => f x * cos (dot k x)) ∧
    Integrable (fun x => -(f x * sin (dot k x))) := by
  have hd : Continuous (fun x => dot k x) := by unfold dot; fun_prop
  exact ⟨hf.mul_bdd (continuous_cos.comp hd).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using abs_cos_le_one (dot k x)),
    (hf.mul_bdd (continuous_sin.comp hd).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using abs_sin_le_one (dot k x))).neg⟩

theorem transform_le (hf : Integrable f) (k : Point) : ‖transform f k‖ ≤ ∫ x, ‖f x‖ := by
  rw [transform,Prod.norm_def]
  refine max_le (norm_integral_le_of_norm_le hf.norm ?_) (norm_integral_le_of_norm_le hf.norm ?_)
  · filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs (cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  · filter_upwards with x
    rw [norm_neg,norm_mul,Real.norm_eq_abs (sin _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

theorem transform_sub_le (hf : Integrable f) (hg : Integrable g) (k : Point) :
    ‖transform f k - transform g k‖ ≤ ∫ x, ‖f x - g x‖ := by
  have he : transform (f-g) k = transform f k - transform g k := by
    have hc : (fun x => (f-g) x * cos (dot k x)) =
        fun x => f x * cos (dot k x) - g x * cos (dot k x) :=
      funext fun _ => sub_mul _ _ _
    have hs : (fun x => -((f-g) x * sin (dot k x))) =
        fun x => -(f x * sin (dot k x)) - -(g x * sin (dot k x)) := by
      funext x
      rw [Pi.sub_apply,sub_mul,neg_sub]
      abel
    unfold transform
    rw [hc,hs,integral_sub (phase_integrable hf k).1 (phase_integrable hg k).1,
      integral_sub (phase_integrable hf k).2 (phase_integrable hg k).2]
    rfl
  rw [← he]
  exact transform_le (hf.sub hg) k

theorem transform_tendsto {g : ℕ → Field} (hf : Integrable f) (hg : ∀ n, Integrable (g n))
    (hl : Tendsto (fun n => ∫ x, ‖g n x - f x‖) atTop (𝓝 0)) (k : Point) :
    Tendsto (fun n => transform (g n) k) atTop (𝓝 (transform f k)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => transform_sub_le (hg n) hf k) hl

private theorem direction_norm (hf : Rapid f) (d k : Point) :
    ‖transform (fun x => fderiv ℝ f x d) k‖ = ‖transform f k‖ * |dot k d| := by
  rw [Zoom.transform_direction hf,Prod.norm_def,Prod.norm_def,max_mul_of_nonneg _ _ (abs_nonneg _)]
  simp only [norm_mul,norm_neg,Real.norm_eq_abs]
  exact max_comm _ _

private theorem unit_direction (k : Point) : ∃ d : Point, ‖d‖ = 1 ∧ |dot k d| = ‖k‖ := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |k.1| |k.2| with h|h
  · exact ⟨(0,1),by simp [Prod.norm_def],by simp [dot,max_eq_right h]⟩
  · exact ⟨(1,0),by simp [Prod.norm_def],by simp [dot,max_eq_left h]⟩

end Fourier

/-- Two derivatives in a coordinate selected by the frequency suffice
for the exact maximum norm on the product plane. -/
theorem SobBound.transform_le (hb : SobBound f b) (hf : Rapid f) (k : Point) :
    ‖transform f k‖ * (1+‖k‖^2) ≤ 2*b := by
  obtain ⟨d,hd,hk⟩ := Fourier.unit_direction k
  let F := fun x => fderiv ℝ f x d
  let G := fun x => fderiv ℝ F x d
  have hF : Rapid F := Zoom.rapid_direction hf d
  have hG : Rapid G := Zoom.rapid_direction hF d
  have h := Fourier.transform_le hG.integrable k
  unfold G at h
  rw [Fourier.direction_norm hF] at h
  unfold F at h
  rw [Fourier.direction_norm hf,hk,mul_assoc,← pow_two] at h
  have hi : (∫ x, ‖G x‖) ≤ b := by
    refine (integral_mono hG.integrable.norm (hb 2 le_rfl).1.norm ?_).trans (hb 2 le_rfl).2
    intro x
    refine ((fderiv ℝ F x).le_opNorm d).trans ?_
    rw [hd,mul_one]
    exact Zoom.direction_gradient_le hf hd x
  rw [mul_add,mul_one,two_mul]
  exact add_le_add ((Fourier.transform_le hf.integrable k).trans hb.l1.2) (h.trans hi)

/-- The multiplier estimate for the limit uses the true integrals of
the scalar, without using a classical Hessian at a rough point. -/
theorem XBound.transform_le (hf : XBound a f b) (k : Point) :
    ‖transform f k‖ * (1+‖k‖^2) ≤ 2*b := by
  obtain ⟨g,hg,hb⟩ := hf.2.2
  have ht := Fourier.transform_tendsto hf.l1.1 (fun n => (hg.1 n).integrable) hg.l1 k
  exact le_of_tendsto (ht.norm.mul_const _) (Eventually.of_forall fun n =>
    (hb n).transform_le (hg.1 n) k)

end LogEuler.Plane.Rough
