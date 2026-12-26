/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakCubic

/-! Absolute trilinear estimates for the energy identity. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Weak

open scoped ComplexConjugate

namespace Pairing

variable {m : ℝ → ℝ} {p b : ℝ} {R : Field} {g h f : Spec}

theorem cross_bound (l k : Point) : |cross l k| ≤ 2 * ‖k‖ * ‖l‖ := by
  have hf (x : Point) : |x.1| ≤ ‖x‖ := (Real.norm_eq_abs x.1) ▸ norm_fst_le x
  have hs (x : Point) : |x.2| ≤ ‖x‖ := (Real.norm_eq_abs x.2) ▸ norm_snd_le x
  unfold cross
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (hf l) (hs k) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (hs l) (hf k) (abs_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

theorem estimate (hm : good m p) (hR : ∀ k, 0 ≤ R k) (g h f : Spec) (k l : Point) :
    ‖form (mul R h) f (mul (Q m p) g) k l‖ ≤
      2 * (Vel (Q m p) g k * Vel R h l * ‖f (k-l)‖) := by
  simp only [form, mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hR l), abs_of_nonneg (Q_nonneg hm k), Vel]
  have h₁ := hR l
  have h₂ := Q_nonneg hm k
  calc
    _ ≤ 2 * ‖k‖ * ‖l‖ * (R l * ‖h l‖) * ‖f (k-l)‖ * (Q m p k * ‖g k‖) := by
      gcongr
      exact cross_bound l k
    _ = _ := by ring

theorem measurable (hm : good m p) (hR : Measurable R) (hg : L2 g) (hh : L2 h)
    (hf : L2 f) :
    Measurable (Function.uncurry (form (mul R h) f (mul (Q m p) g))) := by
  have hQ := Q_measurable hm
  have hg' := hg.1
  have hh' := hh.1
  have hf' := hf.1
  have hx : Measurable (fun z : Point × Point => cross z.2 z.1) := by
    unfold cross
    fun_prop
  have hu : Measurable (mul R h) := (Complex.measurable_ofReal.comp hR).mul hh'
  have hv : Measurable (mul (Q m p) g) := (Complex.measurable_ofReal.comp hQ).mul hg'
  exact (((Complex.measurable_ofReal.comp hx).mul (hu.comp measurable_snd)).mul
    (hf'.comp (measurable_fst.sub measurable_snd))).mul
    (Complex.continuous_conj.measurable.comp (hv.comp measurable_fst))

theorem bound (hm : good m p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : Field} {g h f : Spec} {b : ℝ},
      (R = P m ∨ R = Q m p) → L2 g → L2 h → L2 f → regular (Q m p) g →
      0 ≤ b → (p = 0 → ∀ k, ‖h k‖ ≤ b) →
      Integrable (Function.uncurry (form (mul R h) f (mul (Q m p) g))) (volume.prod volume) ∧
      (∫ k, ‖∫ l, form (mul R h) f (mul (Q m p) g) k l‖) ≤
        C * (size g + √(∫ k, Vel (Q m p) g k ^ 2)) * (size h+b) * size f := by
  obtain ⟨C,hC,h⟩ := cubic_bound hm
  refine ⟨2*C, by positivity, ?_⟩
  intro R g h' f b hR hg hh hf hv hb he
  obtain ⟨hi,hb'⟩ := h hR hg hh hf hv hb he
  let M := fun k l => Vel (Q m p) g k * Vel R h' l * ‖f (k-l)‖
  let F := form (mul R h') f (mul (Q m p) g)
  have hiF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hi.const_mul 2).mono' (measurable hm (weight_measurable hm hR) hg hh hf).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => estimate hm (weight_nonneg hm hR) g h' f z.1 z.2
  refine ⟨hiF, ?_⟩
  calc
    _ ≤ ∫ k, 2 * ∫ l, M k l := by
      apply integral_mono_ae hiF.integral_prod_left.norm (hi.integral_prod_left.const_mul 2)
      filter_upwards [hi.prod_right_ae] with k hk
      rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le (hk.const_mul 2)
        (ae_of_all _ fun l => estimate hm (weight_nonneg hm hR) g h' f k l)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Pairing

end LogEuler.Plane.Rough.Weak
