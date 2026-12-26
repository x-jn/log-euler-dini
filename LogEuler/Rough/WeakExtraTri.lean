/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakExtraWeight
import LogEuler.Rough.WeakCubicBasic

/-! Absolute convergence and the two-pole error in the relative energy. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

namespace Extra

def coeff : ℝ := √(∫ k, W k ^ 2)

theorem coeff_nonneg : 0 ≤ coeff := sqrt_nonneg _

private theorem cross_bound (k l : Point) : |cross l k| ≤ 2 * ‖l‖ * ‖k-l‖ := by
  have he : cross l k = cross l (k-l) := by simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [he,cross]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ : |l.1| * |(k-l).2| ≤ ‖l‖ * ‖k-l‖ :=
    mul_le_mul (norm_fst_le l) (norm_snd_le (k-l)) (abs_nonneg _) (norm_nonneg _)
  have h₂ : |l.2| * |(k-l).1| ≤ ‖l‖ * ‖k-l‖ :=
    mul_le_mul (norm_snd_le l) (norm_fst_le (k-l)) (abs_nonneg _) (norm_nonneg _)
  linarith only [h₁,h₂]

/-- The cross product puts the derivative on the middle factor. In this
ordering the first factor is in L¹ and both remaining factors are in L². -/
private theorem estimate {A F G : Spec} {V : Field}
    (hA : Measurable A) (hF : L2 F) (hG : Measurable G)
    (hi : Integrable (fun k => (‖k‖ * ‖F k‖)^2))
    (hv : Measurable V) (hn : ∀ k, 0 ≤ V k) (hs : Integrable (fun k => V k ^ 2))
    (ha : ∀ k, ‖k‖ * ‖A k‖ ≤ W k * V k) (hg : ∀ k, ‖G k‖ ≤ V k) :
    Integrable (Function.uncurry (form A F G)) (volume.prod volume) ∧
    ‖trilinear A F G‖ ≤ 2 * coeff * √(∫ k, (‖k‖ * ‖F k‖)^2) * (∫ k, V k ^ 2) := by
  let U := fun k => 2 * (W k * V k)
  let f := mul (fun k => ‖k‖) F
  have he (k : Point) : ‖f k‖ = ‖k‖ * ‖F k‖ := by
    rw [show f k = (‖k‖:ℂ) * F k from rfl, norm_mul, Complex.norm_real, norm_norm]
  have hf : L2 f := by
    refine ⟨(Complex.measurable_ofReal.comp measurable_id.norm).mul hF.1, ?_⟩
    simp_rw [he]
    exact hi
  have hsize : size f = √(∫ k, (‖k‖ * ‖F k‖)^2) := by
    simp only [size, squareNorm, he]
  have hmul := Cubic.cauchy W_nonneg hn W_square hs
  have hU : Measurable U := measurable_const.mul (measurable_W.mul hv)
  have hU' (k : Point) : 0 ≤ U k :=
    mul_nonneg (by norm_num) (mul_nonneg (W_nonneg k) (hn k))
  have hsum : (∫ k, U k) ≤ 2 * (coeff * √(∫ k, V k ^ 2)) := by
    unfold U
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmul.2 (by norm_num)
  have hpair := (Cubic.leg Cubic.right hf hU hv hU' hn (hmul.1.const_mul 2) hs).swap
  let T := Function.uncurry (form A F G)
  have hm : Measurable T := by
    have hc : Measurable (fun z : Point × Point => (cross z.2 z.1 : ℂ)) := by
      unfold cross
      fun_prop
    exact ((hc.mul (hA.comp measurable_snd)).mul
      (hF.1.comp (measurable_fst.sub measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp (hG.comp measurable_fst))
  have hl (z : Point × Point) : ‖T z‖ ≤ U z.2 * V z.1 * ‖f (z.1-z.2)‖ := by
    obtain ⟨k,l⟩ := z
    change ‖form A F G k l‖ ≤ U l * V k * ‖f (k-l)‖
    rw [form, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_conj, he]
    calc
      _ ≤ 2 * ‖l‖ * ‖k-l‖ * ‖A l‖ * ‖F (k-l)‖ * ‖G k‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (cross_bound k l) (norm_nonneg _))
          (norm_nonneg _)) (norm_nonneg _)
      _ = 2 * (‖l‖ * ‖A l‖) * ‖G k‖ * (‖k-l‖ * ‖F (k-l)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (ha l) (by norm_num))
          (hg k) (norm_nonneg _) (hU' l)) (by positivity)
  have ht : Integrable T Cubic.μ := hpair.1.mono' hm.aestronglyMeasurable
    (Eventually.of_forall hl)
  refine ⟨ht, ?_⟩
  have heq : trilinear A F G = ∫ z, T z ∂Cubic.μ := (integral_prod T ht).symm
  rw [heq]
  refine ((norm_integral_le_integral_norm _).trans
    ((integral_mono ht.norm hpair.1 hl).trans hpair.2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (sqrt_nonneg _))
    (show 0 ≤ size f from sqrt_nonneg _)).trans_eq ?_
  rw [hsize, mul_assoc 2, mul_assoc coeff, Real.mul_self_sqrt (integral_nonneg
    (fun k => sq_nonneg (V k)))]
  ring

theorem positive_error {m : ℝ → ℝ} {p : ℝ} (hm : good m p) {D : ℝ} (hD : 0 < D)
    (hc : ∀ k, Q m p k ≤ D ∧ W k ≤ D * Q m p k)
    {d F : Spec} (hE : finite (Q m p) d) (hd : L2 d) (hF : L2 F)
    (hi : Integrable (fun k => (‖k‖ * ‖F k‖)^2)) :
    Integrable (Function.uncurry (form (mul (extra p) d) F (mul (Q m p) d)))
      (volume.prod volume) ∧
    ‖trilinear (mul (extra p) d) F (mul (Q m p) d)‖ ≤
      (2 * coeff * D) * √(∫ k, (‖k‖ * ‖F k‖)^2) * energy (Q m p) d := by
  let V := fun k => √(D * (Q m p k * ‖d k‖^2))
  have hv : Measurable V := (measurable_const.mul
    ((Q_measurable hm).mul (hd.1.norm.pow_const 2))).sqrt
  have hn (k : Point) : 0 ≤ V k := sqrt_nonneg _
  have he (k : Point) : V k ^ 2 = D * (Q m p k * ‖d k‖^2) :=
    sq_sqrt (mul_nonneg hD.le (mul_nonneg (Q_nonneg hm k) (sq_nonneg _)))
  have hs : Integrable (fun k => V k ^ 2) := by
    simp_rw [he]
    exact hE.const_mul _
  have ha (k : Point) : ‖k‖ * ‖mul (extra p) d k‖ ≤ W k * V k := by
    rw [mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (extra_nonneg p k),
      ← mul_assoc]
    apply (sq_le_sq₀ (mul_nonneg (mul_nonneg (norm_nonneg _) (extra_nonneg p k)) (norm_nonneg _))
      (mul_nonneg (W_nonneg k) (hn k))).mp
    rw [mul_pow, mul_pow (W k), he]
    exact (mul_le_mul_of_nonneg_right (energy_decay k (hc k).2) (sq_nonneg _)).trans_eq
      (by ring)
  have hg (k : Point) : ‖mul (Q m p) d k‖ ≤ V k := by
    apply (sq_le_sq₀ (norm_nonneg _) (hn k)).mp
    rw [mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Q_nonneg hm k), mul_pow,
      pow_two (Q m p k), he, ← mul_assoc D]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hc k).1 (Q_nonneg hm k)) (sq_nonneg _)
  have hA : Measurable (mul (extra p) d) :=
    (Complex.measurable_ofReal.comp (extra_measurable p)).mul hd.1
  have hG : Measurable (mul (Q m p) d) :=
    (Complex.measurable_ofReal.comp (Q_measurable hm)).mul hd.1
  obtain ⟨ht, hb⟩ := estimate hA hF hG hi hv hn hs ha hg
  refine ⟨ht, hb.trans_eq ?_⟩
  simp_rw [he]
  rw [integral_const_mul, energy]
  ring

end Extra

/-- The additional term is controlled by the gradient of the reference
field and the relative energy. Absolute integrability is on the full
product space, with no annular support assumption. -/
theorem extra_trilinear {m : ℝ → ℝ} {p : ℝ} (hm : good m p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d F : Spec, finite (Q m p) d → L2 d → L2 F →
      Integrable (fun k => (‖k‖ * ‖F k‖)^2) →
      Integrable (Function.uncurry (form (mul (extra p) d) F (mul (Q m p) d)))
        (volume.prod volume) ∧
      ‖trilinear (mul (extra p) d) F (mul (Q m p) d)‖ ≤
        C * √(∫ k, (‖k‖ * ‖F k‖)^2) * energy (Q m p) d := by
  by_cases hp : 1 < p
  · obtain ⟨D,hD,hc⟩ := Extra.comparison hm hp
    exact ⟨2 * Extra.coeff * D, mul_nonneg (mul_nonneg (by norm_num)
      Extra.coeff_nonneg) hD.le, fun _ _ => Extra.positive_error hm hD hc⟩
  · refine ⟨0, le_rfl, fun d F _ _ _ _ => ?_⟩
    constructor
    · have hz : Function.uncurry (form (mul (extra p) d) F (mul (Q m p) d)) =
          (0 : Point × Point → ℂ) := by
        funext z
        obtain ⟨k,l⟩ := z
        simp [form, mul, extra, hp]
      rw [hz]
      exact integrable_zero _ _ _
    · simp [trilinear, form, mul, extra, hp]

end LogEuler.Plane.Rough.Weak
