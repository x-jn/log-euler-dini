/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.L2Space

/-! Weighted integral estimates for the low Fourier modes of the flux. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Rough.Weak.Low

/-- An integral Cauchy estimate with a pointwise product majorant.
The two factors can be chosen differently in space and time. -/
theorem cauchy {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℂ} {A B : α → ℝ}
    (hi : Integrable F μ) (ha : Integrable A μ) (hb : Integrable B μ)
    (ha₀ : ∀ x, 0 ≤ A x) (hb₀ : ∀ x, 0 ≤ B x)
    (h : ∀ᵐ x ∂μ, ‖F x‖^2 ≤ A x * B x) :
    ‖∫ x, F x ∂μ‖^2 ≤ (∫ x, A x ∂μ) * ∫ x, B x ∂μ := by
  have hx : MemLp (fun x => √(A x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable ha.aestronglyMeasurable)).2
    simpa only [Real.sq_sqrt (ha₀ _)] using ha
  have hy : MemLp (fun x => √(B x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hb.aestronglyMeasurable)).2
    simpa only [Real.sq_sqrt (hb₀ _)] using hb
  have hle := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun x => √(A x)) (g := fun x => √(B x)) (μ := μ)
    (ae_of_all _ fun x => Real.sqrt_nonneg _) (ae_of_all _ fun x => Real.sqrt_nonneg _)
    (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (ha₀ _),
    Real.sq_sqrt (hb₀ _)] at hle
  have hle' : ‖∫ x, F x ∂μ‖ ≤ √(∫ x, A x ∂μ) * √(∫ x, B x ∂μ) := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm
      (hx.integrable_mul hy) ?_).trans hle)
    filter_upwards [h] with x hx'
    change ‖F x‖ ≤ √(A x) * √(B x)
    rw [← Real.sqrt_mul (ha₀ x), ← Real.sqrt_sq (norm_nonneg (F x))]
    exact Real.sqrt_le_sqrt hx'
  simpa only [mul_pow, Real.sq_sqrt (integral_nonneg ha₀), Real.sq_sqrt (integral_nonneg hb₀)]
    using pow_le_pow_left₀ (norm_nonneg _) hle' 2

/-- The sheared product of the two squared Fourier amplitudes. -/
def pairSq (g : Spec) (k l : Point) : ℝ := ‖g (k-l)‖^2 * ‖g l‖^2

def conv (g : Spec) (k : Point) : ℝ := ∫ l, pairSq g k l

theorem pair_nonneg (g : Spec) (k l : Point) : 0 ≤ pairSq g k l :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem conv_nonneg (g : Spec) (k : Point) : 0 ≤ conv g k :=
  integral_nonneg (pair_nonneg g k)

theorem size_sq (g : Spec) : size g ^ 2 = squareNorm g :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem size_nn (g : Spec) : 0 ≤ size g := Real.sqrt_nonneg _

theorem conv_data {g : Spec} (hg : L2 g) :
    (∀ᵐ k ∂volume, Integrable (pairSq g k)) ∧ Integrable (conv g) ∧
    (∫ k, conv g k) = size g ^ 4 := by
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hi : Integrable (Function.uncurry (pairSq g)) (volume.prod volume) :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable (hg.2.mul_prod hg.2)
  refine ⟨hi.prod_right_ae, hi.integral_prod_left, ?_⟩
  unfold conv
  rw [integral_integral_swap hi]
  simp_rw [pairSq, integral_mul_const, integral_sub_right_eq_self (fun k => ‖g k‖^2)]
  rw [integral_const_mul, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, size_sq, pow_two]
  rfl

theorem norm_add_sq (u v : ℂ) : ‖u + v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  nlinarith only [sq_nonneg (‖u‖ - ‖v‖)]

theorem norm_sub_sq (u v : ℂ) : ‖u - v‖^2 ≤ 2 * (‖u‖^2 + ‖v‖^2) := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq u (-v)

/-- The time weight and its companion space-time density. The convolution
integrated over all frequencies costs at most the square of this weight. -/
def weight (g : Spec) : ℝ := 1 + size g ^ 3
def density (g : Spec) (k : Point) : ℝ := weight g + conv g k / weight g

theorem weight_ge (g : Spec) : 1 ≤ weight g :=
  le_add_of_nonneg_right (pow_nonneg (size_nn _) _)

theorem weight_pos (g : Spec) : 0 < weight g := zero_lt_one.trans_le (weight_ge g)

theorem density_nn (g : Spec) (k : Point) : 0 ≤ density g k :=
  add_nonneg (weight_pos _).le (div_nonneg (conv_nonneg _ _) (weight_pos _).le)

theorem quartic (g : Spec) : size g ^ 4 ≤ weight g ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  rcases le_total (size g) 1 with h|h
  · exact (pow_le_one₀ (size_nn _) h).trans (weight_ge g)
  exact (pow_le_pow_right₀ h (show 2 ≤ 3 by decide)).trans (le_add_of_nonneg_left zero_le_one)

theorem weight_density (g : Spec) (k : Point) :
    weight g * density g k = weight g ^ 2 + conv g k := by
  rw [density, mul_add, ← pow_two, mul_div_cancel₀ _ (weight_pos _).ne']

theorem density_lo (g : Spec) (k : Point) : 1 + conv g k ≤ weight g * density g k := by
  rw [weight_density]
  exact add_le_add (one_le_pow₀ (weight_ge _)) le_rfl

theorem density_hi (g : Spec) (k : Point) : size g ^ 4 ≤ weight g * density g k := by
  rw [weight_density]
  exact (quartic _).trans (le_add_of_nonneg_right (conv_nonneg _ _))

abbrev ball : Set Point := Metric.closedBall (0 : Point) 1

theorem mem_ball (k : Point) : k ∈ ball ↔ ‖k‖ ≤ 1 := by
  simp [ball, Metric.mem_closedBall]

end LogEuler.Plane.Rough.Weak.Low

