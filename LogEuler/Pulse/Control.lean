/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Tools
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Velocity control for two spatial scales in Euler

The norm of the Biot–Savart kernel has degree −1. Against a translated
weight on scale r its integral therefore costs one power of r. If the
observation point is separated from the small source, the kernel is
bounded there and the area factor r² survives.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace LogEuler.Plane.Pulse
open Picard.Tail

variable {r R M a b L : ℝ} {g : Field} {w : Point → Point}

private theorem kernel_id : heatKernel (volume.restrict (Ioi 0)) = K :=
  funext fun z => (Euler.kernel_formula z).2

private theorem scale_kernel (hr : 0 < r) (z : Point) : K (r • z) = r⁻¹ • K z := by
  have hq : sq (r • z) = r^2 * sq z := by
    simp only [sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_add]
  have hv : ((r • z).2, -(r • z).1) = r • (z.2,-z.1) := by simp [Prod.smul_mk]
  rw [K, K, hq, hv, smul_smul, smul_smul]
  congr 1
  field_simp

private theorem decay_kernel {z : Point} (hz : 0 < ‖z‖) : ‖K z‖ ≤ 1 / ‖z‖ := by
  have hs : ‖z‖^2 ≤ sq z := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
    rcases le_total |z.1| |z.2| with ha | ha
    · rw [max_eq_right ha, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left ha, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have he : ‖z‖^2 ≤ 2*π*sq z :=
    hs.trans (le_mul_of_one_le_left (sq_nn z) (by linarith [Real.two_le_pi]))
  have hp : 0 < 2*π*sq z := lt_of_lt_of_le (by positivity) he
  rw [K, norm_smul, Real.norm_of_nonneg (by positivity),
    show ‖(z.2,-z.1)‖ = ‖z‖ by simp [Prod.norm_def, max_comm]]
  refine (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
    (by positivity : 0 < ‖z‖^2) he) hz.le).trans_eq ?_
  field_simp

private def density (r : ℝ) (x z : Point) : ℝ := weightR r (x-z) * ‖K z‖

private theorem density_nonneg (hr : 0 < r) (x z : Point) : 0 ≤ density r x z := by
  unfold density weightR
  positivity

/-- The weight at unit scale controls all positive scales by homogeneity. -/
private theorem density_bound (hr : 0 < r) (x : Point) :
    Integrable (density r x) ∧ (∫ z, density r x z) ≤ Euler.bound * r := by
  have hK : KernelBound K Euler.bound := by rw [← kernel_id]; exact Euler.kernel_bound
  let F := fun z => weight (r⁻¹ • x - z) * ‖K z‖
  have hF : Integrable F ∧ (∫ z, F z) ≤ Euler.bound := hK.centered (r⁻¹ • x)
  have he : density r x = fun z => r⁻¹ * F (r⁻¹ • z) := by
    funext z
    dsimp only [density, F]
    rw [← smul_sub, weight_eq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
      ← div_eq_inv_mul ‖x-z‖ r, scale_kernel (inv_pos.mpr hr), inv_inv, norm_smul,
      Real.norm_of_nonneg hr.le, weightR]
    field_simp
  rw [Measure.volume_eq_prod ℝ ℝ] at hF ⊢
  rw [he]
  refine ⟨(hF.1.comp_smul (inv_ne_zero hr.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ F hr.le,
    show Module.finrank ℝ Point = 2 by simp [Point, Module.finrank_prod], smul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hF.2 hr.le)
  field_simp

private theorem weight_floor (hr : 0 < r) {y : Point} (hy : ‖y‖ ≤ r) :
    1 ≤ 16 * weightR r y := by
  have hp : 1 + ‖y‖ / r ≤ 2 := by linarith [(div_le_one hr).mpr hy]
  rw [weightR, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) hp 4).trans_eq (by norm_num)

private theorem density_floor (hr : 0 < r) {x z : Point} (hz : ‖x-z‖ ≤ r) :
    ‖K z‖ ≤ 16 * density r x z := by
  rw [density, ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (weight_floor hr hz)

/-- A common majorization for arbitrary small-source densities. The second
density only needs to dominate the kernel on the small translated box. -/
private theorem split_bound (hg : Rapid g) (hw : Velocity (doublePower 0) g w)
    (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : ∀ z, M < ‖z‖ → g z = 0)
    (hu : ∀ z, |g z| ≤ a+b) (ho : ∀ z, r ≤ ‖z‖ → |g z| ≤ a)
    (x : Point) {W : Point → ℝ} (hi : Integrable W) (hn : ∀ z, 0 ≤ W z)
    (hd : ∀ z, ‖x-z‖ ≤ r → ‖K z‖ ≤ 16 * W z) :
    ‖w x‖ ≤ 16*a * (Euler.bound * M) + 16*b * (∫ z, W z) := by
  obtain ⟨hj,hj'⟩ := density_bound hM x
  rw [hw.by_kernel hg Euler.represents x, kernel_id]
  calc
    _ ≤ ∫ z, 16*a * density M x z + 16*b * W z := by
      refine norm_integral_le_of_norm_le ((hj.const_mul (16*a)).add (hi.const_mul (16*b))) ?_
      filter_upwards with z
      simp only [norm_smul, Real.norm_eq_abs]
      have hz₀ := mul_nonneg (show 0 ≤ 16*b by positivity) (hn z)
      by_cases hz : ‖x-z‖ ≤ M
      · have hh : a * ‖K z‖ ≤ 16*a * density M x z :=
          (mul_le_mul_of_nonneg_left (density_floor hM hz) ha).trans_eq (by ring)
        rcases le_total r ‖x-z‖ with h | h
        · exact (mul_le_mul_of_nonneg_right (ho _ h) (norm_nonneg _)).trans
            (hh.trans (le_add_of_nonneg_right hz₀))
        · refine (mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)).trans ?_
          rw [add_mul]
          exact add_le_add hh ((mul_le_mul_of_nonneg_left (hd _ h) hb).trans_eq (by ring))
      · rw [hs _ (lt_of_not_ge hz), abs_zero, zero_mul]
        exact add_nonneg (mul_nonneg (by positivity) (density_nonneg hM x z)) hz₀
    _ ≤ _ := by
      rw [integral_add (hj.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hj' (by positivity)) le_rfl

private theorem separated {x z : Point} (hM : 0 < M) (hr : 0 < r) (hMr : M*r ≤ 1/2)
    (hx : 1 ≤ M * ‖x‖) (hz : ‖x-z‖ ≤ r) :
    ‖K z‖ ≤ 16 * (2*M * weightR r (x-z)) := by
  have hd : ‖x‖ ≤ r + ‖z‖ := (norm_le_norm_sub_add x z).trans (add_le_add hz le_rfl)
  have hp : 1 ≤ 2*M * ‖z‖ := by
    linarith only [hx,hMr,mul_le_mul_of_nonneg_left hd hM.le]
  have hn : 0 < ‖z‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hp) (by positivity)
  refine (decay_kernel hn).trans (((div_le_iff₀ hn).mpr hp).trans ?_)
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) (weight_floor hr hz)

/-- The small component contributes at order L⁻¹ everywhere, and at order
L⁻² on the separated exterior. Only its support and amplitude enter. -/
theorem control : KernelControl := by
  intro R hR
  let D := max 1 (48 * Euler.bound * R)
  refine ⟨D, le_max_left _ _, fun M hM => ?_⟩
  let A := 16 * Euler.bound * M
  let B := 288 * M * R^2 * (∫ z : Point, weight z)
  let C := max 1 (max A B)
  have hA : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hB : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro g w a b L hg hw ha hb hL hs hu ho
  have hp := zero_lt_one.trans_le hR
  have hm := zero_lt_one.trans_le hM
  have hℓ : 0 < L := lt_of_lt_of_le (by positivity) hL
  let r := 3*R/L
  have hr : 0 < r := by unfold r; positivity
  have hMr : M*r ≤ 1/2 := by
    unfold r
    rw [← mul_div_assoc, div_le_iff₀ hℓ]
    linarith only [hL]
  have hout (z : Point) (hz : r ≤ ‖z‖) : |g z| ≤ a :=
    ho z (by rw [mul_comm L]; exact (div_le_iff₀ hℓ).mp hz)
  constructor
  · intro x
    obtain ⟨hi,hi'⟩ := density_bound hr x
    refine (split_bound hg hw hm ha hb hs hu hout x hi (density_nonneg hr x)
      (fun _ hz => density_floor hr hz)).trans ?_
    refine add_le_add ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hA ha))
      ((mul_le_mul_of_nonneg_left hi' (by positivity)).trans ?_)
    · unfold A
      ring
    · have hd : 48 * Euler.bound * R ≤ D := le_max_right _ _
      refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd hb) hℓ.le)
      unfold r
      ring
  · intro x hx
    obtain ⟨hi,hi'⟩ := heat_weight_scale hr x
    have hn (z : Point) : 0 ≤ 2*M * weightR r (x-z) := by unfold weightR; positivity
    refine (split_bound hg hw hm ha hb hs hu hout x (hi.const_mul (2*M)) hn
      (fun _ hz => separated hm hr hMr hx hz)).trans ?_
    rw [integral_const_mul, hi', mul_add C]
    refine add_le_add ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hA ha))
      ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hB (by positivity)))
    · unfold A
      ring
    · unfold B r
      ring

end LogEuler.Plane.Pulse
