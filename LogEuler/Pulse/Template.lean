/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Core
import LogEuler.Plateau
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! An antisymmetric shell whose hyperbolic response grows at least linearly. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

/-- Stretching preserves planar volume because the two one-dimensional
dilation factors are reciprocal. -/
private theorem stretch_measure (s : ℝ) : MeasurePreserving (stretch s) volume volume := by
  refine ⟨by unfold stretch; fun_prop, ?_⟩
  rw [Measure.volume_eq_prod ℝ ℝ]
  change Measure.map (Prod.map (exp s * ·) (exp (-s) * ·))
    ((volume : Measure ℝ).prod volume) = _
  rw [← Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _),
    Real.map_volume_mul_left (exp_pos _).ne', Real.map_volume_mul_left (exp_pos _).ne',
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), exp_neg, inv_inv, ← abs_mul,
    inv_mul_cancel₀ (exp_pos _).ne', abs_one, ENNReal.ofReal_one, one_smul]

private theorem un_stretch (s : ℝ) (z : Point) : stretch (-s) (stretch s z) = z := by
  ext <;> simp [stretch, exp_neg, (exp_pos s).ne']

private theorem stretch_integral (s : ℝ) (g : Field) :
    (∫ z, g (stretch s z)) = ∫ z, g z := by
  let e : Point ≃ᵐ Point :=
    { toFun := stretch s
      invFun := stretch (-s)
      left_inv := un_stretch s
      right_inv := fun z => by simpa using un_stretch (-s) z
      measurable_toFun := (stretch_measure s).measurable
      measurable_invFun := (stretch_measure (-s)).measurable }
  exact (stretch_measure s).integral_comp e.measurableEmbedding g

private def cutoff (z : Point) : ℝ :=
  smoothTransition (sq z - 1) * smoothTransition (9 - sq z)

private theorem cut_nonneg (z : Point) : 0 ≤ cutoff z :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

private theorem cut_one : cutoff (2, 1) = 1 := by
  have hs : sq (2, 1) = 5 := by norm_num [sq]
  rw [cutoff, hs, smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 5-1),
    smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 9-5), one_mul]

private theorem cut_range {z : Point} (hz : cutoff z ≠ 0) : 1 < sq z ∧ sq z < 9 := by
  constructor
  · by_contra! h
    exact hz (by rw [cutoff, smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul])
  · by_contra! h
    exact hz (by rw [cutoff, smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), mul_zero])

private theorem cut_compact : HasCompactSupport cutoff := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (-3:ℝ)) (b := 3)).prod (isCompact_Icc (a := (-3:ℝ)) (b := 3))) ?_
  intro z hz
  have h := (cut_range hz).2
  unfold sq at h
  change (-3 ≤ z.1 ∧ z.1 ≤ 3) ∧ (-3 ≤ z.2 ∧ z.2 ≤ 3)
  constructor
  · exact ⟨by nlinarith [sq_nonneg z.2], by nlinarith [sq_nonneg z.2]⟩
  · exact ⟨by nlinarith [sq_nonneg z.1], by nlinarith [sq_nonneg z.1]⟩

private theorem cut_smooth : ContDiff ℝ ∞ cutoff := by
  unfold cutoff sq
  fun_prop

private theorem shell_mul {g : Field} (hg : ContDiff ℝ ∞ g) (ho : OddOdd g) :
    Shell (fun z => g z * cutoff z) := by
  have hc : HasCompactSupport (fun z => g z * cutoff z) := cut_compact.mul_left (f := g)
  refine ⟨rapid_of_smooth_compact (hg.mul cut_smooth) hc, ?_, hc, 1/2, by norm_num, ?_⟩
  · intro x y
    obtain ⟨h₁, h₂⟩ := ho x y
    simp [h₁, h₂, cutoff, sq]
  · intro z hz
    have hx := (norm_fst_le z).trans hz
    have hy := (norm_snd_le z).trans hz
    rw [Real.norm_eq_abs, abs_le] at hx hy
    have hq : sq z ≤ 1 := by unfold sq; nlinarith
    simp [cutoff, smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq)]

private theorem scaled_sq_pos {z : Point} (hz : z ≠ 0) (s : ℝ) :
    0 < sq (stretch s z) := by
  have hn : stretch s z ≠ 0 := by
    intro he
    apply hz
    rw [← un_stretch s z, he]
    simp [stretch]
  by_contra! h
  apply hn
  unfold sq at h
  exact Prod.ext (by rw [Prod.fst_zero]; nlinarith [sq_nonneg (stretch s z).2])
    (by rw [Prod.snd_zero]; nlinarith [sq_nonneg (stretch s z).1])

private theorem packet {g : Field} (hg : Shell g) (s : ℝ) :
    Continuous (fun z => g z * H (stretch s z)) ∧
      Integrable (fun z => g z * H (stretch s z)) := by
  have hc : Continuous (fun z => g z * H (stretch s z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      obtain ⟨r, hr, he⟩ := hg.2.2.2
      refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [Metric.closedBall_mem_nhds (0:Point) hr] with x hx
      rw [he x (mem_closedBall_zero_iff.mp hx), zero_mul]
    · refine hg.1.1.continuous.continuousAt.mul ?_
      exact ContinuousAt.div (by unfold stretch; fun_prop) (by unfold stretch sq; fun_prop)
        (mul_ne_zero pi_pos.ne' (pow_ne_zero _ (scaled_sq_pos hz s).ne'))
  exact ⟨hc, hc.integrable_of_hasCompactSupport
    (hg.2.2.1.mul_right (f' := fun z => H (stretch s z)))⟩

private def positiveShell (z : Point) : ℝ := (z.1 * z.2) * cutoff z

private def signedShell (z : Point) : ℝ := ((z.1^2 - z.2^2) * (z.1 * z.2)) * cutoff z

private theorem positive_shell : Shell positiveShell := by
  apply shell_mul (g := fun z => z.1 * z.2) (by fun_prop)
  intro x y
  simp

private theorem signed_shell : Shell signedShell := by
  apply shell_mul (g := fun z => (z.1^2 - z.2^2) * (z.1 * z.2)) (by fun_prop)
  intro x y
  simp

/-- A shell giving a strictly positive Euler moment. -/
theorem exists_positive : ∃ G, Shell G ∧ 0 < moment G := by
  refine ⟨positiveShell, positive_shell, ?_⟩
  have hg := packet positive_shell 0
  have hz (z : Point) : stretch 0 z = z := by simp [stretch]
  simp_rw [hz] at hg
  apply integral_pos_of_integrable_nonneg_ne_zero (x := (2, 1)) hg.1 hg.2
  · intro z
    change 0 ≤ positiveShell z * H z
    rw [show positiveShell z * H z = (z.1 * z.2)^2 * cutoff z / (π * (sq z)^2)
      by unfold positiveShell H; ring]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (cut_nonneg _)) (by positivity)
  · rw [positiveShell, cut_one]
    unfold H sq
    norm_num

private theorem cut_swap (z : Point) : cutoff z.swap = cutoff z := by
  simp [cutoff, sq, add_comm]

private theorem sign_swap (z : Point) : signedShell z.swap = -signedShell z := by
  simp only [signedShell, cut_swap, Prod.fst_swap, Prod.snd_swap]
  ring

private theorem exchange (f : Field) : (∫ z : Point, f z.swap) = ∫ z, f z := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact integral_prod_swap f

private theorem moment_zero : moment signedShell = 0 := by
  have he := exchange (fun z => signedShell z * H z)
  have hs (z : Point) : H z.swap = H z := by simp [H, sq, add_comm, mul_comm]
  simp_rw [sign_swap, hs, neg_mul, integral_neg] at he
  unfold moment
  linarith

private def intensity (z : Point) : ℝ := ((z.1^2-z.2^2) * (z.1*z.2))^2 * cutoff z

private theorem intensity_nonneg (z : Point) : 0 ≤ intensity z :=
  mul_nonneg (sq_nonneg _) (cut_nonneg _)

private theorem intensity_mass : Integrable intensity ∧ 0 < ∫ z, intensity z := by
  have hc : Continuous intensity :=
    (show Continuous (fun z : Point => ((z.1^2-z.2^2) * (z.1*z.2))^2) by fun_prop).mul
      cut_smooth.continuous
  have hi : Integrable intensity := hc.integrable_of_hasCompactSupport
    (cut_compact.mul_left (f := fun z : Point => ((z.1^2-z.2^2) * (z.1*z.2))^2))
  refine ⟨hi, integral_pos_of_integrable_nonneg_ne_zero (x := (2,1)) hc hi intensity_nonneg ?_⟩
  rw [intensity, cut_one]
  norm_num

private def piece (s : ℝ) (z : Point) : ℝ := signedShell z * H (stretch (-s) z)

private def q (s : ℝ) (z : Point) : ℝ := sq (stretch (-s) z)

private def widthBound : ℝ := 9 * (exp 1)^2

private theorem widthBound_pos : 0 < widthBound := by unfold widthBound; positivity

private theorem q_formula (s : ℝ) (z : Point) :
    q s z = exp (-s)^2 * z.1^2 + exp s^2 * z.2^2 := by
  simp [q, stretch, sq, mul_pow]

private theorem q_upper {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {z : Point}
    (hz : cutoff z ≠ 0) : 0 < q s z ∧ q s z ≤ widthBound := by
  obtain ⟨h₁, h₂⟩ := cut_range hz
  have hn : z ≠ 0 := by
    intro he
    subst z
    norm_num [sq] at h₁
  refine ⟨scaled_sq_pos hn _, ?_⟩
  have hneg : -s ≤ 1 := by linarith [hs.1]
  calc
    _ = exp (-s)^2 * z.1^2 + exp s^2 * z.2^2 := q_formula s z
    _ ≤ exp 1^2 * z.1^2 + exp 1^2 * z.2^2 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le
          (exp_le_exp.mpr hneg) _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le
          (exp_le_exp.mpr hs.2) _) (sq_nonneg _))
    _ = sq z * exp 1^2 := by unfold sq; ring
    _ ≤ widthBound := mul_le_mul_of_nonneg_right h₂.le (sq_nonneg _)

private theorem q_sum {s : ℝ} (hs : 0 ≤ s) {z : Point} (hz : cutoff z ≠ 0) :
    1 ≤ q s z + q s z.swap := by
  have h₁ : 1 ≤ exp s^2 := one_le_pow₀ (one_le_exp hs)
  have he : 1 ≤ exp (-s)^2 + exp s^2 := h₁.trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [show q s z + q s z.swap = (exp (-s)^2 + exp s^2) * sq z by
    simp only [q_formula, Prod.fst_swap, Prod.snd_swap, sq]; ring]
  exact one_le_mul_of_one_le_of_one_le he (cut_range hz).1.le

private theorem q_gap {s : ℝ} (hs : 0 ≤ s) : 2 * s ≤ exp s^2 - exp (-s)^2 := by
  have hn : exp (-s)^2 ≤ 1 := pow_le_one₀ (exp_pos (-s)).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  nlinarith [add_one_le_exp s, sq_nonneg (exp s - 1)]

private theorem H_formula (s : ℝ) (z : Point) :
    H (stretch (-s) z) = z.1 * z.2 / (π * q s z^2) := by
  have h : (stretch (-s) z).1 * (stretch (-s) z).2 = z.1 * z.2 := by
    simp only [stretch, neg_neg, mul_mul_mul_comm (exp (-s)) z.1, ← exp_add,
      neg_add_cancel, exp_zero, one_mul]
  rw [H, h, q]

/-- Pairing the two coordinate orders produces a square of the angular
factor. The sign is then independent of the position in the shell. -/
private theorem pair_eq (s : ℝ) (z : Point) (h₁ : 0 < q s z) (h₂ : 0 < q s z.swap) :
    piece s z + piece s z.swap =
      intensity z * (exp s^2 - exp (-s)^2) * (q s z + q s z.swap) /
        (π * (q s z)^2 * (q s z.swap)^2) := by
  have hd : q s z.swap - q s z = (exp s^2 - exp (-s)^2) * (z.1^2 - z.2^2) := by
    simp only [q_formula, Prod.fst_swap, Prod.snd_swap]
    ring
  have hsq : q s z.swap^2 - q s z^2 =
      (q s z + q s z.swap) * ((exp s^2 - exp (-s)^2) * (z.1^2 - z.2^2)) := by
    rw [← hd]
    ring
  calc
    _ = signedShell z * (z.1 * z.2) * (q s z.swap^2 - q s z^2) /
        (π * (q s z)^2 * (q s z.swap)^2) := by
      simp only [piece, sign_swap, H_formula, Prod.fst_swap, Prod.snd_swap]
      field_simp
      ring
    _ = _ := by rw [hsq]; unfold signedShell intensity; ring

private def denominator : ℝ := π * widthBound^2 * widthBound^2

private theorem denominator_pos : 0 < denominator := by
  have := widthBound_pos
  unfold denominator
  positivity

private theorem pair_lower {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (z : Point) :
    (2 * s / denominator) * intensity z ≤ piece s z + piece s z.swap := by
  by_cases hz : cutoff z = 0
  · simp [piece, signedShell, intensity, cut_swap, hz]
  have hsw : cutoff z.swap ≠ 0 := by rwa [cut_swap]
  obtain ⟨h₁, h₁'⟩ := q_upper hs hz
  obtain ⟨h₂, h₂'⟩ := q_upper hs hsw
  have hdn : π * q s z^2 * q s z.swap^2 ≤ denominator :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le h₁' _) pi_pos.le)
      (pow_le_pow_left₀ h₂.le h₂' _) (sq_nonneg _) (by positivity)
  have hx := intensity_nonneg z
  have hy : 0 ≤ 2 * s := mul_nonneg zero_le_two hs.1
  rw [pair_eq s z h₁ h₂]
  calc
    _ = intensity z * (2*s) / denominator := by ring
    _ ≤ intensity z * (2*s) / (π * q s z^2 * q s z.swap^2) :=
      div_le_div_of_nonneg_left (mul_nonneg hx hy) (by positivity) hdn
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_left (q_gap hs.1) hx).trans
        (le_mul_of_one_le_right (mul_nonneg hx (hy.trans (q_gap hs.1))) (q_sum hs.1 hz))

private theorem paired_moment (s : ℝ) :
    Integrable (fun z => piece s z + piece s z.swap) ∧
    (∫ z, piece s z + piece s z.swap) = 2 * moment (signedShell ∘ stretch s) := by
  have hi : Integrable (piece s) := (packet signed_shell (-s)).2
  have hj : Integrable (fun z : Point => piece s z.swap) := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
    exact hi.swap
  have he : moment (signedShell ∘ stretch s) = ∫ z, piece s z := by
    rw [← stretch_integral s (piece s)]
    simp only [piece, un_stretch, moment, Function.comp_apply]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, exchange, he, two_mul]

/-- The signed template has zero moment at rest. Its stretched moment
admits a positive linear lower bound on the whole interval `[0,1]`. -/
theorem exists_response : ∃ F d, Response F d := by
  obtain ⟨hi, hpos⟩ := intensity_mass
  refine ⟨signedShell, (∫ z, intensity z) / denominator, signed_shell, moment_zero,
    div_pos hpos denominator_pos, ?_⟩
  intro s hs
  obtain ⟨hj, he⟩ := paired_moment s
  have hb : (∫ z, (2 * s / denominator) * intensity z) ≤ ∫ z, piece s z + piece s z.swap :=
    integral_mono (hi.const_mul _) hj (pair_lower hs)
  rw [integral_const_mul, he] at hb
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp
  exact le_trans (le_of_eq (by ring)) hb

end LogEuler.Plane.Pulse
