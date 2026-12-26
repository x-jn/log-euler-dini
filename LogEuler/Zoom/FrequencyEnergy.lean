/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Test
public import LogEuler.Zoom.DilationFourier
import LogEuler.Zoom.DilationCalculus
import LogEuler.Moments

/-! The frequency energy with one scalar gradient and two factors of the
multiplier. In dimension two, dilating both the spatial and frequency
variables cancels the length factor exactly. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Zoom

/-- Squared, multiplier-weighted gradient energy in angular frequencies,
before the Parseval factor. -/
def gradEnergy (m : ℝ → ℝ) (f : Field) : ℝ :=
  ∫ k : Point, sq k * (m (√(sq k)))^2 * sq (transform f k)

/-- Absolute convergence of the integral defining `gradEnergy`. -/
def GradFinite (m : ℝ → ℝ) (f : Field) : Prop :=
  Integrable (fun k : Point => sq k * (m (√(sq k)))^2 * sq (transform f k))

variable {m : ℝ → ℝ} {f : Field} {L : ℝ}

private def density (g : ℝ → ℝ) (f : Field) (k : Point) : ℝ :=
  sq k * (g (√(sq k)))^2 * sq (transform f k)

private theorem sq_nn (k : Point) : 0 ≤ sq k := by unfold sq; positivity

theorem gradEnergy_nonneg (m : ℝ → ℝ) (f : Field) : 0 ≤ gradEnergy m f :=
  integral_nonneg fun k => mul_nonneg (mul_nonneg (sq_nn k) (sq_nonneg _)) (sq_nn _)

private theorem dot_dilate (L : ℝ) (k x : Point) : dot (L • k) x = dot k (L • x) := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Fourier scaling for the amplitude `1 / m L`. -/
theorem transform_shrink (m : ℝ → ℝ) (hL : 0 < L) (f : Field) (k : Point) :
    transform (shrink m L f) (L • k) =
      ((m L)⁻¹ * (L^2)⁻¹) • transform f k := by
  rw [shrink_eq]
  apply Prod.ext
  · change (∫ x : Point, (m L)⁻¹ * f (L • x) * cos (dot (L • k) x)) =
      (m L)⁻¹ * (L^2)⁻¹ * (∫ x, f x * cos (dot k x))
    simp_rw [dot_dilate, mul_assoc (m L)⁻¹]
    rw [integral_const_mul, int_scale hL (fun x => f x * cos (dot k x)), smul_eq_mul]
  · change (∫ x : Point, -((m L)⁻¹ * f (L • x) * sin (dot (L • k) x))) =
      (m L)⁻¹ * (L^2)⁻¹ * (∫ x, -(f x * sin (dot k x)))
    simp_rw [dot_dilate, mul_assoc (m L)⁻¹, ← mul_neg (m L)⁻¹]
    rw [integral_const_mul, int_scale hL (fun x => -(f x * sin (dot k x))), smul_eq_mul]

private theorem sq_dilate (c : ℝ) (k : Point) : sq (c • k) = c^2 * sq k := by
  simp only [sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_add]

private theorem density_dilate (m : ℝ → ℝ) (hL : 0 < L) (f : Field) :
    (fun k : Point => density m (shrink m L f) (L • k)) =
      fun k => (L^2)⁻¹ * density (normalized m L) f k := by
  funext k
  rw [density, density, sq_dilate, sqrt_mul (sq_nonneg L), sqrt_sq hL.le,
    transform_shrink m hL, sq_dilate, normalized, div_eq_mul_inv]
  generalize (m L)⁻¹ = c
  field_simp

/-- Convergence of the scaled integral is equivalent to convergence for
the normalized symbol, including any behavior at the zero mode. -/
theorem gradFinite_shrink (m : ℝ → ℝ) (hL : 0 < L) (f : Field) :
    GradFinite m (shrink m L f) ↔ GradFinite (normalized m L) f := by
  change Integrable (density m (shrink m L f)) ↔ Integrable (density (normalized m L) f)
  rw [← integrable_scale hL (density m (shrink m L f)), density_dilate m hL f]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)) _

/-- Exact critical scaling of the frequency energy. -/
theorem gradEnergy_shrink (m : ℝ → ℝ) (hL : 0 < L) (f : Field) :
    gradEnergy m (shrink m L f) = gradEnergy (normalized m L) f := by
  change (∫ k, density m (shrink m L f) k) = ∫ k, density (normalized m L) f k
  apply mul_left_cancel₀ (by positivity : (L^2)⁻¹ ≠ 0)
  have h := int_scale hL (density m (shrink m L f))
  rw [smul_eq_mul, density_dilate m hL f, integral_const_mul] at h
  exact h.symm

private theorem sq_upper (k : Point) : sq k ≤ 2 * ‖k‖^2 := by
  have hx : k.1^2 ≤ ‖k‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le k)
  have hy : k.2^2 ≤ ‖k‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le k)
  rw [sq, two_mul]
  exact add_le_add hx hy

private def major (N : ℕ) (f : Field) (k : Point) : ℝ :=
  sq k * ((1+sq k)^N)^2 * sq (transform f k)

private theorem major_integrable (hf : Rapid f) (N : ℕ) : Integrable (major N f) := by
  obtain ⟨C, hC, hc⟩ := hf.spectrum.decay 0 0
  have hb : ∀ k, ‖transform f k‖ ≤ C := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Rapid.spectrum_apply] using hc
  have ht := hf.continuous_transform
  refine ((hf.moments (4*(N*2+1))).const_mul (2*C)).mono' ?_ ?_
  · unfold major sq
    fun_prop
  filter_upwards with k
  have hk := sq_nn k
  have hk' : 1+sq k ≤ (1+‖k‖)^4 := by
    nlinarith [sq_upper k, norm_nonneg k, pow_nonneg (norm_nonneg k) 3, sq_nonneg (‖k‖^2)]
  have h₁ : sq k * ((1+sq k)^N)^2 ≤ (1+‖k‖)^(4*(N*2+1)) := by
    rw [pow_mul (1+‖k‖), ← pow_mul, mul_comm (sq k)]
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (by positivity : 0 ≤ (1+sq k)^(N*2))) ?_
    rw [← pow_succ]
    exact pow_le_pow_left₀ (by positivity) hk' _
  have h₂ : sq (transform f k) ≤ 2*C * ‖transform f k‖ := by
    refine (sq_upper _).trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb k) (by norm_num))
      (norm_nonneg _)
  rw [major, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg hk (sq_nonneg _)) (sq_nn _))]
  exact (mul_le_mul h₁ h₂ (sq_nn _) (by positivity)).trans_eq (by ring)

private theorem density_le_major {N : ℕ}
    (hb : ∀ r : ℝ, 0 < r → ‖m r‖ ≤ (1+r^2)^N) (f : Field) (k : Point) :
    ‖density m f k‖ ≤ major N f k := by
  rcases (sq_nn k).eq_or_lt with hk | hk
  · simp [density, major, ← hk]
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hb _ (sqrt_pos.mpr hk))
  rw [Real.norm_eq_abs, sq_abs, sq_sqrt hk.le] at h
  rw [density, major, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg hk.le (sq_nonneg _)) (sq_nn _))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hk.le) (sq_nn _)

private theorem density_measurable (hf : Rapid f)
    (hm : Measurable (fun k : Point => m (√(sq k)))) :
    AEStronglyMeasurable (density m f) volume := by
  have ht := hf.continuous_transform
  have hq : Continuous sq := by unfold sq; fun_prop
  exact ((hq.measurable.mul (hm.pow_const 2)).mul (hq.comp ht).measurable).aestronglyMeasurable

theorem gradFinite_symbol (hm : SymbolBound m) (hf : Rapid f) : GradFinite m f := by
  obtain ⟨N, hn⟩ := hm.2
  have h : Measurable (fun k : Point => m (√(sq k))) :=
    hm.1.comp (by unfold sq; fun_prop)
  exact (major_integrable hf N).mono' (density_measurable hf h)
    (Eventually.of_forall (density_le_major (fun r _ => hn r) f))

theorem gradFinite_euler (hf : Rapid f) : GradFinite (doublePower 0) f :=
  gradFinite_symbol (SymbolBound.doublePower_bound le_rfl) hf

private theorem scaled_measurable (hm : Higher.Slowly m) (hf : Rapid f) (hL : 0 < L) :
    AEStronglyMeasurable (density (normalized m L) f) volume := by
  have hr : Measurable (fun r : ℝ => normalized m L |r|) := by
    refine measurable_of_continuousOn_compl_singleton (0:ℝ) ?_
    have hp : MapsTo (fun r : ℝ => L * |r|) {0}ᶜ (Ioi 0) :=
      fun _ hr => mul_pos hL (abs_pos.mpr hr)
    exact (hm.2.2.2.2.comp (continuous_const.mul continuous_abs).continuousOn hp).div_const _
  have h : Measurable (fun k : Point => √(sq k)) := by unfold sq; fun_prop
  apply density_measurable hf
  simpa only [Function.comp_def, abs_of_nonneg (sqrt_nonneg _)] using hr.comp h

/-- Absolute convergence holds for every scale, with no convention for
the symbol on nonpositive radii. -/
theorem gradFinite_normalized (hm : Higher.Slowly m) (hf : Rapid f) (hL : 0 < L) :
    GradFinite (normalized m L) f := by
  obtain ⟨N, hN⟩ := Slowly.majorant hm
  exact (major_integrable hf N).mono' (scaled_measurable hm hf hL)
    (Eventually.of_forall (density_le_major (hN L hL) f))

theorem normalized_energy_tendsto (hm : Higher.Slowly m) (hf : Rapid f) :
    Tendsto (fun L => gradEnergy (normalized m L) f) atTop
      (𝓝 (gradEnergy (doublePower 0) f)) := by
  obtain ⟨N, hN⟩ := Slowly.majorant hm
  change Tendsto (fun L => ∫ k, density (normalized m L) f k) atTop
    (𝓝 (∫ k, density (doublePower 0) f k))
  refine tendsto_integral_filter_of_dominated_convergence (major N f) ?_ ?_
    (major_integrable hf N) ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL using scaled_measurable hm hf hL
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      using Eventually.of_forall (density_le_major (hN L hL) f)
  filter_upwards with k
  rcases (sq_nn k).eq_or_lt with hk | hk
  · simp [density, ← hk]
  simpa only [density, doublePower, rpow_zero] using
    (((Slowly.ratio hm (sqrt_pos.mpr hk)).pow 2).const_mul (sq k)).mul_const
      (sq (transform f k))

/-- The exact multiplier energy of the shrinking datum converges to the
Euler energy of the fixed profile. -/
theorem limit_energy (hm : Higher.Slowly m) (hf : Rapid f) :
    (∀ᶠ L : ℝ in atTop, GradFinite m (shrink m L f)) ∧
    Tendsto (fun L => gradEnergy m (shrink m L f)) atTop (𝓝 (gradEnergy (doublePower 0) f)) := by
  constructor
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact (gradFinite_shrink m hL f).mpr (gradFinite_normalized hm hf hL)
  refine (normalized_energy_tendsto hm hf).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL using (gradEnergy_shrink m hL f).symm

end LogEuler.Plane.Zoom
