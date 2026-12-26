/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Carried
public import LogEuler.Pulse.Kernel
public import LogEuler.Zoom.DilationFourier

/-! The response of a transported shell under the Euler moment.
A fixed exterior error can be made small before the dilation. The
inner error has a scale-independent integral by homogeneity. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

private def cover (M : ℝ) : Field :=
  (Metric.closedBall (0 : Point) M).indicator (fun _ => M^2 / π)

private theorem cover_nn (M : ℝ) (z : Point) : 0 ≤ cover M z := by
  unfold cover
  exact indicator_nonneg (fun _ _ => div_nonneg (sq_nonneg _) Real.pi_pos.le) z

private theorem cover_int (M : ℝ) : Integrable (cover M) := by
  rw [cover, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact integrableOn_const (isCompact_closedBall _ _).measure_ne_top

private theorem cover_mass (M : ℝ) : 0 ≤ ∫ z, cover M z :=
  integral_nonneg (cover_nn M)

private theorem sq_dom (z : Point) : ‖z‖^2 ≤ sq z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
  rcases le_total |z.1| |z.2| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

private theorem H_le_cover {M : ℝ} {z : Point}
    (h₁ : 1 ≤ M*‖z‖) (h₂ : ‖z‖ ≤ M) : |H z| ≤ cover M z := by
  have hq := (sq_nonneg ‖z‖).trans (sq_dom z)
  have hx : 1 ≤ M^2 * sq z := calc
    _ ≤ (M*‖z‖)^2 := one_le_pow₀ h₁
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_dom z) (sq_nonneg _)
  have hp : 0 < sq z := hq.lt_of_ne fun he => by rw [← he] at hx; linarith
  have hz : z ∈ Metric.closedBall (0 : Point) M := mem_closedBall_zero_iff.mpr h₂
  rw [H, cover, indicator_of_mem hz, abs_div, abs_of_pos (by positivity : 0 < π * (sq z)^2)]
  apply (div_le_iff₀ (by positivity : 0 < π * (sq z)^2)).mpr
  calc
    |z.1*z.2| ≤ sq z := by
      rw [sq, abs_mul]
      nlinarith [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2,
        sq_nonneg z.1, sq_nonneg z.2]
    _ ≤ M^2 * sq z * sq z := le_mul_of_one_le_left hq hx
    _ = (M^2 / π) * (π * (sq z)^2) := by field_simp

private theorem H_scale {L : ℝ} (hL : 0 < L) (z : Point) :
    H z = L^2 * H (L • z) := by
  have hs : sq (L • z) = L^2 * sq z := by
    simp only [sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_add]
  by_cases hz : sq z = 0
  · simp [H, hs, hz]
  rw [H, H, hs]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp

private def zoomMass (L : ℝ) (g : Field) : Field :=
  fun z => L^2 * g (L • z)

private theorem zoom_mass_int {L : ℝ} (hL : 0 < L) {g : Field}
    (hg : Integrable g) : Integrable (zoomMass L g) :=
  ((Zoom.integrable_scale hL g).mpr hg).const_mul _

private theorem zoom_mass_eq {L : ℝ} (hL : 0 < L) (g : Field) :
    (∫ z, zoomMass L g z) = ∫ z, g z := by
  unfold zoomMass
  rw [integral_const_mul, Zoom.int_scale hL g, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity : L^2 ≠ 0)]

private theorem H_le_zoom {R L : ℝ} (hL : 0 < L) {z : Point}
    (h₁ : 1 ≤ 3*R*(L*‖z‖)) (h₂ : L*‖z‖ ≤ 3*R) :
    |H z| ≤ zoomMass L (cover (3*R)) z := by
  have he : ‖L • z‖ = L*‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
  rw [← he] at h₁ h₂
  rw [H_scale hL z, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (H_le_cover h₁ h₂) (sq_nonneg _)

private theorem moment_scale (g : Field) {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hi : Integrable (fun z => c * g (L • z) * H z)) :
    Integrable (fun z => g z * H z) ∧
    (∫ z, c * g (L • z) * H z) = c * moment g := by
  have h : (fun z => c * g (L • z) * H z) =
      fun z => c * zoomMass L (fun x => g x * H x) z := by
    funext z
    rw [H_scale hL z]
    unfold zoomMass
    ring
  constructor
  · rw [h] at hi
    have h₁ := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne')
      (zoomMass L (fun z => g z * H z))).mp hi
    have h₂ := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : L^2 ≠ 0))
      (fun z => g (L • z) * H (L • z))).mp h₁
    exact (Zoom.integrable_scale hL (fun z => g z * H z)).mp h₂
  · rw [h, integral_const_mul, zoom_mass_eq hL, moment]

private theorem dual_bound {w : Field} {L M R a b : ℝ}
    (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : Continuous w)
    (hs : ∀ z, w z ≠ 0 →
      (1 ≤ M*‖z‖ ∧ ‖z‖ ≤ M ∧ |w z| ≤ a) ∨
      (1 ≤ 3*R*(L*‖z‖) ∧ L*‖z‖ ≤ 3*R ∧ |w z| ≤ b)) :
    Integrable (fun z => w z * H z) ∧
      |moment w| ≤ a * (∫ z, cover M z) + b * (∫ z, cover (3*R) z) := by
  let g : Field := fun z => a * cover M z + b * zoomMass L (cover (3*R)) z
  have ho := (cover_int M).const_mul a
  have hi := (zoom_mass_int hL (cover_int (3*R))).const_mul b
  have hg : Integrable g := ho.add hi
  have hg' (z : Point) : ‖w z * H z‖ ≤ g z := by
    have h₁ := mul_nonneg ha (cover_nn M z)
    have h₂ : 0 ≤ b * zoomMass L (cover (3*R)) z :=
      mul_nonneg hb (mul_nonneg (sq_nonneg _) (cover_nn _ _))
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz : w z = 0
    · rw [hz, abs_zero, zero_mul]
      exact add_nonneg h₁ h₂
    rcases hs z hz with ⟨hx, hy, he⟩ | ⟨hx, hy, he⟩
    · exact le_add_of_le_of_nonneg
        (mul_le_mul he (H_le_cover hx hy) (abs_nonneg _) ha) h₂
    · exact le_add_of_nonneg_of_le h₁
        (mul_le_mul he (H_le_zoom hL hx hy) (abs_nonneg _) hb)
  have hm : Measurable H := by unfold H sq; fun_prop
  refine ⟨hg.mono' (hw.measurable.mul hm).aestronglyMeasurable
      (Eventually.of_forall hg'), ?_⟩
  have h := norm_integral_le_of_norm_le hg (Eventually.of_forall hg')
  unfold g at h
  rw [Real.norm_eq_abs, integral_add ho hi, integral_const_mul, integral_const_mul,
    zoom_mass_eq hL] at h
  exact h

private theorem moment_diff {f g s : Field} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hf : Integrable (fun z => f z * H z)) (hg : Integrable (fun z => g z * H z))
    (he : Integrable (fun z => (g z - f z - c*s (L • z)) * H z)) :
    Integrable (fun z => s z * H z) ∧
    moment (fun z => g z - f z - c*s (L • z)) = moment g - moment f - c*moment s := by
  have h₁ : Integrable (fun z => g z * H z - f z * H z) := hg.sub hf
  have h₂ : Integrable (fun z => c*s (L • z) * H z) := by
    exact (h₁.sub he).congr (Eventually.of_forall fun z => by dsimp; ring)
  have eq : (fun z => (g z - f z - c*s (L • z)) * H z) =
      fun z => g z * H z - f z * H z - c*s (L • z) * H z := by
    funext z
    ring
  obtain ⟨i, e⟩ := moment_scale s hL hc h₂
  refine ⟨i, ?_⟩
  unfold moment at e ⊢
  rw [eq, integral_sub h₁ h₂, integral_sub hg hf, e]

/-- An error supported in the two annuli costs a fixed multiple of c²t
in the true central compression. Only the constant in the inner estimate
and its unscaled outer radius enter this multiple. -/
theorem gain_error {F : Field} {R C : ℝ} (hf : Shell F) (hr : 1 ≤ R) (hc : 0 < C)
    (ha : Carried F R C) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {f T θ u B c}, Shell f → Closed (doublePower 0) f T θ u →
        1 ≤ B → B*T ≤ 1 → Cap u T B → 0 < c →
        ∀ᶠ L : ℝ in atTop, ∀ {η v},
          Closed (doublePower 0) (addShell f F c L) T η v → Cap v T B →
          ∀ t ∈ Icc 0 T,
            Integrable (fun z => F (stretch (action u t) z) * H z) ∧
            |rate (v t) - rate (u t) -
              c * moment (F ∘ stretch (action u t))| ≤ D*c^2*t := by
  let I := fun r : ℝ => ∫ z, cover r z
  have hi (r : ℝ) : 0 ≤ I r := cover_mass r
  refine ⟨1 + C*I (3*R), add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hc.le (hi _)), ?_⟩
  intro f T θ u B c hF hu hB hT hcap hpos
  obtain ⟨M, -, hM⟩ := ha hF hu hB hT hcap hpos
  let δ := c^2 / (R + I M)
  have hD : 0 < R + I M := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hr) (hi _)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hpos) hD
  have hsmall : δ * I M ≤ c^2 := calc
    _ ≤ δ * (R + I M) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (zero_le_one.trans hr)) hδ.le
    _ = c^2 := div_mul_cancel₀ _ hD.ne'
  filter_upwards [hM δ hδ, eventually_gt_atTop (0:ℝ)] with L hj hL
  intro η v hv hvCap t ht
  obtain ⟨hθ, hη, hs⟩ := hj hv hvCap t ht
  obtain ⟨iθ, eθ⟩ := kernel_rate hθ (hu.2.2.2.2.2 t ht).2.1
  obtain ⟨iη, eη⟩ := kernel_rate hη (hv.2.2.2.2.2 t ht).2.1
  let s := F ∘ stretch (action u t)
  let w : Field := fun z => η t z - θ t z - c * s (L • z)
  have hw : Continuous w := by
    have hf' := hf.1.1.continuous
    have hθ' := hθ.1.1.continuous
    have hη' := hη.1.1.continuous
    have hstretch : Continuous (fun z : Point => stretch (action u t) (L • z)) := by
      unfold stretch
      fun_prop
    exact (hη'.sub hθ').sub (continuous_const.mul (hf'.comp hstretch))
  have hb : 0 ≤ C*c^2*t := mul_nonneg (mul_nonneg hc.le (sq_nonneg _)) ht.1
  obtain ⟨iw, hw'⟩ := dual_bound (R := R) (M := M)
    hL (mul_nonneg hδ.le ht.1) hb hw hs
  have hbudget : |moment w| ≤ (1 + C*I (3*R))*c^2*t := by
    refine hw'.trans ?_
    calc
      δ*t*I M + C*c^2*t*I (3*R) = δ*I M*t + C*c^2*t*I (3*R) := by ring
      _ ≤ c^2*t + C*c^2*t*I (3*R) := add_le_add (mul_le_mul_of_nonneg_right hsmall ht.1) le_rfl
      _ = (1 + C*I (3*R))*c^2*t := by ring
  obtain ⟨i, he⟩ := moment_diff (c := c) (s := s) hL hpos iθ iη iw
  refine ⟨i, ?_⟩
  unfold w at hbudget
  rw [he] at hbudget
  rw [eθ, eη]
  exact hbudget

/-- Every carried shell gives a one-sided gain, with a constant independent
of the old solution and the common cap. -/
theorem gain {F : Field} {R C : ℝ} (hf : Shell F) (hr : 1 ≤ R) (hc : 0 < C)
    (ha : Carried F R C) : ∃ D : ℝ, 0 < D ∧ Increase F D := by
  obtain ⟨D, hd, h⟩ := gain_error hf hr hc ha
  refine ⟨D, hd, ?_⟩
  intro f T θ u B c hF hu hB hT hcap hpos
  filter_upwards [h hF hu hB hT hcap hpos] with L hL
  intro η v hv hvCap t ht
  have he := (abs_le.mp (hL hv hvCap t ht).2).1
  linarith only [he]

end LogEuler.Plane.Pulse
