/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm
public import LogEuler.Euler.Lip

/-!
# Heat velocity increments controlled by one oscillation

At each spatial resolution approximate the field from below by a Lipschitz
envelope. For the envelope use the mass of the velocity kernel. The error
has amplitude at most one oscillation, so its contribution is bounded by
the translation estimate for the kernel.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal
namespace LogEuler.Plane.Rough

variable {f g : Field} {A h : ℝ}

private theorem subdivide (hb : ∀ z, |f z| ≤ A) (j n : ℕ) (x y : Point)
    (hd : ‖x-y‖ ≤ (n : ℝ) * ((2:ℝ)^j)⁻¹) :
    |f x - f y| ≤ (n : ℝ) * Zoom.osc f j := by
  induction n generalizing x y with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hd
    simp [hd]
  | succ n ih =>
    rw [Nat.cast_succ] at hd ⊢
    let z := y + ((n:ℝ)/(n+1)) • (x-y)
    have hx : x - z = ((n:ℝ)+1)⁻¹ • (x-y) := by
      have he : (1:ℝ) - n/(n+1:ℝ) = ((n:ℝ)+1)⁻¹ := by field_simp; ring
      rw [← he, sub_smul, one_smul, sub_add_eq_sub_sub]
    have hxz : ‖x-z‖ ≤ ((2:ℝ)^j)⁻¹ := by
      rw [hx,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (inv_mul_le_iff₀ (by positivity)).mpr hd
    have hzy : ‖z-y‖ ≤ (n:ℝ) * ((2:ℝ)^j)⁻¹ := by
      rw [show z-y = ((n:ℝ)/(n+1)) • (x-y) from add_sub_cancel_left _ _,
        norm_smul,Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left hd (show 0 ≤ (n:ℝ)/(n+1) by positivity)).trans_eq ?_
      field_simp
    rw [add_mul, one_mul, add_comm]
    exact (abs_sub_le (f x) (f z) (f y)).trans
      (add_le_add (Zoom.le_osc hb hxz) (ih z y hzy))

private theorem global_modulus (hb : ∀ z, |f z| ≤ A) (j : ℕ) (x y : Point) :
    |f x - f y| ≤ Zoom.osc f j + (2 ^ j * Zoom.osc f j) * ‖x - y‖ := by
  let r := ‖x-y‖ * 2^j
  have hd : ‖x-y‖ ≤ ((⌊r⌋₊+1:ℕ):ℝ) * ((2:ℝ)^j)⁻¹ := by
    rw [Nat.cast_succ, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one r).le
  refine (subdivide hb j _ x y hd).trans ?_
  rw [Nat.cast_succ]
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (Nat.floor_le (show 0 ≤ r by unfold r; positivity)) le_rfl) (Zoom.osc_nonneg f j)).trans_eq ?_
  unfold r
  ring

private theorem approx_lip (hb : ∀ z, |f z| ≤ A) (j : ℕ) :
    ∃ g : Field, LipschitzWith ⟨2^j * Zoom.osc f j,
      mul_nonneg (by positivity) (Zoom.osc_nonneg f j)⟩ g ∧
      (∀ x, |g x| ≤ A + Zoom.osc f j) ∧ (∀ x, |f x - g x| ≤ Zoom.osc f j) := by
  let K := (2:ℝ)^j * Zoom.osc f j
  have hk : 0 ≤ K := mul_nonneg (by positivity) (Zoom.osc_nonneg f j)
  let l := fun x y : Point => f y + K * ‖x-y‖
  let g := fun x => ⨅ y, l x y
  have hl (x y : Point) : f x - Zoom.osc f j ≤ l x y := by
    have ha := (le_abs_self _).trans (global_modulus hb j x y)
    unfold l K
    linarith
  have hu (x y : Point) : g x ≤ l x y :=
    ciInf_le ⟨f x - Zoom.osc f j, Set.forall_mem_range.mpr (hl x)⟩ y
  have herr (x : Point) : |f x - g x| ≤ Zoom.osc f j := by
    have hxf : g x ≤ f x := by simpa [l] using hu x x
    rw [abs_of_nonneg (sub_nonneg.mpr hxf)]
    exact sub_le_comm.mp (le_ciInf (hl x) : f x - Zoom.osc f j ≤ g x)
  refine ⟨g, ?_, ?_, herr⟩
  · apply LipschitzWith.of_le_add_mul
    intro x y
    rw [dist_eq_norm, ← sub_le_iff_le_add]
    change g x - K * ‖x-y‖ ≤ ⨅ z, l y z
    apply le_ciInf
    intro z
    have he := hu x z
    unfold l at he ⊢
    linarith [mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub x y z) hk]
  · intro x
    have hh : |g x| - |f x| ≤ Zoom.osc f j := (abs_sub_abs_le_abs_sub (g x) (f x)).trans (by rw [abs_sub_comm]; exact herr x)
    linarith [hb x]

private theorem bounded_pair (hh : 0 < h) (hg : Continuous g) (hb : ∀ z, |g z| ≤ A)
    (x : Point) : Integrable (fun z => g z • heatVector h (x-z)) := by
  have hi := (velocityHeat_l1 hh).1
  simp_rw [heatVector_eq_velocityHeat hh]
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  exact (hi.comp_sub_left x).bdd_smul A hg.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)

private theorem slice_bounded (hh : 0 < h) (hg : Continuous g) (hb : ∀ z, |g z| ≤ A)
    (x y : Point) :
    ‖sliceV g h x - sliceV g h y‖ ≤ A * (100/h * ‖x-y‖) := by
  unfold sliceV
  rw [← integral_sub (bounded_pair hh hg hb x) (bounded_pair hh hg hb y)]
  have hij := (velocityHeat_shift_integrable hh x y).norm
  calc
    _ ≤ ∫ z, A * ‖velocityHeat h (x-z) - velocityHeat h (y-z)‖ := by
      refine norm_integral_le_of_norm_le (hij.const_mul A) (Eventually.of_forall fun z => ?_)
      rw [← smul_sub, norm_smul, heatVector_eq_velocityHeat hh, heatVector_eq_velocityHeat hh,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)
    _ = A * ∫ z, ‖velocityHeat h (x-z) - velocityHeat h (y-z)‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (velocityHeat_shift hh x y)
      ((abs_nonneg _).trans (hb 0))

private theorem slice_lipschitz (hh : 0 < h) {K : ℝ≥0}
    (hg : LipschitzWith K g) (hb : ∀ z, |g z| ≤ A) (x y : Point) :
    ‖sliceV g h x - sliceV g h y‖ ≤ K * ‖x-y‖ * (2 / √h) := by
  have hi (v : Point) : Integrable (fun z => g (v-z) • velocityHeat h z) :=
    (velocityHeat_l1 hh).1.bdd_smul A
      (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb _)
  rw [sliceV_trans hh, sliceV_trans hh, ← integral_sub (hi x) (hi y)]
  calc
    _ ≤ ∫ z, (K * ‖x-y‖) * ‖velocityHeat h z‖ := by
      refine norm_integral_le_of_norm_le ((velocityHeat_l1 hh).1.norm.const_mul _)
        (Eventually.of_forall fun z => ?_)
      rw [← sub_smul, norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [sub_sub_sub_cancel_right] using hg.norm_sub_le (x-z) (y-z)
    _ = K * ‖x-y‖ * (∫ z, ‖velocityHeat h z‖) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (velocityHeat_l1 hh).2 (by positivity)

theorem slice_osc (hf : Continuous f) (hb : ∀ z, |f z| ≤ A)
    (hh : 0 < h) {j : ℕ} (hs : h * 4^j ≤ 1) (x y : Point) :
    ‖sliceV f h x - sliceV f h y‖ ≤ (102 * Zoom.osc f j * ‖x-y‖) / h := by
  obtain ⟨g,hg,hga,he⟩ := approx_lip hb j
  have decomp (v : Point) : sliceV f h v = sliceV g h v + sliceV (f-g) h v := by
    unfold sliceV
    simp only [Pi.sub_apply, sub_smul]
    rw [integral_sub (bounded_pair hh hf hb v) (bounded_pair hh hg.continuous hga v),
      add_sub_cancel]
  have hr : 2 ^ j * √h ≤ 1 := by
    have heq : ((2:ℝ) ^ j * √h)^2 = h * 4^j := by
      rw [mul_pow, sq_sqrt hh.le, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
      ring
    nlinarith [heq.trans_le hs]
  rw [decomp x, decomp y, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (slice_lipschitz hh hg hga x y)
    (slice_bounded hh (hf.sub hg.continuous) he x y)).trans ?_)
  change 2 ^ j * Zoom.osc f j * ‖x-y‖ * (2 / √h) + _ ≤ _
  have hw := Zoom.osc_nonneg f j
  have heq : 2 ^ j * Zoom.osc f j * ‖x-y‖ * (2 / √h) =
      2 ^ j * √h * (2 * Zoom.osc f j * ‖x-y‖ / h) := by
    field_simp
    rw [sq_sqrt hh.le]
  rw [heq]
  refine (add_le_add (mul_le_of_le_one_left (by positivity) hr) le_rfl).trans_eq ?_
  ring

theorem slice_mass (hf : Rapid f) (hl : (∫ z, |f z|) ≤ A)
    (hh : 0 < h) (x y : Point) :
    ‖sliceV f h x - sliceV f h y‖ ≤ (A * ‖x-y‖) / h^2 := by
  unfold sliceV
  rw [← integral_sub (heatVector_pair_integrable hf.integrable x hh)
    (heatVector_pair_integrable hf.integrable y hh)]
  calc
    _ ≤ ∫ z, |f z| * (1 / h^2 * ‖x-y‖) := by
      refine norm_integral_le_of_norm_le (hf.integrable.abs.mul_const _) ?_
      filter_upwards with z
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, heatVector_eq_velocityHeat hh,
        heatVector_eq_velocityHeat hh]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [sub_sub_sub_cancel_right] using velocityHeat_lip hh (x-z) (y-z)
    _ = (∫ z, |f z|) * (1 / h^2 * ‖x-y‖) := integral_mul_const _ _
    _ ≤ A * (1 / h^2 * ‖x-y‖) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by ring

end LogEuler.Plane.Rough
