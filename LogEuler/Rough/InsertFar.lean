/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore
public import LogEuler.Rough.FarProfile
public import LogEuler.Rough.FarVelocity
public import LogEuler.Rough.FarScale
public import LogEuler.Higher.Laws

/-! Uniform spatial estimates outside a smaller transported annulus. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ}

/-- The estimate holds at all derivative orders and for every positive
logarithmic or double-logarithmic exponent. -/
theorem Enhanced.far (hm : Enhanced m) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {f : Field} {u : VectorField} {x : Point}, Rapid f → Velocity m f u →
        (∀ y, f y ≠ 0 → 2 ≤ L * ‖x - y‖) →
        ‖iteratedFDeriv ℝ j u x‖ ≤ C * m L * L^(1+j) * (∫ y, |f y|) := by
  have hex : ∃ (n : ℕ) (μ : Measure ℝ), SFinite μ ∧ Higher.Law n m μ := by
    obtain ⟨p,hp,rfl|rfl⟩ := hm
    · exact Higher.log_law hp
    · exact Higher.double_law hp
  obtain ⟨n, μ, _, hl⟩ := hex
  obtain ⟨C, hC, hb⟩ := Far.physical_far hl hm.slow
    (Far.normalized_far (Far.profile_bound n)) j
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with L hL
  intro f u x hf hv hsep
  exact hL hf hv (hv.smooth_of_bound hm.symb hf.moments) hsep

theorem Ring.mass_bound {f : Field} {R M A : ℝ} (hM : 0 < M) (hf : Rapid f)
    (hs : Ring R M f) (ha : ∀ y, |f y| ≤ A) :
    (∫ y, |f y|) ≤ (1 + volume.real (Metric.closedBall (0 : Point) R)) * A / M^2 := by
  let D := Metric.closedBall (0 : Point) R
  have hD : IsCompact D := isCompact_closedBall _ _
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have hz (y : Point) (hy : y ∉ D) : |f (M⁻¹ • y)| = 0 := by
    apply abs_eq_zero.mpr
    by_contra h
    apply hy
    have h' := (hs _ h).2
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hM).le, mul_inv_cancel_left₀ hM.ne'] at h'
    exact Metric.mem_closedBall.mpr ((dist_zero_right y).trans_le h')
  have hi : IntegrableOn (fun y : Point => |f (M⁻¹ • y)|) D :=
    ((Zoom.integrable_scale (inv_pos.mpr hM) (fun y => |f y|)).mpr
      hf.integrable.abs).integrableOn
  have hc : IntegrableOn (fun _ : Point => A) D := integrableOn_const hD.measure_ne_top
  rw [le_div_iff₀ (by positivity), mul_comm _ (M^2)]
  calc
    _ = ∫ y : Point, |f (M⁻¹ • y)| := by
      rw [Zoom.int_scale (inv_pos.mpr hM) (fun y => |f y|), inv_pow, inv_inv, smul_eq_mul]
    _ = ∫ y in D, |f (M⁻¹ • y)| := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ _ in D, A := setIntegral_mono_on hi hc hD.measurableSet (fun _ _ => ha _)
    _ ≤ (1 + volume.real D) * A := by
      rw [setIntegral_const, smul_eq_mul, add_mul, one_mul]
      exact le_add_of_nonneg_left hA

private theorem ring_separated {f : Field} {L R M : ℝ} {x : Point} (hL : 0 < L)
    (hR : 1 ≤ R) (hx : 4 ≤ L * ‖x‖) (hM : 4 * R * L ≤ M) (hs : Ring R M f) :
    ∀ y, f y ≠ 0 → 2 ≤ L * ‖x - y‖ := by
  intro y hy
  have hsmall : 4 * L * ‖y‖ ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hR)).mp
    rw [mul_one, show R * (4 * L * ‖y‖) = (4 * R * L) * ‖y‖ by ring]
    exact (mul_le_mul_of_nonneg_right hM (norm_nonneg y)).trans (hs _ hy).2
  have htri := norm_add_le (x-y) y
  rw [sub_add_cancel] at htri
  linarith only [hx, hsmall, mul_le_mul_of_nonneg_left htri hL.le]

/-- Small annuli contribute at most a squared ratio of physical radii.
The amplitude hypothesis itself forces the cost to be nonnegative. -/
theorem Enhanced.outer (hm : Enhanced m) (j : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {M w : ℝ} {f : Field} {u : VectorField} {x : Point},
        L ≤ M → 4 ≤ L * ‖x‖ → 4 * R * L ≤ M → Rapid f → Ring R M f →
        (∀ y, |f y| ≤ cost m w M) → Velocity m f u →
        ‖iteratedFDeriv ℝ j u x‖ ≤ C * w * (L/M)^2 * L^j / L := by
  obtain ⟨C, hC, hb⟩ := hm.far j
  let V := 1 + volume.real (Metric.closedBall (0 : Point) R)
  have hV : 0 < V := add_pos_of_pos_of_nonneg zero_lt_one measureReal_nonneg
  refine ⟨C * V, mul_pos hC hV, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hb] with L hL hfar
  intro M w f u x hLM hx hsep hf hs ha hv
  have hM := hL.trans_le hLM
  have hp := hm.slow.1 M hM
  have hmass : 0 ≤ ∫ y, |f y| := integral_nonneg fun _ => abs_nonneg _
  calc
    _ ≤ C * m L * L^(1+j) * (∫ y, |f y|) :=
      hfar hf hv (ring_separated hL hR hx hsep hs)
    _ ≤ C * m M * L^(1+j) * (∫ y, |f y|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hm.slow.2.1 L M hL hLM) hC.le) (by positivity)) hmass
    _ ≤ C * m M * L^(1+j) * (V * cost m w M / M^2) :=
      mul_le_mul_of_nonneg_left (hs.mass_bound hM hf ha) (by positivity)
    _ = _ := by
      rw [cost, pow_add, pow_one]
      field_simp

end LogEuler.Plane.Rough.Insert
