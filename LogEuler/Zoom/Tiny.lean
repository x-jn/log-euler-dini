/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.WindowCore

/-! Uniform integral bounds on dilating fields with two bounded derivatives. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {f : Field} {R A ε L : ℝ}

/-- A bounded jet with fixed compact support has a uniform integral bound. -/
private theorem jet_integral (hf : Rapid f) (hz : ∀ x, R < ‖x‖ → f x = 0)
    {b : ℕ} (ha : ∀ x, ‖iteratedFDeriv ℝ b f x‖ ≤ A) :
    Integrable (iteratedFDeriv ℝ b f) ∧
    (∫ x, ‖iteratedFDeriv ℝ b f x‖) ≤ volume.real (Metric.closedBall (0:Point) R) * A := by
  let D := Metric.closedBall (0:Point) R
  have hc : IsCompact D := isCompact_closedBall _ _
  have hsub : tsupport f ⊆ D := by
    apply closure_minimal _ hc.isClosed
    intro z hn
    rw [show D = Metric.closedBall (0:Point) R from rfl, mem_closedBall_zero_iff]
    exact le_of_not_gt (fun hh => hn (hz _ hh))
  have hfc : HasCompactSupport f := hc.of_isClosed_subset isClosed_closure hsub
  let G := iteratedFDeriv ℝ b f
  have hi : Integrable G := (hf.1.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
    (hfc.iteratedFDeriv b)
  have hG (x : Point) (hx : x ∉ D) : ‖G x‖ = 0 := by
    apply norm_eq_zero.mpr
    by_contra hn
    exact hx (hsub (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := f) b hn))
  have hA : IntegrableOn (fun _ : Point => A) D := integrableOn_const hc.measure_ne_top
  refine ⟨hi,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG]
  refine (setIntegral_mono_on hi.norm.integrableOn hA hc.measurableSet
    (fun z _ => ha z)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

theorem tiny (hm : Tendsto m atTop atTop) (he : 0 < ε) (R A : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Field}, Rapid f → (∀ x, R < ‖x‖ → f x = 0) →
    (∀ b : ℕ, b ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ b f x‖ ≤ A) → Tiny ε (shrink m L f) := by
  let V := volume.real (Metric.closedBall (0:Point) R)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_gt_atTop (R/ε),
    hm.eventually (eventually_gt_atTop (0:ℝ)), hm.eventually (eventually_ge_atTop (A/ε)),
    hm.eventually (eventually_ge_atTop ((V*A)/ε))] with L hl hr hM hk hv
  have hp := zero_lt_one.trans_le hl
  intro g hg hz ha
  refine ⟨?_,?_,?_⟩
  · intro z hh
    rw [shrink,hz (L • z) (by
      rw [norm_smul,Real.norm_of_nonneg hp.le]
      exact ((div_lt_iff₀ he).mp hr).trans_le (mul_le_mul_of_nonneg_left hh hp.le)),zero_div]
  · intro z
    rw [shrink,abs_div,abs_of_pos hM,div_le_iff₀ hM,mul_comm]
    refine le_trans ?_ ((div_le_iff₀ he).mp hk)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using ha 0 (by decide) (L • z)
  intro b hb
  let G := iteratedFDeriv ℝ b g
  obtain ⟨hi,hb'⟩ := jet_integral hg hz (ha b hb)
  let I := ∫ x, ‖G x‖
  have hI : 0 ≤ I := integral_nonneg (fun _ => norm_nonneg _)
  have hd := fun x => iterated_shrink (m := m) (L := L) hg.1 b x
  constructor
  · refine (((integrable_scale hp G).mpr hi).smul ((m L)⁻¹*L^b)).congr ?_
    exact Eventually.of_forall (fun x => (hd x).symm)
  simp_rw [hd, norm_smul]
  rw [integral_const_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (m L)⁻¹*L^b),
    int_scale hp (fun z => ‖G z‖), smul_eq_mul]
  calc
    _ ≤ (m L)⁻¹ * L^2 * ((L^2)⁻¹ * I) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hb) (by positivity)) (by positivity)
    _ = (m L)⁻¹ * I := by field_simp
    _ ≤ ε := by rw [← div_eq_inv_mul, div_le_iff₀ hM, mul_comm]; exact hb'.trans ((div_le_iff₀ he).mp hv)

end LogEuler.Plane.Zoom
