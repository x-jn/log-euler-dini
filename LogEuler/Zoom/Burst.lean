/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Dilation
import Mathlib.Tactic.IntervalCases

/-! Transfer of smooth velocity-gradient growth from the Euler limit. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {f : Field} {ε L : ℝ}

/-- The critical L¹ scaling of the second spatial differential leaves only
the vanishing scalar amplitude. -/
theorem small_jet (hf : Rapid f) (hc : HasCompactSupport f)
    (hm : Tendsto m atTop atTop) (he : 0 < ε) {b : ℕ} (hb : b ≤ 2) :
    ∀ᶠ L : ℝ in atTop,
      Integrable (iteratedFDeriv ℝ b (shrink m L f)) ∧
      (∫ x, ‖iteratedFDeriv ℝ b (shrink m L f) x‖) ≤ ε := by
  let G := iteratedFDeriv ℝ b f
  have hi : Integrable G :=
    (hf.1.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
      (hc.iteratedFDeriv b)
  let I := ∫ x, ‖G x‖
  have hI : 0 ≤ I := integral_nonneg (fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop (1:ℝ), hm.eventually (eventually_gt_atTop (0:ℝ)),
    hm.eventually (eventually_ge_atTop (I/ε))] with L hl hM hk
  have hp := zero_lt_one.trans_le hl
  have hd := fun x => iterated_shrink (m := m) (L := L) hf.1 b x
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
    _ ≤ ε := by rw [← div_eq_inv_mul, div_le_iff₀ hM, mul_comm]; exact (div_le_iff₀ he).mp hk

/-- An arbitrary smooth Euler pulse transfers to every growing symbol
with the scaling-limit property. The time is unchanged. -/
theorem Shadows.burst (hs : Shadows m) (hm : Tendsto m atTop atTop)
    (hb : ∀ L : ℝ, 0 < L → SymbolBound (normalized m L)) (hE : EulerPulse) : Burst m := by
  intro ε B he hB
  have h2 := half_pos he
  obtain ⟨f,T,θ,u,hf,ho,hc,⟨r,hr,hgap⟩,h,hT,hi,x,hx⟩ :=
    hE (ε/2) (B+ε) h2 (by positivity)
  obtain ⟨R,hR⟩ := hc.isCompact.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨A,hA⟩ := hf.2 0 0
  have h00 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.1.le⟩
  have ht : T ∈ Icc 0 T := ⟨h.1.le,le_rfl⟩
  obtain ⟨D,hD⟩ := (h.2.2.2.2.2 0 h00).2.1.bounded_derivatives
    (SymbolBound.doublePower_bound le_rfl) (h.rapid_at h00).moments 0
  have close := hs h hc (ε/2) h2
  have scales := (eventually_gt_atTop (0:ℝ)).and
    ((hm.eventually (eventually_gt_atTop (0:ℝ))).and
    ((eventually_gt_atTop (R/ε)).and ((hm.eventually (eventually_ge_atTop (A/ε))).and
      (eventually_ge_atTop ((D+ε)/ε)))))
  obtain ⟨L, ⟨hL,hM,hR',hA',hD'⟩, hclose, h0k, h1k, h2k⟩ :=
    (scales.and (close.and ((small_jet hf hc hm he (show 0 ≤ 2 by decide)).and
      ((small_jet hf hc hm he (show 1 ≤ 2 by decide)).and (small_jet hf hc hm he le_rfl))))).exists
  obtain ⟨η,v,hsol,hc'⟩ := hclose
  have hn := (dilation hL hM).mp hsol
  have dv (s : ℝ) (ht' : s ∈ Icc 0 T) : Differentiable ℝ (v s) :=
    ((hn.2.2.2.2.2 s ht').2.1.smooth_of_bound (hb L hL)
      (hn.rapid_at ht').moments).differentiable (by simp)
  refine ⟨shrink m L f,T,_,_,rapid_shrink hL hf,?_,?_,⟨r/L, by positivity, ?_⟩,?_,?_,
    hsol,hT.trans (half_lt_self he),?_,L⁻¹ • x,?_⟩
  · intro a b
    simp only [shrink, Prod.smul_mk, smul_eq_mul, mul_neg]
    simp only [(ho (L*a) (L*b)).1,(ho (L*a) (L*b)).2,neg_div, and_self]
  · intro z hz
    suffices f (L • z) = 0 by rw [shrink,this,zero_div]
    by_contra hne
    have hb' : ‖L • z‖ ≤ R := hR _ (subset_tsupport f hne)
    rw [norm_smul,Real.norm_of_nonneg hL.le] at hb'
    exact ((div_lt_iff₀ he).mp hR').not_ge ((mul_le_mul_of_nonneg_left hz hL.le).trans hb')
  · intro z hz
    rw [shrink, hgap (L • z) (by
      rw [norm_smul,Real.norm_of_nonneg hL.le,mul_comm]
      exact (le_div_iff₀ hL).mp hz), zero_div]
  · intro z
    rw [shrink, abs_div, abs_of_pos hM, div_le_iff₀ hM, mul_comm]
    refine le_trans ?_ ((div_le_iff₀ he).mp hA')
    simpa only [pow_zero, one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hA (L • z)
  · intro b hb'
    interval_cases b
    · exact h0k
    · exact h1k
    · exact h2k
  · intro z
    have h0v := hc' 0 h00 (L • z)
    change ‖reduceV L (v 0) z‖ ≤ ε ∧ ‖fderiv ℝ (reduceV L (v 0)) z‖ ≤ ε
    rw [deriv_reduceV hL (dv 0 h00),reduceV,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ L⁻¹)]
    constructor
    · rw [← div_eq_inv_mul, div_le_iff₀ hL, mul_comm]
      have heD : ‖u 0 (L • z)‖ ≤ D := by
        simpa only [norm_iteratedFDeriv_zero] using hD (L • z)
      linarith [norm_sub_norm_le (v 0 (L • z)) (u 0 (L • z)), h0v.2.1,
        (div_le_iff₀ he).mp hD']
    · linarith [norm_sub_norm_le (fderiv ℝ (v 0) (L • z)) (fderiv ℝ (u 0) (L • z)),
        h0v.2.2.2,hi (L • z)]
  · rw [deriv_reduceV hL (dv T ht),smul_inv_smul₀ hL.ne']
    have hw := (hc' T ht x).2.2.2
    rw [norm_sub_rev] at hw
    linarith [norm_sub_norm_le (fderiv ℝ (u T) x) (fderiv ℝ (v T) x)]

end LogEuler.Plane.Zoom
