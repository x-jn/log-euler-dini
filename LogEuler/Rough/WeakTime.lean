/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Relative energy from frequency-wise absolutely continuous primitives. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

/-- A pointwise chain rule in integral form. The primitive identity holds
simultaneously at both endpoints and at every intermediate time. -/
private theorem time_primitive {b : ℝ} {r d : ℝ → ℂ} (hb : 0 ≤ b)
    (hr : IntegrableOn r (Icc 0 b))
    (hd : ∀ t ∈ Icc 0 b, d t = ∫ s in (0:ℝ)..t, r s) :
    ‖d b‖ ^ 2 = ∫ s in Icc 0 b, 2 * (r s * conj (d s)).re := by
  let F (x : ℝ) := ∫ s in (0:ℝ)..x, (r s).re
  let G (x : ℝ) := ∫ s in (0:ℝ)..x, (r s).im
  have hFG (x : ℝ) (hx : x ∈ Icc 0 b) : F x = (d x).re ∧ G x = (d x).im := by
    have hu : Integrable r (volume.restrict (Icc 0 x)) :=
      hr.mono_set (Icc_subset_Icc_right hx.2)
    simp only [F, G, hd x hx, intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]
    exact ⟨integral_re hu, integral_im hu⟩
  have hR : IntervalIntegrable (fun s => (r s).re) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (Integrable.re hr)
  have hI : IntervalIntegrable (fun s => (r s).im) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (Integrable.im hr)
  have hF : AbsolutelyContinuousOnInterval F 0 b :=
    hR.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hG : AbsolutelyContinuousOnInterval G 0 b :=
    hI.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  let Y (x : ℝ) := F x * F x + G x * G x
  have hY : AbsolutelyContinuousOnInterval Y 0 b := (hF.fun_mul hF).add (hG.fun_mul hG)
  calc
    _ = Y b - Y 0 := by
      obtain ⟨h₁, h₂⟩ := hFG b (right_mem_Icc.mpr hb)
      have h₃ : F 0 = 0 := by simp [F]
      have h₄ : G 0 = 0 := by simp [G]
      simp only [Y, h₁, h₂, h₃, h₄, mul_zero, add_zero, sub_zero,
        Complex.sq_norm, Complex.normSq_apply]
    _ = ∫ s in (0:ℝ)..b, deriv Y s := hY.integral_deriv_eq_sub.symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hR.ae_hasDerivAt_integral,
        ae_restrict_of_ae hI.ae_hasDerivAt_integral] with s hs h₁ h₂
      have hu : s ∈ uIcc 0 b := by rwa [uIcc_of_le hb]
      have h₃ : HasDerivAt F (r s).re s := h₁ hu 0 (by simp)
      have h₄ : HasDerivAt G (r s).im s := h₂ hu 0 (by simp)
      have hdY : HasDerivAt Y ((r s).re * F s + F s * (r s).re +
          ((r s).im * G s + G s * (r s).im)) s := (h₃.mul h₃).add (h₄.mul h₄)
      rw [hdY.deriv, (hFG s hs).1, (hFG s hs).2]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring

/-- An integrating factor for an absolutely continuous primitive needs
only an integrable coefficient, with the comparison imposed almost everywhere. -/
private theorem time_gronwall {t : ℝ} {f L : ℝ → ℝ} (ht : 0 ≤ t)
    (hf : IntegrableOn f (Icc 0 t)) (hL : IntegrableOn L (Icc 0 t))
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 t), f s ≤ L s * (∫ x in (0:ℝ)..s, f x)) :
    (∫ x in (0:ℝ)..t, f x) ≤ 0 := by
  let A (s : ℝ) := ∫ x in (0:ℝ)..s, L x
  let Y (s : ℝ) := ∫ x in (0:ℝ)..s, f x
  have hA' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hL
  have hY' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hf
  have hA : AbsolutelyContinuousOnInterval A 0 t :=
    hA'.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hY : AbsolutelyContinuousOnInterval Y 0 t :=
    hY'.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  obtain ⟨C, hC⟩ := hA.neg.exists_bound
  have hmap : MapsTo (-A) (uIcc 0 t) (Icc (-C) C) := by
    intro s hs
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hC s hs)
  have hexp : ContDiffOn ℝ 1 Real.exp (Icc (-C) C) := Real.contDiff_exp.contDiffOn
  obtain ⟨_, hK⟩ := hexp.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  let Z (s : ℝ) := Real.exp (-A s) * Y s
  have hZ : AbsolutelyContinuousOnInterval Z 0 t :=
    (hK.comp_absolutelyContinuousOnInterval hmap hA.neg).fun_mul hY
  have hz : Z t - Z 0 ≤ 0 := by
    rw [← hZ.integral_deriv_eq_sub, intervalIntegral.integral_of_le ht,
      ← integral_Icc_eq_integral_Ioc]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, hb,
      ae_restrict_of_ae hA'.ae_hasDerivAt_integral,
      ae_restrict_of_ae hY'.ae_hasDerivAt_integral] with s hs h₀ h₁ h₂
    have hu : s ∈ uIcc 0 t := by rwa [uIcc_of_le ht]
    have dA : HasDerivAt A (L s) s := h₁ hu 0 (by simp)
    have dY : HasDerivAt Y (f s) s := h₂ hu 0 (by simp)
    have dZ : HasDerivAt Z (Real.exp (-A s) * (-L s) * Y s + Real.exp (-A s) * f s) s :=
      dA.neg.exp.mul dY
    change deriv Z s ≤ 0
    rw [dZ.deriv]
    change f s ≤ L s * Y s at h₀
    nlinarith only [mul_le_mul_of_nonneg_left h₀ (Real.exp_pos (-A s)).le]
  have hz₀ : Z 0 = 0 := by simp [Z, Y]
  rw [hz₀, sub_zero] at hz
  exact nonpos_of_mul_nonpos_right hz (Real.exp_pos (-A t))

/-- The signed relative-energy production rate. -/
def timeRate (W : Field) (r d : Path) (s : ℝ) : ℝ :=
  2 * (∫ k, (W k : ℂ) * r s k * conj (d s k)).re

/-- A single null set of frequencies suffices for all times. Fubini uses
space-time integrability of the weighted mixed product. -/
theorem energy_time
    {S : ℝ} {W : Field} {d r : Path} (hS : 0 < S) (hW : Measurable W) (hw : ∀ k, 0 ≤ W k)
    (hd : ∀ᵐ k ∂volume, IntegrableOn (fun t => r t k) (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, d t k = ∫ s in (0:ℝ)..t, r s k)
    (hr : Measurable (Function.uncurry ((Icc 0 S).indicator r)))
    (hg : Measurable (Function.uncurry ((Icc 0 S).indicator d)))
    (hi : Integrable (Function.uncurry fun t k => W k * ‖r t k‖ * ‖d t k‖)
      ((volume.restrict (Icc 0 S)).prod volume))
    : (∀ t ∈ Icc 0 S, finite W (d t)) ∧
      ContinuousOn (fun t => energy W (d t)) (Icc 0 S) ∧
      IntegrableOn (timeRate W r d) (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, energy W (d t) = ∫ s in (0:ℝ)..t, timeRate W r d s := by
  let G (s : ℝ) (k : Point) := (W k : ℂ) * r s k * conj (d s k)
  have hG : Integrable (Function.uncurry G) ((volume.restrict (Icc 0 S)).prod volume) := by
    refine hi.mono' ?_ ?_
    · have hμ : (volume.restrict (Icc 0 S)).prod (volume : Measure Point) =
          ((volume : Measure ℝ).prod volume).restrict (Icc 0 S ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hμ]
      have hm := ((Complex.continuous_ofReal.measurable.comp (hW.comp measurable_snd)).mul hr).mul
        (Complex.continuous_conj.measurable.comp hg)
      apply hm.aestronglyMeasurable.congr
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
      simp only [Pi.mul_apply, Function.comp_apply, Function.uncurry, indicator_of_mem hz.1, G]
    · filter_upwards with z
      simp only [Function.uncurry, G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw _), Complex.norm_conj, le_refl]
  have hR : IntegrableOn (timeRate W r d) (Icc 0 S) := hG.integral_prod_left.re.const_mul 2
  let H (s : ℝ) (k : Point) := 2 * (G s k).re
  have hH : Integrable (Function.uncurry H) ((volume.restrict (Icc 0 S)).prod volume) :=
    hG.re.const_mul 2
  have hboth (t : ℝ) (ht : t ∈ Icc 0 S) :
      finite W (d t) ∧ energy W (d t) = ∫ s in (0:ℝ)..t, timeRate W r d s := by
    have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
    have htH : Integrable (Function.uncurry H) ((volume.restrict (Icc 0 t)).prod volume) :=
      hH.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
    have he : (fun k => W k * ‖d t k‖ ^ 2) =ᵐ[volume] fun k => ∫ s in Icc 0 t, H s k := by
      filter_upwards [hd] with k hk
      have hsq := time_primitive (r := fun s => r s k) (d := fun s => d s k) ht.1
        (hk.1.mono_set hsub) (fun s hs => hk.2 s (hsub hs))
      rw [hsq, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with s
      simp only [H, G, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    refine ⟨htH.integral_prod_right.congr he.symm, ?_⟩
    unfold energy
    rw [integral_congr_ae he, ← integral_integral_swap htH,
      intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hG.prod_right_ae] with s hs
    change (∫ k, 2 * (G s k).re) = 2 * (∫ k, G s k).re
    rw [integral_const_mul]
    exact congrArg (fun x : ℝ => 2 * x) (integral_re hs)
  refine ⟨fun t ht => (hboth t ht).1, ?_, hR, fun t ht => (hboth t ht).2⟩
  have hA := ((intervalIntegrable_iff_integrableOn_Icc_of_le hS.le).mpr hR)
    |>.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hcont := hA.continuousOn
  rw [uIcc_of_le hS.le] at hcont
  exact hcont.congr fun t ht => (hboth t ht).2

/-- The a.e. relative-energy comparison forces every time slice to vanish. -/
theorem energy_time_zero
    {S : ℝ} {W : Field} {d r : Path} (hS : 0 < S) (hW : Measurable W) (hw : ∀ k, 0 ≤ W k)
    (hd : ∀ᵐ k ∂volume, IntegrableOn (fun t => r t k) (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, d t k = ∫ s in (0:ℝ)..t, r s k)
    (hr : Measurable (Function.uncurry ((Icc 0 S).indicator r)))
    (hg : Measurable (Function.uncurry ((Icc 0 S).indicator d)))
    (hi : Integrable (Function.uncurry fun t k => W k * ‖r t k‖ * ‖d t k‖)
      ((volume.restrict (Icc 0 S)).prod volume))
    {L : ℝ → ℝ} (hL : IntegrableOn L (Icc 0 S))
    (hn : ∀ᵐ t ∂volume.restrict (Icc 0 S), 0 ≤ L t)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 S), |timeRate W r d t| ≤ L t * energy W (d t)) :
    ∀ t ∈ Icc 0 S, energy W (d t) = 0 := by
  obtain ⟨_, _, hR, he⟩ := energy_time hS hW hw hd hr hg hi
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  refine le_antisymm ?_ (integral_nonneg fun k => mul_nonneg (hw k) (sq_nonneg _))
  rw [he t ht]
  apply time_gronwall (L := fun x => ‖L x‖) ht.1 (hR.mono_set hsub)
    (Integrable.norm (hL.mono_set hsub))
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hsub hn,
    ae_restrict_of_ae_restrict_of_subset hsub hb] with s hs hs₁ hs₂
  rw [Real.norm_eq_abs, abs_of_nonneg hs₁, ← he s (hsub hs)]
  exact (le_abs_self _).trans hs₂

end LogEuler.Plane.Rough.Weak
