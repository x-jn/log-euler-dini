/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm
import LogEuler.Rough.WeakWeightBasic
import LogEuler.Rough.WeakLowIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Joint measurability, time integrability and common-trace differences. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

variable {m : ℝ → ℝ} {p S : ℝ} {g h : Path} {f : Field}

abbrev deltaRhs (m : ℝ → ℝ) (g h : Path) : Path :=
  fun t => rhs m (g t) - rhs m (h t)

/-- A jointly measurable path has a jointly measurable Fourier right hand side. -/
theorem joint_rhs (hm : good m p) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : ℝ × Point => rhs m (g z.1) z.2) := by
  have h₁ : Measurable (fun z : (ℝ × Point) × Point => g z.1.1 z.2) :=
    hg.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun z : (ℝ × Point) × Point => g z.1.1 (z.1.2 - z.2)) :=
    hg.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))
  have hc : Measurable (fun z : (ℝ × Point) × Point => cross z.2 z.1.2) := by
    unfold cross
    fun_prop
  have H : Measurable (fun z : (ℝ × Point) × Point =>
      advect m (g z.1.1) (g z.1.1) z.1.2 z.2) :=
    ((Complex.measurable_ofReal.comp (hc.mul ((P_measurable hm).comp measurable_snd))).mul h₁).mul h₂
  have hfac : Measurable (fun _ : ℝ × Point => (fac:ℂ)) := measurable_const
  exact hfac.mul (H.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Only the restriction to the comparison interval enters the flux. -/
theorem delta_rhs_measurable (hm : good m p) (hg : Solution m p S f g)
    (hh : Solution m p S f h) :
    Measurable (Function.uncurry ((Icc 0 S).indicator (deltaRhs m g h))) := by
  have H := (joint_rhs hm hg.2.1.1).sub (joint_rhs hm hh.2.1.1)
  convert H using 1
  funext ⟨t, k⟩
  by_cases ht : t ∈ Icc 0 S
  · simp only [Function.uncurry_apply_pair, indicator_of_mem ht, deltaRhs, Pi.sub_apply]
  · simp [Function.uncurry_apply_pair, ht, rhs, advect]

/-- The exceptional frequency set is independent of the endpoint. -/
theorem delta_dynamics (hg : Solution m p S f g) (hh : Solution m p S f h) :
    ∀ᵐ k ∂volume, IntegrableOn (fun t => deltaRhs m g h t k) (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, (g-h) t k = ∫ s in (0:ℝ)..t, deltaRhs m g h s k := by
  filter_upwards [hg.2.2.2, hh.2.2.2] with k hk hk'
  refine ⟨hk.1.sub hk'.1, fun t ht => ?_⟩
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hk.1.mono_set (Icc_subset_Icc_right ht.2))
  have hj := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hk'.1.mono_set (Icc_subset_Icc_right ht.2))
  simp only [Pi.sub_apply, deltaRhs, hk.2 t ht, hk'.2 t ht, add_sub_add_left_eq_sub,
    intervalIntegral.integral_sub hi hj]

private theorem joint_size (hg : Measurable (Function.uncurry ((Icc 0 S).indicator g))) :
    Measurable ((Icc 0 S).indicator (fun t => size (g t))) := by
  have H := ((hg.norm.pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable.sqrt
  convert H using 1
  funext t
  by_cases ht : t ∈ Icc 0 S
  · simp only [Function.uncurry_apply_pair, indicator_of_mem ht, size, squareNorm]
  · simp [Function.uncurry_apply_pair, ht]

private theorem restrict_size (hg : Measurable (Function.uncurry ((Icc 0 S).indicator g))) :
    AEStronglyMeasurable (fun t => size (g t)) (volume.restrict (Icc 0 S)) := by
  refine (joint_size hg).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact indicator_of_mem ht _

theorem Class.size_measurable (hg : Class p S g) :
    Measurable ((Icc 0 S).indicator (fun t => size (g t))) := joint_size hg.1

theorem Class.size_restrict (hg : Class p S g) :
    AEStronglyMeasurable (fun t => size (g t)) (volume.restrict (Icc 0 S)) :=
  restrict_size hg.1

private theorem delta_l2 {a b : Spec} (ha : L2 a) (hb : L2 b) :
    L2 (a-b) ∧ size (a-b) ≤ 2 * (size a + size b) := by
  have hm : Measurable (a-b) := ha.1.sub hb.1
  have hi : Integrable (fun k => 2 * (‖a k‖^2 + ‖b k‖^2)) := (ha.2.add hb.2).const_mul 2
  have hdom (k : Point) : ‖(a-b) k‖^2 ≤ 2 * (‖a k‖^2 + ‖b k‖^2) :=
    Low.norm_sub_sq _ _
  have hL : Integrable (fun k => ‖(a-b) k‖^2) := by
    refine hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun k => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hdom k
  refine ⟨⟨hm,hL⟩, ?_⟩
  have hbound : squareNorm (a-b) ≤ 2 * (squareNorm a + squareNorm b) := by
    simpa only [squareNorm, integral_const_mul, integral_add ha.2 hb.2] using
      integral_mono hL hi hdom
  rw [← Low.size_sq, ← Low.size_sq, ← Low.size_sq] at hbound
  have h₀ := Low.size_nn a
  have h₁ := Low.size_nn b
  apply (sq_le_sq₀ (Low.size_nn _) (by positivity)).mp
  nlinarith only [hbound, mul_nonneg h₀ h₁, sq_nonneg (size a), sq_nonneg (size b)]

private theorem Class.sizeLp (hg : Class p S g) :
    MemLp (fun t => size (g t)) 3 (volume.restrict (Icc 0 S)) := by
  apply (integrable_norm_rpow_iff (p := 3) hg.size_restrict (by norm_num) (by simp)).mp
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Low.size_nn _), ENNReal.toReal_ofNat,
    Real.rpow_ofNat] using hg.2.2.1.integrable

private theorem cube_integrable {F : ℝ → ℝ}
    (hF : MemLp F 3 (volume.restrict (Icc 0 S))) :
    IntegrableOn (fun t => F t ^ 3) (Icc 0 S) := by
  apply (integrable_norm_iff (hF.aestronglyMeasurable.aemeasurable.pow_const (3:ℕ)).aestronglyMeasurable).mp
  simpa only [norm_pow] using hF.integrable_norm_pow (p := 3) (by decide)

/-- The endpoint Fourier bound for a difference is the sum of the two bounds. -/
theorem Class.delta (hg : Class p S g) (hh : Class p S h) : Class p S (g-h) := by
  have hmeas : Measurable (Function.uncurry ((Icc 0 S).indicator (g-h))) := by
    rw [indicator_sub']
    exact hg.1.sub hh.1
  refine ⟨hmeas, ?_, ?_, ?_⟩
  · filter_upwards [hg.2.1, hh.2.1] with t ht ht'
    refine ⟨(delta_l2 ht.1 ht'.1).1, fun k => ?_⟩
    simp only [Pi.sub_apply, ht.2 k, ht'.2 k, map_sub]
  · apply cube_integrable
    refine ((hg.sizeLp.add hh.sizeLp).const_mul 2).mono' (restrict_size hmeas) ?_
    filter_upwards [hg.2.1, hh.2.1] with t ht ht'
    rw [Real.norm_eq_abs, abs_of_nonneg (Low.size_nn _)]
    exact (delta_l2 ht.1 ht'.1).2
  · intro hp
    obtain ⟨B, hB⟩ := hg.2.2.2 hp
    obtain ⟨D, hD⟩ := hh.2.2.2 hp
    refine ⟨B + D, ?_⟩
    filter_upwards [hB, hD] with t ht ht'
    exact fun k => (norm_sub_le _ _).trans (add_le_add (ht k) (ht' k))

theorem Class.delta_cubic (hg : Class p S g) (hh : Class p S h) (C : ℝ) :
    IntegrableOn (fun t => (C + size (g t) + size (h t) + size ((g-h) t))^3)
      (Icc 0 S) :=
  cube_integrable ((((memLp_const C).add hg.sizeLp).add hh.sizeLp).add (hg.delta hh).sizeLp)

end LogEuler.Plane.Rough.Weak
