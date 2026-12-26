/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.BudgetSeries
public import LogEuler.Rough.BudgetClock
public import LogEuler.Rough.Lip
public import LogEuler.Conservation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform control on smooth double-logarithmic slabs

The pointwise rate is computed from the weighted Dini sum of the transported
field and the conserved mass and amplitude bound. Integrating that rate
controls compression of all labels. The weighted composition estimate then
closes the critical Osgood inequality for the integral itself.
-/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane.Rough

private theorem rate_cost {r A b C : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hs : A ≤ C*b*(1+r)*log (exp 1+r)) :
    max b A ≤ max 1 C * b * (exp 1+r) * log (exp 1+r) := by
  have he : 1 ≤ exp 1 := one_le_exp zero_le_one
  have he' := he.trans (le_add_of_nonneg_right hr)
  have hl := log_weight_ge_one hr
  apply max_le
  · exact ((le_mul_of_one_le_left hb (le_max_left 1 C)).trans
      (le_mul_of_one_le_right (by positivity) he')).trans
        (le_mul_of_one_le_right (by positivity) hl)
  · exact hs.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 1 C) hb)
        (add_le_add_left he r) (by positivity) (by positivity)) (zero_le_one.trans hl))

/-- The bound is chosen before the data, the duration S ≤ T, the solution
and the observation time. At p = 0 this includes the Euler endpoint.
The same exponent B works for the inverse maps of an entire family. -/
theorem double_budget {p a : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1) (b T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : Field} {S : ℝ} {θ : History} {u : ℝ → Point → Point},
      Closed (doublePower p) f S θ u → S ≤ T → ModBound a f b → (∫ x, |f x|) ≤ b →
      ∀ t ∈ Icc 0 S, ModBound a (θ t) B ∧
        (∀ x, ‖u t x‖ ≤ B ∧ ‖fderiv ℝ (u t) x‖ ≤ B) ∧
        (∀ x y, ‖u t x-u t y‖ ≤ B*‖x-y‖) ∧
        (∃ Φ : Point → Point, θ t = f ∘ Φ ∧ ∀ x y, ‖Φ x-Φ y‖ ≤ exp B*‖x-y‖) := by
  obtain ⟨V,hV,hvel⟩ := double_lip hp (hpa.trans ha)
  obtain ⟨C,_,hmod⟩ := mod_flow (hp.trans hpa) ha
  let U := max 1 C * b
  let K := V * U
  let E := exp (exp (K*T))
  let M := U * E * log E
  let B := max E (max M (V*M))
  have hEB : E ≤ B := le_max_left _ _
  have hMB : M ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hVB : V*M ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,(exp_pos _).trans_le hEB,?_⟩
  intro f S θ u h hST hf hl
  have hb := hf.nonneg
  have hU : 0 ≤ U := by unfold U; positivity
  have hK : 0 ≤ K := mul_nonneg hV.le hU
  let A := fun t => max b (∑' j, parts a (θ t) j)
  let D := fun t => V * A t
  obtain ⟨hs,hc⟩ := series_on_slab ha h hf.1
  have hD : ContinuousOn D (Icc 0 S) :=
    continuousOn_const.mul (continuousOn_const.sup hc)
  have hn (t : ℝ) (_ : t ∈ Icc 0 S) : 0 ≤ D t :=
    mul_nonneg hV.le (hb.trans (le_max_left _ _))
  have hA (t : ℝ) (ht : t ∈ Icc 0 S) : ModBound a (θ t) (A t) :=
    ⟨fun x => ((h.bound_iff ht hb).mpr hf.1 x).trans (le_max_left _ _),
      hs t ht,le_max_right _ _⟩
  have hu (t : ℝ) (ht : t ∈ Icc 0 S) (x : Point) :
      ‖u t x‖ ≤ D t ∧ ‖fderiv ℝ (u t) x‖ ≤ D t := by
    apply hvel (h.rapid_at ht) (h.2.2.2.2.2 t ht).2.1 ((hA t ht).of_le_exp hpa) _ x
    rw [h.mass_of_symbol (SymbolBound.doublePower_bound hp) ht]
    exact hl.trans (le_max_left _ _)
  have hu' (t : ℝ) (ht : t ∈ Icc 0 S) (x y : Point) :
      ‖u t x-u t y‖ ≤ D t * ‖x-y‖ := by
    have hv : ContDiff ℝ ∞ (u t) := h.2.2.2.1.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,mem_univ _⟩)
    exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hv.differentiable (by simp) z) (fun z _ => (hu t ht z).2)
      (mem_univ y) (mem_univ x)
  have hcost (t : ℝ) (ht : t ∈ Icc 0 S) :
      A t ≤ U * (exp 1+cumulative D t) * log (exp 1+cumulative D t) := by
    have hi := cumulative_nonneg hn ht
    exact rate_cost hi hb (hmod hf hi (backward_of_majorant h hD hu' ht)).2.2
  have hcrit (t : ℝ) (ht : t ∈ Icc 0 S) :
      D t ≤ K * (exp 1+cumulative D t) * log (exp 1+cumulative D t) := by
    simpa only [K,D,mul_assoc] using mul_le_mul_of_nonneg_left (hcost t ht) hV.le
  intro t ht
  have hclock : exp 1 + cumulative D t ≤ E :=
    (cumulative_bound hD hn hcrit ht).trans
      (exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hST) hK)))
  have hi := cumulative_nonneg hn ht
  have ham : A t ≤ M := (hcost t ht).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hclock hU) (log_le_log (by positivity) hclock)
      (zero_le_one.trans (log_weight_ge_one hi)) (mul_nonneg hU (exp_pos _).le))
  have hdb : D t ≤ B := (mul_le_mul_of_nonneg_left ham hV.le).trans hVB
  refine ⟨(hA t ht).mono (ham.trans hMB),fun x =>
      ⟨(hu t ht x).1.trans hdb,(hu t ht x).2.trans hdb⟩,
    fun x y => (hu' t ht x y).trans (mul_le_mul_of_nonneg_right hdb (norm_nonneg _)),?_⟩
  obtain ⟨Φ,hΦ,hrev⟩ := backward_of_majorant h hD hu' ht
  have hib : cumulative D t ≤ B :=
    (le_add_of_nonneg_left (exp_pos 1).le).trans (hclock.trans hEB)
  exact ⟨Φ,hΦ,fun x y => (hrev x y).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hib) (norm_nonneg _))⟩

end LogEuler.Plane.Rough
