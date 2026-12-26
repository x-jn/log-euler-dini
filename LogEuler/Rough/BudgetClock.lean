/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Gradient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! An integrated Lipschitz estimate for the inverse map and the critical
Osgood comparison for the same time-dependent majorant. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Rough

variable {S t K : ℝ} {m D : ℝ → ℝ} {f : Field} {θ : History} {u : ℝ → Point → Point}

def cumulative (D : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, D s

@[simp] theorem cumulative_zero (D : ℝ → ℝ) : cumulative D 0 = 0 := by
  simp [cumulative]

theorem cumulative_nonneg (hn : ∀ s ∈ Icc 0 S, 0 ≤ D s) (ht : t ∈ Icc 0 S) :
    0 ≤ cumulative D t :=
  intervalIntegral.integral_nonneg ht.1 (fun s hs => hn s (Icc_subset_Icc_right ht.2 hs))

private theorem cum_cont (hc : ContinuousOn D (Icc 0 S)) :
    ContinuousOn (cumulative D) (Icc 0 S) := by
  apply (intervalIntegral.continuousOn_primitive (μ := volume) hc.integrableOn_Icc).congr
  exact fun _ hs => intervalIntegral.integral_of_le hs.1

private theorem cum_deriv (hc : ContinuousOn D (Icc 0 S)) (s : ℝ) (hs : s ∈ Ioo 0 S) :
    HasDerivAt (cumulative D) (D s) s := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1.le]
    exact hc.mono (Icc_subset_Icc_right hs.2.le)
  · exact (hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
  · exact hc.continuousAt (Icc_mem_nhds hs.1 hs.2)

/-- The exponent uses the integral of D itself. The auxiliary compactness
bound serves only to obtain a path through each point. -/
theorem backward_of_majorant (h : Closed m f S θ u) (hc : ContinuousOn D (Icc 0 S))
    (hu : ∀ s ∈ Icc 0 S, ∀ x y, ‖u s x-u s y‖ ≤ D s * ‖x-y‖) (ht : t ∈ Icc 0 S) :
    ∃ Φ : Point → Point, θ t = f ∘ Φ ∧ ∀ x y, ‖Φ x-Φ y‖ ≤ exp (cumulative D t)*‖x-y‖ := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hL' := (norm_nonneg _).trans (hL _ ht)
  have hvel (s : ℝ) (hs : s ∈ Icc 0 S) (x y : Point) :
      ‖u s x-u s y‖ ≤ L*‖x-y‖ :=
    (hu s hs x y).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hL s hs)) (norm_nonneg _))
  choose X hX hx using (fun x => h.path hL' hvel ht x)
  refine ⟨fun x => X x 0,?_,fun x y => ?_⟩
  · funext x
    simpa only [Function.comp_apply,hx] using h.conserved (hX x) ht
  have hp (s : ℝ) (hs : s ∈ Ioo 0 S) :
      ∃ l : Point →L[ℝ] ℝ, ‖l‖ ≤ 1 ∧ l (X x s - X y s) = ‖X x s - X y s‖ ∧
        -(D s * ‖X x s-X y s‖) ≤ l (u s (X x s)-u s (X y s)) := by
    obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (X x s - X y s)
    refine ⟨l,hl,by simpa using he,?_⟩
    let v := u s (X x s)-u s (X y s)
    have hv : |l v| ≤ ‖v‖ := by simpa using l.le_of_opNorm_le hl v
    exact (neg_le_neg (hv.trans (hu s (Ioo_subset_Icc_self hs) _ _))).trans (neg_abs_le _)
  simpa only [hx] using (hX y).separation_of_projected_bound (hX x) (cum_cont hc)
    (cumulative_zero D) (cum_deriv hc) hp t ht

/-- A critical double-logarithmic comparison in terms of the integral
of a continuous nonnegative rate. -/
theorem cumulative_bound (hc : ContinuousOn D (Icc 0 S)) (hn : ∀ s ∈ Icc 0 S, 0 ≤ D s)
    (hb : ∀ s ∈ Icc 0 S, D s ≤ K * (exp 1 + cumulative D s) * log (exp 1 + cumulative D s))
    (ht : t ∈ Icc 0 S) :
    exp 1 + cumulative D t ≤ exp (exp (K*t)) := by
  let H := fun s => exp 1 + cumulative D s
  have hH : ContinuousOn H (Icc 0 S) := continuousOn_const.add (cum_cont hc)
  have hp (s : ℝ) (hs : s ∈ Icc 0 S) : 0 < H s :=
    add_pos_of_pos_of_nonneg (exp_pos _) (cumulative_nonneg hn hs)
  have hl (s : ℝ) (hs : s ∈ Icc 0 S) : 0 < log (H s) :=
    log_pos ((one_lt_exp_iff.mpr zero_lt_one).trans_le
      (le_add_of_nonneg_right (cumulative_nonneg hn hs)))
  let W := fun s => log (log (H s))
  let w := fun s => (D s / H s) / log (H s)
  have hw : ContinuousOn W (Icc 0 S) :=
    (hH.log (fun s hs => (hp s hs).ne')).log (fun s hs => (hl s hs).ne')
  have h0 : W 0 = 0 := by simp [W,H]
  rw [← log_le_iff_le_exp (hp t ht),← log_le_iff_le_exp (hl t ht)]
  change W t ≤ K*t
  rcases ht.1.eq_or_lt with he | he
  · simp only [← he,h0,mul_zero,le_refl]
  have hi (s : ℝ) (hs : s ∈ Ioo 0 t) : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans_le ht.2⟩
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt W (w s) s := by
    have hs' := hi s hs
    have hs'' := Ioo_subset_Icc_self hs'
    have h' : HasDerivAt H (D s) s := (cum_deriv hc s hs').const_add (exp 1)
    exact (h'.log (hp s hs'').ne').log (hl s hs'').ne'
  obtain ⟨s,hs,heq⟩ := exists_hasDerivAt_eq_slope W w he
    (hw.mono (Icc_subset_Icc_right ht.2)) hd
  have hs' := Ioo_subset_Icc_self (hi s hs)
  have hle : w s ≤ K := by
    unfold w
    rw [div_le_iff₀ (hl s hs'),div_le_iff₀ (hp s hs'),mul_right_comm]
    exact hb s hs'
  rw [h0,sub_zero,sub_zero] at heq
  exact (div_le_iff₀ he).mp (heq.ge.trans hle)

end LogEuler.Plane.Rough
