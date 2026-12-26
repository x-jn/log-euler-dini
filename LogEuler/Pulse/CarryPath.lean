/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Core
import LogEuler.Axis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Tracking a trajectory in the inverse of the central linear flow. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse
namespace Tracking

variable {T B t L R c D : ℝ} {X : ℝ → Point} {u v : ℝ → Point → Point}

theorem action_small (hb : 1 ≤ B) (hT : B*T ≤ 1) (hu : Cap u T B)
    (ht : t ∈ Icc 0 T) : |action u t| ≤ 1 := by
  have h (r : ℝ) (hr : r ∈ uIoc (0:ℝ) t) : ‖rate (u r)‖ ≤ B := by
    rw [uIoc_of_le ht.1] at hr
    have hd := hu r ⟨hr.1.le,hr.2.trans ht.2⟩ 0
    rw [rate,norm_neg]
    exact (norm_fst_le _).trans (by
      simpa [Prod.norm_def] using
        (fderiv ℝ (u r) 0).le_of_opNorm_le hd ((1,0) : Point))
  have ha := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ht.1] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_left ht.2 (by linarith : 0 ≤ B)).trans hT)

theorem action_deriv (h : ContinuousOn (fun s => rate (u s)) (Icc 0 T)) :
    ContinuousOn (action u) (Icc 0 T) ∧
      ∀ s ∈ Ioo 0 T, HasDerivAt (action u) (rate (u s)) s := by
  constructor
  · apply (intervalIntegral.continuousOn_primitive (μ := volume) h.integrableOn_Icc).congr
    exact fun _ ht => intervalIntegral.integral_of_le ht.1
  intro s hs
  unfold action
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1.le]
    exact h.mono (Icc_subset_Icc_right hs.2.le)
  · exact (h.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
  · exact h.continuousAt (Icc_mem_nhds hs.1 hs.2)

theorem stretch_norm {a : ℝ} (ha : |a| ≤ 1) (x : Point) :
    ‖stretch a x‖ ≤ 3 * ‖x‖ := by
  rw [stretch,Prod.norm_mk,norm_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (exp_pos _).le]
  apply max_le
  · exact mul_le_mul ((exp_le_exp.mpr (abs_le.mp ha).2).trans exp_one_lt_three.le)
      (norm_fst_le x) (norm_nonneg _) (by norm_num)
  · exact mul_le_mul ((exp_le_exp.mpr (show -a ≤ 1 by linarith [(abs_le.mp ha).1])).trans
      exp_one_lt_three.le) (norm_snd_le x) (norm_nonneg _) (by norm_num)

theorem unstretch_norm {a : ℝ} (ha : |a| ≤ 1) (x : Point) :
    ‖x‖ ≤ 3 * ‖stretch a x‖ := by
  have h := stretch_norm (show |-a| ≤ 1 by simpa using ha) (stretch a x)
  have he : stretch (-a) (stretch a x) = x := by
    ext <;> simp only [stretch,← mul_assoc,← exp_add,neg_add_cancel,neg_neg,
      add_neg_cancel, Real.exp_zero,one_mul]
  rwa [he] at h

private theorem displacement_one {Y Z : ℝ → ℝ} {E : ℝ}
    (ht : t ∈ Icc 0 T) (hc : ContinuousOn Y (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt Y (Z s) s)
    (hb : ∀ s ∈ Ioo 0 T, ‖Z s‖ ≤ E) : ‖Y t - Y 0‖ ≤ E*t := by
  rcases ht.1.eq_or_lt with h | hp
  · simp [← h]
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope Y Z hp
    (hc.mono (Icc_subset_Icc_right ht.2))
    (fun r hr => hd r ⟨hr.1,hr.2.trans_le ht.2⟩)
  rw [← (eq_div_iff (sub_ne_zero.mpr hp.ne')).mp he,sub_zero,norm_mul,Real.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_right (hb s ⟨hs.1,hs.2.trans_le ht.2⟩) ht.1

private theorem tracked_deriv (hX : Characteristic v T X)
    (ha : ∀ s ∈ Ioo 0 T, HasDerivAt (action u) (rate (u s)) s)
    (s : ℝ) (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun r => stretch (action u r) (L • X r))
      (stretch (action u s) (L • (v s (X s) - driftLin (rate (u s)) (X s)))) s := by
  have hd := (((ha s hs).exp).mul ((hX.first_derivative s hs).const_mul L)).prodMk
      (((ha s hs).neg.exp).mul ((hX.second_derivative s hs).const_mul L))
  convert hd using 1
  · rfl
  ext <;> simp only [stretch,driftLin,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Prod.fst_sub,Prod.snd_sub,Pi.neg_apply] <;> ring

/-- The inverse central stretch cancels the diagonal linear drift exactly. -/
theorem tracked (hb : 1 ≤ B) (hT : B*T ≤ 1) (hu : Cap u T B)
    (hcu : ContinuousOn (fun s => rate (u s)) (Icc 0 T))
    (hX : Characteristic v T X) (hL : 0 < L) (ht : t ∈ Icc 0 T)
    (hv : ∀ s ∈ Icc 0 T, ‖v s (X s) - driftLin (rate (u s)) (X s)‖ ≤ D*c/L) :
    ‖stretch (action u t) (L • X t) - L • X 0‖ ≤ 3*D*c*t := by
  let Y := fun s => stretch (action u s) (L • X s)
  let Z := fun s => stretch (action u s) (L • (v s (X s) - driftLin (rate (u s)) (X s)))
  obtain ⟨ha,hd⟩ := action_deriv hcu
  have hc : ContinuousOn Y (Icc 0 T) := by
    have hxc := hX.1
    unfold Y stretch
    exact (ha.rexp.mul (continuousOn_const.mul hxc.fst)).prodMk
      (ha.neg.rexp.mul (continuousOn_const.mul hxc.snd))
  have hz (s : ℝ) (hs : s ∈ Ioo 0 T) : ‖Z s‖ ≤ 3*D*c := by
    have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    refine (stretch_norm (action_small hb hT hu hs') _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hL.le, mul_assoc (3:ℝ) D]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (hv s hs')
  have hder (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt Y (Z s) s :=
    tracked_deriv hX hd s hs
  have hy : Y 0 = L • X 0 := by ext <;> simp [Y,stretch,action]
  change ‖Y t - L • X 0‖ ≤ _
  rw [← hy,Prod.norm_def]
  exact max_le
    (displacement_one ht hc.fst
      (Z := fun s => (Z s).1)
      (fun s hs => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hder s hs))
      (fun s hs => (norm_fst_le _).trans (hz s hs)))
    (displacement_one ht hc.snd
      (Z := fun s => (Z s).2)
      (fun s hs => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hder s hs))
      (fun s hs => (norm_snd_le _).trans (hz s hs)))

end Tracking
end LogEuler.Plane.Pulse
