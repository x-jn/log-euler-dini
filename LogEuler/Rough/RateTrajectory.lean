/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
public import LogEuler.Gradient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A uniform spatial modulus for the flow leaving a singular time.
First use the bounded speed, then integrate the strain bound from a strictly
positive time. The non-integrable bound at time zero is never integrated there. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {B C T t r : ℝ} {u : Wind} {X : ℝ → Point}

namespace Trajectory

theorem bounded_speed (hx : Characteristic u T X)
    (hv : ∀ s ∈ Ioo 0 T, ∀ x, ‖u s x‖ ≤ B) (ht : t ∈ Icc 0 T) :
    ‖X t - X 0‖ ≤ B * t := by
  rcases ht.1.eq_or_lt with ht0|ht0
  · simp [← ht0]
  obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (X t-X 0)
  have he' : l (X t-X 0) = ‖X t-X 0‖ := by simpa using he
  have hc : ContinuousOn (fun s => l (X s)) (Icc 0 t) :=
    l.continuous.comp_continuousOn (hx.1.mono (Icc_subset_Icc_right ht.2))
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun z => l (X z)) (l (u s (X s))) s :=
    l.hasFDerivAt.comp_hasDerivAt (l := l) (l' := l) s (hx.2 s ⟨hs.1,hs.2.trans_le ht.2⟩)
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope (fun z => l (X z))
    (fun z => l (u z (X z))) ht0 hc hd
  have hl' : |l (u s (X s))| ≤ ‖u s (X s)‖ := by
    simpa using l.le_of_opNorm_le hl (u s (X s))
  have hu : l (u s (X s)) ≤ B :=
    (le_abs_self _).trans (hl'.trans (hv s ⟨hs.1,hs.2.trans_le ht.2⟩ (X s)))
  rw [hs', ← map_sub, he', sub_zero] at hu
  exact (div_le_iff₀ ht0).mp hu

private theorem diff_sub (t z : ℝ) : HasDerivAt (fun s => t-s) (-1) z := by
  have h := (hasDerivAt_const z t).sub (hasDerivAt_id z)
  rw [zero_sub] at h
  exact h

/-- Positive start times only. The reversed comparison uses an ordinary
continuous primitive on the full comparison interval. -/
theorem later (hx : Characteristic u T X)
    (hz : ∀ s ∈ Ioo 0 T, u s 0 = 0)
    (hu : ∀ s ∈ Ioo 0 T, ∀ x, ‖u s x‖ ≤ (C+(3/4)/s) * ‖x‖)
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ T) :
    ‖X t‖ ≤ exp (C*(t-r)+(3/4)*(log t-log r)) * ‖X r‖ := by
  let R := t-r
  let Y := fun z => X (t-z)
  let W : Wind := fun z x => -u (t-z) x
  let A := fun z => C*z+(3/4)*(log t-log (t-z))
  let D := fun z => C+(3/4)/(t-z)
  have hR : 0 ≤ R := sub_nonneg.mpr hrt
  have hpos (z : ℝ) (h : z ∈ Icc 0 R) : 0 < t-z := by
    have hz' : z ≤ t-r := h.2
    linarith
  have hrev (z : ℝ) (h : z ∈ Ioo 0 R) : t-z ∈ Ioo 0 T :=
    ⟨hpos z (Ioo_subset_Icc_self h),(sub_lt_self t h.1).trans_le ht⟩
  have hy : Characteristic W R Y := by
    refine ⟨hx.1.comp (continuousOn_const.sub continuousOn_id) (fun z h =>
      ⟨(hpos z h).le,(sub_le_self t h.1).trans ht⟩), ?_⟩
    intro z h
    have hd := (hx.2 _ (hrev z h)).scomp z (diff_sub t z)
    simpa only [neg_smul,one_smul,Function.comp_def,W,Y] using hd
  have hw (z : ℝ) (h : z ∈ Ioo 0 R) : W z 0 = 0 := by
    rw [show W z 0 = -u (t-z) 0 by rfl,hz _ (hrev z h),neg_zero]
  have ho : Characteristic W R (fun _ => 0) := by
    refine ⟨continuousOn_const,fun z h => ?_⟩
    rw [hw z h]
    exact hasDerivAt_const z 0
  have ha : ContinuousOn A (Icc 0 R) :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul
      (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).log
        (fun z h => (hpos z h).ne'))))
  have hd (z : ℝ) (h : z ∈ Ioo 0 R) : HasDerivAt A (D z) z := by
    have hl := (diff_sub t z).log (hpos z (Ioo_subset_Icc_self h)).ne'
    have dd := ((hasDerivAt_id' z).const_mul C).add
      (((hasDerivAt_const z (log t)).sub hl).const_mul (3/4:ℝ))
    convert dd using 1
    unfold D
    ring
  have hproj (z : ℝ) (h : z ∈ Ioo 0 R) : ∃ l : Point →L[ℝ] ℝ, ‖l‖ ≤ 1 ∧
      l (Y z - 0) = ‖Y z - 0‖ ∧ -(D z * ‖Y z - 0‖) ≤ l (W z (Y z) - W z 0) := by
    rw [sub_zero, hw z h, sub_zero]
    obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (Y z)
    refine ⟨l,hl,by simpa using he,?_⟩
    have hu' : ‖W z (Y z)‖ ≤ D z * ‖Y z‖ := by
      simpa only [W,norm_neg,D] using hu _ (hrev z h) (Y z)
    have hu'' : |l (W z (Y z))| ≤ D z * ‖Y z‖ := by
      exact le_trans (by simpa using l.le_of_opNorm_le hl (W z (Y z))) hu'
    exact (neg_le_neg hu'').trans (neg_abs_le _)
  have h := ho.separation_of_projected_bound hy ha (by simp [A]) hd hproj R ⟨hR,le_rfl⟩
  simpa only [Y,sub_zero,A,R,sub_sub_cancel] using h

/-- The constant is independent of the characteristic and its initial radius. -/
def modulusConstant (B C T : ℝ) := (1+B) * exp (C*T) * max 1 (T^(3/4:ℝ))

theorem modulusConstant_pos (hB : 0 ≤ B) (C T : ℝ) : 0 < modulusConstant B C T := by
  have h : (0:ℝ) < max 1 (T^(3/4:ℝ)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact mul_pos (mul_pos (by positivity) (exp_pos _)) h

private theorem factor (C : ℝ) (hr : 0 < r) (ht : 0 < t) :
    exp (C*(t-r)+(3/4)*(log t-log r)) * r =
      exp (C*(t-r)) * t^(3/4:ℝ) * r^(1/4:ℝ) := by
  rw [rpow_def_of_pos ht,rpow_def_of_pos hr]
  conv_lhs => rhs; rw [← exp_log hr]
  rw [← exp_add,← exp_add,← exp_add]
  congr 1
  ring

/-- At distance r from the origin, follow the speed bound up to time r.
Using the singular strain bound only afterwards gives exponent one quarter. -/
theorem modulus (hx : Characteristic u T X) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hz : ∀ s ∈ Ioo 0 T, u s 0 = 0)
    (hv : ∀ s ∈ Ioo 0 T, ∀ x, ‖u s x‖ ≤ B)
    (hu : ∀ s ∈ Ioo 0 T, ∀ x, ‖u s x‖ ≤ (C+(3/4)/s) * ‖x‖)
    (hr : 0 < ‖X 0‖) (hr' : ‖X 0‖ ≤ 1) (ht : t ∈ Icc 0 T) :
    ‖X t‖ ≤ modulusConstant B C T * ‖X 0‖^(1/4:ℝ) := by
  have hearly (s : ℝ) (hs : s ∈ Icc 0 T) (hs' : s ≤ ‖X 0‖) :
      ‖X s‖ ≤ (1+B) * ‖X 0‖ := by
    have hl := (bounded_speed hx hv hs).trans (mul_le_mul_of_nonneg_left hs' hB)
    linarith only [norm_le_norm_sub_add (X s) (X 0), hl]
  rcases le_total t ‖X 0‖ with he|he
  · have hK : 1+B ≤ modulusConstant B C T := by
      have h1 : 1 ≤ exp (C*T) := one_le_exp (mul_nonneg hC (ht.1.trans ht.2))
      exact (le_mul_of_one_le_right (by positivity) h1).trans
        (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    exact (hearly t ht he).trans (mul_le_mul hK
      (self_le_rpow_of_le_one hr.le hr' (by norm_num : (1/4:ℝ) ≤ 1))
      hr.le (modulusConstant_pos hB C T).le)
  calc
    ‖X t‖ ≤ exp (C*(t-‖X 0‖)+(3/4)*(log t-log ‖X 0‖)) * ‖X (‖X 0‖)‖ :=
      later hx hz hu hr he ht.2
    _ ≤ exp (C*(t-‖X 0‖)+(3/4)*(log t-log ‖X 0‖)) * ((1+B)*‖X 0‖) :=
      mul_le_mul_of_nonneg_left (hearly _ ⟨hr.le, he.trans ht.2⟩ le_rfl) (exp_pos _).le
    _ = (1+B) * (exp (C*(t-‖X 0‖)) * t^(3/4:ℝ) * ‖X 0‖^(1/4:ℝ)) := by
      rw [mul_left_comm, factor C hr (hr.trans_le he)]
    _ ≤ (1+B) * (exp (C*T) * max 1 (T^(3/4:ℝ)) * ‖X 0‖^(1/4:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((sub_le_self _ hr.le).trans ht.2) hC))
        ((rpow_le_rpow ht.1 ht.2 (by norm_num : (0:ℝ) ≤ 3/4)).trans (le_max_right _ _))
        (rpow_nonneg ht.1 _) (exp_pos _).le
    _ = _ := by unfold modulusConstant; ring

end Trajectory
end LogEuler.Plane.Rough
