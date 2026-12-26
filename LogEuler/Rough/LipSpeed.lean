/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm
import LogEuler.All.Speed
import LogEuler.Stability.Speed
import LogEuler.Pulse.Kernel

/-! Linear speed bounds from the amplitude and total absolute mass on the plane. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace LogEuler.Plane.Rough
open Picard.Tail

/-- At the Euler endpoint the weighted kernel controls the unit ball and
the kernel is bounded outside it. No support radius enters this estimate. -/
private theorem euler_speed {f : Field} {u : Point → Point} {b : ℝ}
    (hf : Rapid f) (hv : Velocity (doublePower 0) f u)
    (ha : ∀ z, |f z| ≤ b) (hl : (∫ z, |f z|) ≤ b) (x : Point) :
    ‖u x‖ ≤ (16 * Euler.bound + 1) * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (ha 0)
  have hk : heatKernel (volume.restrict (Ioi 0)) = Pulse.K :=
    funext fun z => (Euler.kernel_formula z).2
  have hc := Euler.kernel_bound.centered 0
  rw [hk] at hc
  let F := fun z => weight (0-z) * ‖Pulse.K z‖
  have hF : Integrable (fun z => F (x-z)) ∧ (∫ z, F (x-z)) ≤ Euler.bound := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hc ⊢
    exact ⟨hc.1.comp_sub_left x, (integral_sub_left_eq_self F _ x).trans_le hc.2⟩
  rw [(Pulse.kernel_conv hf hv x).2]
  calc
    _ ≤ ∫ z, 16*b * F (x-z) + |f z| := by
      refine norm_integral_le_of_norm_le
        ((hF.1.const_mul (16*b)).add hf.integrable.abs) ?_
      filter_upwards with z
      rw [norm_smul, Real.norm_eq_abs]
      rcases le_total ‖x-z‖ 1 with hz | hz
      · have hw : 1 ≤ 16 * weight (0-(x-z)) := by
          rw [weight_eq, zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact (pow_le_pow_left₀ (by positivity) (show 1 + ‖x-z‖ ≤ 2 by linarith) 4).trans_eq
            (by norm_num)
        refine le_add_of_le_of_nonneg ?_ (abs_nonneg _)
        calc
          _ ≤ b * ‖Pulse.K (x-z)‖ := mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)
          _ ≤ 16 * weight (0-(x-z)) * (b * ‖Pulse.K (x-z)‖) :=
            le_mul_of_one_le_left (by positivity) hw
          _ = _ := by unfold F; ring
      · have hw : ‖Pulse.K (x-z)‖ ≤ 1 := by simpa using Pulse.K_far zero_lt_one hz
        have hn : 0 ≤ F (x-z) := mul_nonneg (weight_pos _).le (norm_nonneg _)
        exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans
          (le_add_of_nonneg_left (mul_nonneg (by positivity) hn))
    _ ≤ 16*b * Euler.bound + b := by
      rw [integral_add (hF.1.const_mul _) hf.integrable.abs, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hF.2 (by positivity)) hl
    _ = _ := by ring

/-- Speed is controlled linearly by a common bound for the scalar in
L¹ and L∞. The speed estimate itself works for every nonnegative exponent. -/
theorem double_speed {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {u : Point → Point} {b : ℝ},
      Rapid f → Velocity (doublePower p) f u → (∀ z, |f z| ≤ b) →
      (∫ x, |f x|) ≤ b → ∀ x, ‖u x‖ ≤ C*b := by
  have hr : p ∈ insert (0:ℝ) (Ioc 0 1) := by
    rw [Set.insert_left_Ioc zero_le_one]
    exact ⟨hp, hu⟩
  rcases Set.mem_insert_iff.mp hr with he | hpos
  · subst p
    exact ⟨16 * Euler.bound + 1, by linarith [Euler.bound_ge], fun hf hv ha hl =>
      euler_speed hf hv ha hl⟩
  obtain ⟨C, hC, hc⟩ := LogEuler.Plane.double_speed hpos.1
  refine ⟨C, hC, ?_⟩
  intro f u b hf hv ha hl x
  rcases ((abs_nonneg _).trans (ha 0)).eq_or_lt with he | hb
  · subst b
    have hz : ∀ z, f z = 0 := fun z => abs_nonpos_iff.mp (ha z)
    rw [(hv.2.2 x).2]
    simp [wave, transform, hz]
  have hg (z : Point) : |(b⁻¹ • f) z| ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hb),
      ← div_eq_inv_mul, div_le_one hb]
    exact ha z
  have hm : (∫ z, |(b⁻¹ • f) z|) ≤ 16 := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hb),
      integral_const_mul]
    refine le_trans ?_ (by norm_num : (1:ℝ) ≤ 16)
    rw [← div_eq_inv_mul, div_le_one hb]
    exact hl
  have hs := hc (hv.const_smul b⁻¹) (hf.const_smul b⁻¹) hg hm x
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le,
    ← div_eq_inv_mul, div_le_iff₀ hb] at hs
  exact hs

end LogEuler.Plane.Rough
