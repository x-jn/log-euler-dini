/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.LipSlice
public import LogEuler.Euler.Kernel
import all LogEuler.HeatShift

/-!
# Stability of one heat slice under two area-preserving maps

Pull each integral back to the common label space. This uses only the
pushforward identity. The two Gaussian envelopes controlling the kernel
difference may then be integrated separately, even when the displacement
varies with the label.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal
namespace LogEuler.Plane.Rough

variable {f r g k : Field} {X Y : Point → Point} {b δ D h : ℝ}

private theorem mp_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hX : MeasurePreserving X volume volume) {F : Point → E} (hi : Integrable F) :
    (∫ z, F (X z)) = ∫ z, F z := by
  have he := integral_map (f := F) hX.measurable.aemeasurable
    (show AEStronglyMeasurable F (Measure.map X volume) by
      rw [hX.map_eq]
      exact hi.aestronglyMeasurable)
  rw [hX.map_eq] at he
  exact he.symm

private theorem mp_shift (hX : MeasurePreserving X volume volume) (x : Point) :
    MeasurePreserving (fun z => x - X z) volume volume := by
  have hs : MeasurePreserving (fun z : Point => x-z) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.measurePreserving_sub_left _ _
  exact hs.comp hX

private def moved (h : ℝ) (x : Point) (X : Point → Point) (z : Point) : Point :=
  velocityHeat h (x-X z)

private theorem mp_slice (hg : Rapid g) (hX : MeasurePreserving X volume volume)
    (hfx : ∀ z, g (X z) = f z) (hh : 0 < h) (x : Point) :
    sliceV g h x = ∫ z, f z • moved h x X z := by
  unfold sliceV
  rw [← mp_integral hX (heatVector_pair_integrable hg.integrable x hh)]
  simp_rw [hfx, heatVector_eq_velocityHeat hh]
  rfl

private theorem moved_l1 (hX : MeasurePreserving X volume volume)
    (hh : 0 < h) (x : Point) :
    Integrable (moved h x X) ∧ (∫ z, ‖moved h x X z‖) ≤ 2 / √h := by
  obtain ⟨hi,he⟩ := velocityHeat_l1 hh
  exact ⟨((mp_shift hX x).integrable_comp hi.aestronglyMeasurable).mpr hi,
    (mp_integral (mp_shift hX x) hi.norm).trans_le he⟩

private theorem moved_distance (hD : ∀ z, ‖X z - Y z‖ ≤ D) (x z : Point) :
    ‖(x-X z) - (x-Y z)‖ ≤ D := by
  rw [sub_sub_sub_cancel_left, norm_sub_rev]
  exact hD z

private theorem moved_diff_sup (hD : ∀ z, ‖X z - Y z‖ ≤ D)
    (hh : 0 < h) (x z : Point) :
    ‖moved h x X z - moved h x Y z‖ ≤ D/h^2 :=
  (velocityHeat_lip hh _ _).trans ((mul_le_mul_of_nonneg_left (moved_distance hD x z)
    (by positivity : (0:ℝ) ≤ 1/h^2)).trans_eq (by ring))

private theorem moved_diff_l1 (hX : MeasurePreserving X volume volume)
    (hY : MeasurePreserving Y volume volume) (hD : ∀ z, ‖X z - Y z‖ ≤ D)
    (hh : 0 < h) (x : Point) :
    (∫ z, ‖moved h x X z - moved h x Y z‖) ≤ min (4/√h) (24*D/h) := by
  obtain ⟨hi,he⟩ := moved_l1 hX hh x
  obtain ⟨hi',he'⟩ := moved_l1 hY hh x
  have hid := (hi.sub hi').norm
  simp only [Pi.sub_apply] at hid
  refine le_min ?_ ?_
  · refine (integral_mono hid (hi.norm.add hi'.norm) (fun _ => norm_sub_le _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi.norm hi'.norm]
    exact (add_le_add he he').trans_eq (by ring)
  · obtain ⟨hm,hm'⟩ := majorant_mass hh
    have hmx := ((mp_shift hX x).integrable_comp hm.aestronglyMeasurable).mpr hm
    have hmy := ((mp_shift hY x).integrable_comp hm.aestronglyMeasurable).mpr hm
    have hmxy := (hmx.add hmy).const_mul (12*D/(8*π*h^2))
    simp only [Function.comp_def, Pi.add_apply] at hmxy hmx hmy
    refine (integral_mono hid hmxy (fun z => ?_)).trans_eq ?_
    · refine (pointwise hh (x-X z) (x-Y z)).trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (moved_distance hD x z) (by norm_num)) (by positivity))
        (add_nonneg (exp_pos _).le (exp_pos _).le)
    · rw [integral_const_mul, integral_add hmx hmy, mp_integral (mp_shift hX x) hm,
        mp_integral (mp_shift hY x) hm, hm']
      field_simp
      ring

private theorem amp_force {P : Point → Point} (hP : Integrable P)
    (hb : ∀ z, |f z| ≤ b) :
    ‖∫ z, f z • P z‖ ≤ b * ∫ z, ‖P z‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hP.norm.const_mul b) ?_
  filter_upwards with z
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _)

private theorem mass_force {P : Point → Point} {A : ℝ} (hf : Integrable f)
    (hl : (∫ z, |f z|) ≤ b) (hP : ∀ z, ‖P z‖ ≤ A) :
    ‖∫ z, f z • P z‖ ≤ b * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl ((norm_nonneg _).trans (hP 0)))
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.abs.mul_const A) ?_
  filter_upwards with z
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hP z) (abs_nonneg _)

/-- The estimate using amplitudes applies at small and intermediate heat
times. The estimate using total masses is integrable at large heat times. -/
theorem transport_slice (hf : Rapid f) (hr : Rapid r) (hg : Rapid g) (hk : Rapid k)
    (hX : MeasurePreserving X volume volume) (hY : MeasurePreserving Y volume volume)
    (hfx : ∀ z, g (X z) = f z) (hry : ∀ z, k (Y z) = r z)
    (hb : ∀ z, |f z| ≤ b) (hl : (∫ z, |f z|) ≤ b)
    (hδ : ∀ z, |f z - r z| ≤ δ) (hm : (∫ z, |f z - r z|) ≤ δ)
    (hD : ∀ z, ‖X z - Y z‖ ≤ D) (hh : 0 < h) (x : Point) :
    ‖sliceV g h x - sliceV k h x‖ ≤ b * min (4/√h) (24*D/h) + δ*(2/√h) ∧
    ‖sliceV g h x - sliceV k h x‖ ≤ b * (D/h^2) + δ*(1/(h*√h)) := by
  have hb' := (abs_nonneg _).trans (hb 0)
  have hδ' := (abs_nonneg _).trans (hδ 0)
  obtain ⟨hi,he⟩ := moved_l1 hY hh x
  have hid := (moved_l1 hX hh x).1.sub hi
  have ha : Integrable (fun z => f z • (moved h x X - moved h x Y) z) :=
    hid.bdd_smul b hf.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hc : Integrable (fun z => (f-r) z • moved h x Y z) :=
    hi.bdd_smul δ (hf.1.continuous.sub hr.1.continuous).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hδ z)
  have hfr : ∀ z, |(f-r) z| ≤ δ := hδ
  have hrr (z : Point) : |r z| ≤ b+δ := by
    have ha := abs_sub_abs_le_abs_sub (r z) (f z)
    rw [abs_sub_comm] at ha
    linarith [hb z, hδ z]
  have hi₁ : Integrable (fun z => f z • moved h x X z) :=
    (moved_l1 hX hh x).1.bdd_smul b hf.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hi₂ : Integrable (fun z => r z • moved h x Y z) :=
    hi.bdd_smul (b+δ) hr.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hrr z)
  have hs : sliceV g h x - sliceV k h x =
      (∫ z, f z • (moved h x X - moved h x Y) z) +
      (∫ z, (f-r) z • moved h x Y z) := by
    rw [mp_slice hg hX hfx hh, mp_slice hk hY hry hh,
      ← integral_sub hi₁ hi₂, ← integral_add ha hc]
    apply integral_congr_ae
    filter_upwards with z
    simp only [Pi.sub_apply, sub_smul, smul_sub]
    abel
  rw [hs]
  constructor
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (amp_force hid hb).trans
        (mul_le_mul_of_nonneg_left (moved_diff_l1 hX hY hD hh x) hb')
    · exact (amp_force hi hfr).trans (mul_le_mul_of_nonneg_left he hδ')
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact mass_force hf.integrable hl (moved_diff_sup hD hh x)
    · exact mass_force (hf.integrable.sub hr.integrable) hm
        (fun z => Picard.Tail.velocityHeat_sup hh (x-Y z))

end LogEuler.Plane.Rough
