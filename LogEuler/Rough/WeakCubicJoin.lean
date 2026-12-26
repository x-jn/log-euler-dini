/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakCubicLow
public import LogEuler.Rough.WeakCubicHigh

/-! Combining the low and high frequencies in the positive cubic majorant. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Rough.Weak.Cubic

variable {U R : Field} {g h f : Spec} {p b C L : ℝ}

private theorem mixed_leg (hu : Measurable U) (hn : ∀ k, 0 ≤ U k)
    (hr : Measurable R) (hm : ∀ l, 0 ≤ R l) (hc : 0 ≤ C)
    (hw : ∀ l, 1 < ‖l‖ → ‖l‖ * R l ≤ C) (hg : L2 g) (hh : L2 h) (hf : L2 f)
    (hi : regular U g) :
    Bound (fun z => near U z.1 * ‖g z.1‖ * (far R z.2 * ‖h z.2‖) * ‖f (z.1-z.2)‖)
      (C * radiusCost * √(∫ x, Vel U g x ^ 2) * size h * size f) := by
  obtain ⟨hi',hL⟩ := near_regular hn hi
  have hnear (k : Point) := mul_nonneg (near_nn hn k) (norm_nonneg (g k))
  have H := leg left hf (U := fun x => C * (near U x * ‖g x‖))
    (V := fun x => ‖h x‖) (measurable_const.mul ((near_meas hu).mul hg.1.norm))
    hh.1.norm (fun k => mul_nonneg hc (hnear k)) (fun x => norm_nonneg (h x))
    (hi'.const_mul C) hh.2
  rw [integral_const_mul] at H
  refine (H.le ?_).mono ?_ ?_ ?_
  · rw [mul_assoc C radiusCost]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL hc) (size_nn h)) (size_nn f)
  · exact ((((near_meas hu).mul hg.1.norm).comp measurable_fst).mul
      (((far_meas hr).mul hh.1.norm).comp measurable_snd)).mul (hf.1.comp left.1).norm
  · exact fun z => mul_nonneg (mul_nonneg (hnear z.1)
      (mul_nonneg (far_nn hm z.2) (norm_nonneg _))) (norm_nonneg _)
  · intro z
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f (z.1-z.2)))
    rw [mul_assoc C, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (far_le hc hw z.2) (norm_nonneg _)) (hnear z.1)

private theorem low_leg (hu : Measurable U) (hn : ∀ k, 0 ≤ U k)
    (hr : Measurable R) (hm : ∀ l, 0 ≤ R l)
    (hg : L2 g) (hh : L2 h) (hf : L2 f) (hi : regular U g)
    (hL : Integrable (fun x => near R x * ‖h x‖) ∧
      (∫ x, near R x * ‖h x‖) ≤ L * (size h + b)) :
    Bound (fun z => Vel U g z.1 * (near R z.2 * ‖h z.2‖) * ‖f (z.1-z.2)‖)
      (L * √(∫ x, Vel U g x ^ 2) * (size h + b) * size f) := by
  have H := (leg right hf (U := fun x => near R x * ‖h x‖) (V := Vel U g)
    ((near_meas hr).mul hh.1.norm) (vel_meas hu hg)
    (fun x => mul_nonneg (near_nn hm x) (norm_nonneg _)) (vel_nn hn g)
    hL.1 hi).swap
  refine (H.le ?_).congr ?_
  · rw [mul_right_comm L]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL.2
      (Real.sqrt_nonneg _)) (size_nn _)
  · intro z
    exact congrArg (fun t => t * ‖f (z.1-z.2)‖)
      (mul_comm (near R z.2 * ‖h z.2‖) (Vel U g z.1))

def Estimate (U R : Field) (p C : ℝ) : Prop :=
  ∀ {g h f : Spec} {b : ℝ}, L2 g → L2 h → L2 f → regular U g → 0 ≤ b →
    (p = 0 → ∀ k, ‖h k‖ ≤ b) →
    Bound (fun z => Vel U g z.1 * Vel R h z.2 * ‖f (z.1-z.2)‖)
      (C * (size g + √(∫ k, Vel U g k ^ 2)) * (size h+b) * size f)

theorem Estimate.mono (hs : Estimate U R p C) (hc : C ≤ L) : Estimate U R p L := by
  intro g h f b hg hh hf hi hb hz
  exact (hs hg hh hf hi hb hz).le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (add_nonneg (size_nn g) (Real.sqrt_nonneg _)))
    (add_nonneg (size_nn h) hb)) (size_nn f))

private theorem collect {D H r x y z : ℝ} (hl : 0 ≤ L) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hb : 0 ≤ b) :
    L*r*(y+b)*z + D*r*y*z + H*x*y*z ≤ (L + D + H)*(x+r)*(y+b)*z := by
  have ha {A t w : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (hw : 0 ≤ w) (ht' : t ≤ x+r)
      (hw' : w ≤ y+b) : A*t*w*z ≤ A*(x+r)*(y+b)*z :=
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left ht' hA)
      hw' hw (mul_nonneg hA (add_nonneg hx hr))) hz
  have ht : r ≤ x+r := le_add_of_nonneg_left hx
  have hw : y ≤ y+b := le_add_of_nonneg_right hb
  exact (add_le_add (add_le_add (ha hl hr (add_nonneg hy hb) ht le_rfl)
    (ha hd hr hy ht hw)) (ha hh hx hy (le_add_of_nonneg_right hr) hw)).trans_eq (by ring)

/-- All constants are selected before the three spectra. -/
theorem estimate (hp : 0 ≤ p) (hc : 0 < C)
    (hu : Measurable U) (hn : ∀ k, 0 ≤ U k)
    (hU : IntegrableOn (fun k => (‖k‖ * U k)^4) large)
    (hr : Measurable R) (hm : ∀ l, 0 ≤ R l)
    (hw : ∀ l, 1 < ‖l‖ → ‖l‖ * R l ≤ C)
    (hR : IntegrableOn (fun l => (‖l‖ * R l)^4) large)
    (hri : IntegrableOn (fun l => ‖l‖ * R l) small)
    (hrj : 0 < p → IntegrableOn (fun l => (‖l‖ * R l)^2) small) :
    ∃ D : ℝ, 0 < D ∧ Estimate U R p D := by
  obtain ⟨L,hL,hleg⟩ := near_input hp hr hm hri hrj
  let H := √((∫ x, far U x ^ 4) + (∫ x, far R x ^ 4))
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hd : 0 ≤ C*radiusCost := mul_nonneg hc.le (Real.sqrt_nonneg _)
  refine ⟨L + C*radiusCost + H, add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg hL hd) hH, ?_⟩
  intro g h f b hg hh hf hi hb hz
  have ha := low_leg hu hn hr hm hg hh hf hi (hleg hh hb hz)
  have hb' := mixed_leg hu hn hr hm hc.le hw hg hh hf hi
  have he := high hf hg hh (far_meas hu) (far_meas hr) (far_nn hn) (far_nn hm)
    (far_four hU) (far_four hR)
  refine (((ha.add hb').add he).le
    (collect hL.le hd hH (Real.sqrt_nonneg _) (size_nn g) (size_nn h) (size_nn f) hb)).congr ?_
  intro z
  rw [near_far U g, near_far R h]
  ring

end LogEuler.Plane.Rough.Weak.Cubic
