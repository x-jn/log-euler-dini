/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakLowTime

/-! Finiteness of the relative Fourier energy from a common initial trace. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Rough.Weak

variable {m : ℝ → ℝ} {p S : ℝ} {f : Field} {g h : Path}

namespace Low

private theorem point_bounds {w C L : ℝ} {z : Spec} {k : Point}
    (hw : 0 ≤ w) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hl : ‖k‖ ≤ 1 → ‖k‖^2 * w ≤ C) (hh : 1 ≤ ‖k‖ → w ≤ C)
    (hv : 1 ≤ ‖k‖ → ‖k‖ * w ≤ C) (hz : ‖k‖ ≤ 1 → ‖z k‖^2 ≤ ‖k‖^2 * L) :
    w * ‖z k‖^2 ≤ C * (L + ‖z k‖^2) ∧ (‖k‖ * w * ‖z k‖)^2 ≤ C^2 * (L + ‖z k‖^2) := by
  rcases le_total ‖k‖ 1 with h|h
  · have he : w * ‖z k‖^2 ≤ C * L := by
      refine (mul_le_mul_of_nonneg_left (hz h) hw).trans ?_
      rw [← mul_assoc, mul_comm w]
      exact mul_le_mul_of_nonneg_right (hl h) hL
    refine ⟨he.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC), ?_⟩
    calc
      _ = (‖k‖^2 * w) * (w * ‖z k‖^2) := by ring
      _ ≤ C * (C * L) := mul_le_mul (hl h) he (by positivity) hC
      _ = C^2 * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · have he : ‖z k‖^2 ≤ L + ‖z k‖^2 := le_add_of_nonneg_left hL
    rw [mul_pow (‖k‖ * w)]
    exact ⟨mul_le_mul (hh h) he (sq_nonneg _) hC,
      mul_le_mul (pow_le_pow_left₀ (by positivity) (hv h) 2) he (sq_nonneg _) (sq_nonneg _)⟩

private theorem sqrt_bound {x C L b : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hx : x ≤ C^2 * (L + b^2)) :
    √x ≤ C * (1 + √L) * (1 + b) := by
  calc
    _ ≤ C * (√L + b) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, hx.trans ?_⟩
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith only [Real.sq_sqrt hL, mul_nonneg (Real.sqrt_nonneg L) hb]
    _ ≤ _ := by
      rw [mul_assoc C]
      apply mul_le_mul_of_nonneg_left _ hC
      nlinarith only [mul_nonneg (Real.sqrt_nonneg L) hb]

/-- One common L¹ majorant for the squared low-frequency quotient
suffices for both the weighted energy and the L² velocity estimate. -/
theorem transfer (hm : good m p) {L : Field} (hi : Integrable L) (hl : ∀ k, 0 ≤ L k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Spec, L2 z →
      (∀ᵐ k ∂volume, ‖k‖ ≤ 1 → ‖z k‖^2 ≤ ‖k‖^2 * L k) →
      finite (Q m p) z ∧ regular (Q m p) z ∧
      √(∫ k, Vel (Q m p) z k ^ 2) ≤ C * (1 + size z) := by
  obtain ⟨C,hC,ha,hb,hc⟩ := weight_bounds hm (Or.inr rfl)
  have hL : 0 ≤ ∫ k, L k := integral_nonneg hl
  refine ⟨C * (1 + √(∫ k, L k)), by positivity, ?_⟩
  intro z hz hk
  have he := hk.mono fun k h => point_bounds (z := z) (k := k) (Q_nonneg hm k) hC.le
    (hl k) (ha k) (hb k) (hc k) h
  have hq := (Q_measurable hm).mul (hz.1.norm.pow_const 2)
  have hv := ((measurable_norm.mul (Q_measurable hm)).mul hz.1.norm).pow_const 2
  have hj : Integrable (fun k => L k + ‖z k‖^2) := hi.add hz.2
  have hf : finite (Q m p) z := by
    refine (hj.const_mul C).mono' hq.aestronglyMeasurable ?_
    filter_upwards [he] with k h
    rw [Real.norm_of_nonneg (mul_nonneg (Q_nonneg hm k) (sq_nonneg _))]
    exact h.1
  have hr : regular (Q m p) z := by
    refine (hj.const_mul (C^2)).mono' hv.aestronglyMeasurable ?_
    filter_upwards [he] with k h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h.2
  refine ⟨hf,hr,sqrt_bound hC.le hL (size_nn _) ?_⟩
  have hle := integral_mono_ae hr (hj.const_mul (C^2)) (he.mono fun _ h => h.2)
  rw [integral_const_mul, integral_add hi hz.2] at hle
  rw [size_sq]
  exact hle

/-- A common trace cancels before the two flux bounds are applied.
The same exceptional set of frequencies works at every time. -/
theorem difference_majorant (hp : good m p) (hg : Solution m p S f g)
    (hh : Solution m p S f h) :
    ∃ L : Field, Integrable L ∧ (∀ k, 0 ≤ L k) ∧ ∀ᵐ k ∂volume,
      ‖k‖ ≤ 1 → ∀ t ∈ Icc 0 S, ‖g t k - h t k‖^2 ≤ ‖k‖^2 * L k := by
  obtain ⟨A,ha,ha',ha''⟩ := increment hp hg
  obtain ⟨B,hb,hb',hb''⟩ := increment hp hh
  refine ⟨fun k => 2 * (A k + B k), (ha.add hb).const_mul 2,
    fun k => mul_nonneg (by norm_num) (add_nonneg (ha' k) (hb' k)), ?_⟩
  filter_upwards [ha'', hb''] with k h₁ h₂
  intro hk t ht
  rw [← sub_sub_sub_cancel_right (g t k) (h t k) (spec f k)]
  refine (norm_sub_sq _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (h₁ hk t ht) (h₂ hk t ht))
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)

end Low

/-- Weak solutions with the same initial trace have finite relative
energy and a square-integrable relative velocity almost everywhere in
time. No negative Sobolev norm of the initial trace is assumed. -/
theorem low_difference (hp : good m p) (hg : Solution m p S f g) (hh : Solution m p S f h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Icc 0 S),
      finite (Q m p) (g t - h t) ∧ regular (Q m p) (g t - h t) ∧
      √(∫ k, Vel (Q m p) (g t - h t) k ^ 2) ≤ C * (1 + size (g t - h t)) := by
  obtain ⟨L,hi,hl,hk⟩ := Low.difference_majorant hp hg hh
  obtain ⟨C,hC,hc⟩ := Low.transfer hp hi hl
  refine ⟨C,hC,?_⟩
  filter_upwards [(hg.2.1.delta hh.2.1).2.1, ae_restrict_mem measurableSet_Icc] with t h₁ ht
  exact hc _ h₁.1 (hk.mono fun _ h h' => h h' t ht)

end LogEuler.Plane.Rough.Weak

