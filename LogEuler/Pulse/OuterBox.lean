/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Tools
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Geometry for insertion under the common Euler strain cap. The two
scalar fields coincide on the rim separating the small component from
the exterior comparison region. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse.Exterior

variable {f F : Field} {T B R Q M L c A G D C b t : ℝ} {θ η : History}
  {u v : ℝ → Point → Point}

/-- A spatial split for the signed scalar difference. The equality on the
rim allows an unconstrained spatial derivative test at a positive maximum. -/
def Split (g : Field) (M R L b : ℝ) : Prop :=
  (∀ x, M < ‖x‖ → g x = 0) ∧
  (∀ x, L * ‖x‖ ≤ 3 * R → |g x| ≤ b) ∧
  (∀ x, L * ‖x‖ = 3 * R → g x = 0)

private theorem path_label (h : Closed (doublePower 0) f T θ u) (ho : OddOdd f)
    (hB : 1 ≤ B) (hBT : B * T ≤ 1) (hu : Cap u T B)
    (ht : t ∈ Icc 0 T) (x : Point) :
    ∃ y, θ t x = f y ∧ ‖x‖ ≤ exp 1 * ‖y‖ ∧ ‖y‖ ≤ exp 1 * ‖x‖ := by
  have hB₀ := zero_le_one.trans hB
  have hl (s : ℝ) (hs : s ∈ Icc 0 T) (x y : Point) :
      ‖u s x - u s y‖ ≤ B * ‖x - y‖ := by
    have hv := (h.2.2.2.2.2 s hs).2.1
    have hd := (hv.smooth_of_bound (SymbolBound.doublePower_bound le_rfl)
      (h.rapid_at hs).moments).differentiable (by simp)
    exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => hu s hs z) (mem_univ y) (mem_univ x)
  obtain ⟨X, rfl, hx⟩ := h.path_deriv hB₀ hl ht x
  have hzero (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun _ : ℝ => (0 : Point)) (u s 0) (Icc 0 T) s := by
    rw [h.stagnation euler_theory.1.1 ho hs]
    exact (hasDerivAt_const s 0).hasDerivWithinAt
  have hX : Characteristic u T X :=
    ⟨HasDerivWithinAt.continuousOn hx, fun s hs =>
      (hx s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, h.1.le⟩
  have htime := (mul_le_mul_of_nonneg_left ht.2 hB₀).trans hBT
  refine ⟨X 0, h.conserved hX ht, ?_, ?_⟩
  · have hp := path_distance hl hx hzero h0 ht
    simp only [sub_zero, abs_of_nonneg ht.1] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr htime) (norm_nonneg _))
  · have hp := path_distance hl hx hzero ht h0
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr htime) (norm_nonneg _))

private theorem inner_zero (hR : 1 ≤ R) (ha : Annulus F R)
    (hL : 0 < L) {x y : Point} (hx : 3 * R ≤ L * ‖x‖)
    (hy : ‖x‖ ≤ exp 1 * ‖y‖) : F (L • y) = 0 := by
  by_contra hn
  have hb := (ha _ hn).2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL] at hb
  have hbad : 3 * R ≤ exp 1 * R := calc
    _ ≤ L * (exp 1 * ‖y‖) := hx.trans (mul_le_mul_of_nonneg_left hy hL.le)
    _ = exp 1 * (L * ‖y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (exp_pos _).le
  exact (mul_lt_mul_of_pos_right exp_one_lt_three (zero_lt_one.trans_le hR)).not_ge hbad

/-- Outside the initial small box the insertion has not changed the datum. -/
theorem same_start (hR : 1 ≤ R) (ha : Annulus F R) (hL : 0 < L)
    (h : Closed (doublePower 0) f T θ u)
    (h' : Closed (doublePower 0) (addShell f F c L) T η v) :
    ∀ x, 3 * R ≤ L * ‖x‖ → θ 0 x = η 0 x := by
  intro x hx
  have hx' := le_mul_of_one_le_left (norm_nonneg x) (one_le_exp (show (0:ℝ) ≤ 1 from zero_le_one))
  rw [h.2.1, h'.2.1, addShell, inner_zero hR ha hL hx hx', mul_zero, add_zero]

/-- The gap between the two transported components is uniform in time.
No derivative bound on the inserted scalar enters this statement. -/
theorem split (hR : 1 ≤ R) (ha : Annulus F R) (hA : ∀ z, |F z| ≤ A)
    (hQ : 1 ≤ Q) (hf : Annulus f Q)
    (h' : Closed (doublePower 0) (addShell f F c L) T η v)
    (ho : OddOdd (addShell f F c L)) (hB : 1 ≤ B) (hBT : B * T ≤ 1)
    (hv : Cap v T B) (hc : 0 < c) (hL : 6 * (3 * Q) * R ≤ L)
    (ht : t ∈ Icc 0 T) (hθ : Annulus (θ t) (3 * Q)) :
    Split (θ t - η t) (3 * Q) R L (c * A) := by
  have hR₀ := zero_lt_one.trans_le hR
  have hQ₀ := zero_lt_one.trans_le hQ
  have hM : 1 ≤ 3 * Q := by linarith
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hsmall (x : Point) (hx : L * ‖x‖ ≤ 3 * R) : 3 * Q * ‖x‖ < 1 := by
    have h := (mul_le_mul_of_nonneg_right hL (norm_nonneg x)).trans hx
    apply lt_of_mul_lt_mul_right _ hR₀.le
    linarith
  have hnear (x : Point) (hx : L * ‖x‖ ≤ 3 * R) :
      ∃ y, (θ t - η t) x = -(c * F (L • y)) ∧ ‖x‖ ≤ exp 1 * ‖y‖ := by
    obtain ⟨y, hy, hxy, hyx⟩ := path_label h' ho hB hBT hv ht x
    have hx' := hsmall x hx
    have hzero : θ t x = 0 := by
      by_contra hn
      exact hx'.not_ge (hθ _ hn).1
    have hzero' : f y = 0 := by
      by_contra hn
      have h := hyx.trans (mul_le_mul_of_nonneg_right exp_one_lt_three.le (norm_nonneg x))
      have hb := ((hf _ hn).1).trans (mul_le_mul_of_nonneg_left h hQ₀.le)
      linarith
    refine ⟨y, ?_, hxy⟩
    rw [Pi.sub_apply, hy, addShell, hzero, hzero', zero_add, zero_sub]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy, _⟩ := path_label h' ho hB hBT hv ht x
    have hzero : θ t x = 0 := by
      by_contra hn
      exact hx.not_ge (hθ _ hn).2
    have hzero' : f y = 0 := by
      by_contra hn
      have hh := hxy.trans (mul_le_mul_of_nonneg_right exp_one_lt_three.le (norm_nonneg y))
      linarith [(hf _ hn).2]
    have hout : 3 * R ≤ L * ‖x‖ := by
      by_contra! hn
      exact (hsmall x hn.le).not_ge (one_le_mul_of_one_le_of_one_le hM (hM.trans hx.le))
    rw [Pi.sub_apply, hzero, hy, addShell, hzero', inner_zero hR ha hL₀ hout hxy,
      mul_zero, add_zero, sub_self]
  · intro x hx
    obtain ⟨y, hy, _⟩ := hnear x hx
    rw [hy, abs_neg, abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (hA _) hc.le
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hnear x hx.le
    rw [hy, inner_zero hR ha hL₀ hx.ge hxy, mul_zero, neg_zero]

end LogEuler.Plane.Pulse.Exterior
