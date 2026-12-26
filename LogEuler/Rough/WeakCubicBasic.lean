/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Weak
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! Absolute Fubini and Cauchy-Schwarz on the two frequency variables. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace LogEuler.Plane.Rough.Weak.Cubic

abbrev Pair := Point × Point
abbrev μ : Measure Pair := (volume : Measure Point).prod volume

/-- Joint integrability is proved along with every upper estimate. -/
def Bound (F : Pair → ℝ) (A : ℝ) : Prop :=
  Integrable F μ ∧ (∫ z, F z ∂μ) ≤ A

variable {F G : Pair → ℝ} {A B : ℝ}

theorem Bound.le (h : Bound F A) (hab : A ≤ B) : Bound F B :=
  ⟨h.1, h.2.trans hab⟩

theorem Bound.add (hf : Bound F A) (hg : Bound G B) :
    Bound (fun z => F z + G z) (A+B) :=
  ⟨hf.1.add hg.1, (integral_add hf.1 hg.1).trans_le (add_le_add hf.2 hg.2)⟩

theorem Bound.congr (hf : Bound F A) (h : ∀ z, F z = G z) : Bound G A :=
  funext h ▸ hf

theorem Bound.mono (hg : Bound G B) (hm : Measurable F)
    (hn : ∀ z, 0 ≤ F z) (hl : ∀ z, F z ≤ G z) : Bound F B := by
  have hi : Integrable F μ := hg.1.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => (Real.norm_of_nonneg (hn z)).trans_le (hl z))
  exact ⟨hi, (integral_mono hi hg.1 hl).trans hg.2⟩

theorem Bound.swap (hf : Bound F A) : Bound (fun z => F z.swap) A :=
  ⟨hf.1.swap, (integral_prod_swap F).trans_le hf.2⟩

theorem Bound.nested (hf : Bound F A) :
    (∫ k, ∫ l, F (k,l)) ≤ A := (integral_prod F hf.1).symm.trans_le hf.2

private theorem lp_of_square {α : Type} [MeasurableSpace α] {ν : Measure α}
    {X : α → ℝ} (hn : ∀ x, 0 ≤ X x)
    (hi : Integrable (fun x => X x ^ 2) ν) : MemLp X 2 ν := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have he : (fun x => √(X x ^ 2)) = X := funext fun x => Real.sqrt_sq (hn x)
  rw [he] at hm
  exact (memLp_two_iff_integrable_sq hm).2 hi

theorem cauchy {α : Type} [MeasurableSpace α] {ν : Measure α} {X Y : α → ℝ}
    (hx : ∀ a, 0 ≤ X a) (hy : ∀ a, 0 ≤ Y a)
    (hi : Integrable (fun a => X a ^ 2) ν) (hj : Integrable (fun a => Y a ^ 2) ν) :
    Integrable (fun a => X a * Y a) ν ∧
    (∫ a, X a * Y a ∂ν) ≤ √(∫ a, X a ^ 2 ∂ν) * √(∫ a, Y a ^ 2 ∂ν) := by
  have h₁ := lp_of_square hx hi
  have h₂ := lp_of_square hy hj
  refine ⟨h₁.integrable_mul h₂, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := X) (g := Y) (μ := ν) (ae_of_all _ hx) (ae_of_all _ hy)
    (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])
  simpa only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] using h

theorem rows {M : Field} (hm : Measurable F) (hn : ∀ z, 0 ≤ F z)
    (hi : ∀ x : Point, Integrable (fun y => F (x,y))) (hM : Integrable M)
    (hb : ∀ x, (∫ y, F (x,y)) ≤ M x) : Bound F (∫ x, M x) := by
  have hi' : Integrable F μ := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hi, hM.mono' hm.aestronglyMeasurable.norm.integral_prod_right' ?_⟩
    filter_upwards with x
    simp_rw [Real.norm_of_nonneg (hn _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => hn _)]
    exact hb x
  exact ⟨hi', (integral_prod F hi').trans_le (integral_mono hi'.integral_prod_left hM hb)⟩

/-- Both possible orders of the two frequencies preserve the measure of each slice. -/
def Shift (δ : Pair → Point) : Prop :=
  Measurable δ ∧ ∀ H : Field, Integrable H → ∀ x : Point,
    Integrable (fun y => H (δ (x,y))) ∧ (∫ y, H (δ (x,y))) = ∫ y, H y

theorem left : Shift (fun z => z.1 - z.2) := by
  refine ⟨measurable_fst.sub measurable_snd, ?_⟩
  intro H hi x
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  exact ⟨hi.comp_sub_left x, integral_sub_left_eq_self _ _ _⟩

theorem right : Shift (fun z => z.2 - z.1) := by
  refine ⟨measurable_snd.sub measurable_fst, ?_⟩
  intro H hi x
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  exact ⟨hi.comp_sub_right x, integral_sub_right_eq_self _ _⟩

variable {δ : Pair → Point} {f : Spec} {U V : Field}

/-- One integrable factor and two square-integrable factors. -/
theorem leg (hd : Shift δ) (hf : L2 f)
    (hu : Measurable U) (hv : Measurable V) (hu' : ∀ x, 0 ≤ U x) (hv' : ∀ x, 0 ≤ V x)
    (hi : Integrable U) (hj : Integrable (fun x => V x ^ 2)) :
    Bound (fun z => U z.1 * V z.2 * ‖f (δ z)‖)
      ((∫ x, U x) * √(∫ x, V x ^ 2) * size f) := by
  let D := √(∫ x, V x ^ 2) * size f
  have hs (x : Point) : Integrable (fun y => U x * V y * ‖f (δ (x,y))‖) ∧
      (∫ y, U x * V y * ‖f (δ (x,y))‖) ≤ U x * D := by
    obtain ⟨h₁,h₂⟩ := hd.2 _ hf.2 x
    have h := cauchy (Y := fun y => ‖f (δ (x,y))‖) hv' (fun _ => norm_nonneg _) hj h₁
    rw [h₂] at h
    simp only [mul_assoc]
    refine ⟨h.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h.2 (hu' x)
  have h := rows
    (((hu.comp measurable_fst).mul (hv.comp measurable_snd)).mul (hf.1.comp hd.1).norm)
    (fun z => mul_nonneg (mul_nonneg (hu' _) (hv' _)) (norm_nonneg _))
    (fun x => (hs x).1) (hi.mul_const D) (fun x => (hs x).2)
  rw [integral_mul_const, show (∫ x, U x) * D = _ from
    (mul_assoc (∫ x, U x) (√(∫ x, V x ^ 2)) (size f)).symm] at h
  exact h

theorem shifted (hd : Shift δ) (hf : L2 f)
    (hu : Measurable U) (hn : ∀ x, 0 ≤ U x) (hi : Integrable U) :
    Bound (fun z => U z.1 * ‖f (δ z)‖^2) ((∫ x, U x) * squareNorm f) := by
  rw [← integral_mul_const]
  apply rows (M := fun x => U x * squareNorm f)
  · exact (hu.comp measurable_fst).mul ((hf.1.comp hd.1).norm.pow_const 2)
  · exact fun z => mul_nonneg (hn _) (sq_nonneg _)
  · exact fun x => (hd.2 _ hf.2 x).1.const_mul (U x)
  · exact hi.mul_const _
  · intro x
    change (∫ y, U x * ‖f (δ (x,y))‖^2) ≤ U x * squareNorm f
    rw [integral_const_mul, (hd.2 _ hf.2 x).2, squareNorm]

end LogEuler.Plane.Rough.Weak.Cubic
