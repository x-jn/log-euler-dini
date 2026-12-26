/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm
public import LogEuler.All.Window
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral

/-! Exact Fourier energy of a difference of translates. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Rough.Dini

variable {f : Field} {A b : ℝ}

local instance : Measure.IsAddLeftInvariant (volume : Measure Point) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

/-- Spatial translation difference, with the same displacement at each point. -/
def jump (f : Field) (v : Point) : Field := (fun x => f (v+x)) - f

theorem jump_rapid (hf : Rapid f) (v : Point) : Rapid (jump f v) :=
  (hf.translate v).sub hf

theorem jump_osc (hb : ∀ x, |f x| ≤ b) {j : ℕ} {v : Point} (hv : ‖v‖ ≤ ((2:ℝ)^j)⁻¹)
    (x : Point) : |jump f v x| ≤ Zoom.osc f j :=
  Zoom.le_osc hb (x := v+x) (y := x) (by rwa [add_sub_cancel_right])

/-- Both copies cost the same Sobolev bound, independently of the displacement. -/
theorem jump_sob (hf : Rapid f) (ha : SobBound f A) (v : Point) :
    SobBound (jump f v) (2*A) := by
  intro i hi
  obtain ⟨hd, hb⟩ := ha i hi
  have ht := hd.comp_add_left v
  rw [jump, iteratedFDeriv_sub ((hf.translate v).1.of_le (by simp)) (hf.1.of_le (by simp)),
    iteratedFDeriv_comp_add_left']
  refine ⟨ht.sub hd, (integral_mono (ht.sub hd).norm (ht.norm.add hd.norm)
    (fun x => norm_sub_le _ _)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ht.norm hd.norm, two_mul]
  refine add_le_add ?_ hb
  exact (integral_add_left_eq_self (fun x => ‖iteratedFDeriv ℝ i f x‖) v).trans_le hb

private theorem phases (hf : Rapid f) (k : Point) :
    Integrable (fun y => f y * cos (dot k y)) ∧
    Integrable (fun y => f y * sin (dot k y)) := by
  have hd : Continuous (fun y => dot k y) := by unfold dot; fun_prop
  exact ⟨hf.integrable.mul_bdd (continuous_cos.comp hd).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using abs_cos_le_one (dot k y)),
    hf.integrable.mul_bdd (continuous_sin.comp hd).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa using abs_sin_le_one (dot k y))⟩

private theorem translate_components (hf : Rapid f) (v k : Point) :
    transform (fun x => f (v+x)) k =
      ((transform f k).1 * cos (dot k v) - (transform f k).2 * sin (dot k v),
       (transform f k).2 * cos (dot k v) + (transform f k).1 * sin (dot k v)) := by
  obtain ⟨hc, hs⟩ := phases hf k
  have hd (y : Point) : dot k (v+y) - dot k v = dot k y := by simp [dot]; ring
  apply Prod.ext
  · dsimp only [transform]
    rw [integral_neg, neg_mul, sub_neg_eq_add, ← integral_mul_const, ← integral_mul_const,
      ← integral_add (hc.mul_const _) (hs.mul_const _)]
    conv_rhs => rw [← integral_add_left_eq_self _ v]
    apply integral_congr_ae
    filter_upwards with y
    rw [← hd y, cos_sub]
    ring
  · dsimp only [transform]
    rw [integral_neg, integral_neg, neg_mul, neg_add_eq_sub, ← integral_mul_const,
      ← integral_mul_const, ← integral_sub (hc.mul_const _) (hs.mul_const _), ← integral_neg]
    conv_rhs => rw [← integral_add_left_eq_self _ v]
    apply integral_congr_ae
    filter_upwards with y
    rw [← hd y, sin_sub]
    ring

private theorem jump_transform (hf : Rapid f) (v k : Point) :
    transform (jump f v) k = transform (fun x => f (v+x)) k - transform f k := by
  obtain ⟨hc, hs⟩ := phases hf k
  obtain ⟨hc', hs'⟩ := phases (hf.translate v) k
  apply Prod.ext
  · simp only [jump, transform, Prod.fst_sub, Pi.sub_apply, sub_mul]
    rw [integral_sub hc' hc]
  · simp only [jump, transform, Prod.snd_sub, Pi.sub_apply, sub_mul, integral_neg]
    rw [integral_sub hs' hs]
    ring

/-- Multiplication by the exact shift factor, in real angular frequencies. -/
theorem jump_sq (hf : Rapid f) (v k : Point) :
    sq (transform (jump f v) k) = 2 * sq (transform f k) * (1 - cos (dot k v)) := by
  rw [jump_transform hf, translate_components hf]
  simp only [sq, Prod.fst_sub, Prod.snd_sub]
  calc
    _ = ((transform f k).1^2 + (transform f k).2^2) *
        (sin (dot k v)^2 + cos (dot k v)^2 + 1 - 2 * cos (dot k v)) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq]; ring

end LogEuler.Plane.Rough.Dini
