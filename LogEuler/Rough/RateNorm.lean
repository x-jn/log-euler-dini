/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
public import LogEuler.Heat

/-! Euclidean operator norms on the plane. For a trace-free real two by two
matrix, the maximum absolute row sum equals the maximum absolute column sum.
This gives the Euclidean estimate with constant one in the product norm. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

/-- The Euclidean operator norm, expressed in the original real coordinate pair. -/
def opEuclid (D : Point →L[ℝ] Point) : ℝ :=
  sSup {r : ℝ | ∃ z : Point, Plane.sq z ≤ 1 ∧ r = √(Plane.sq (D z))}

/-- Supremum over all spatial points of the Euclidean operator norm of the derivative. -/
def peakEuclid (v : VectorField) : ℝ := ⨆ x, opEuclid (fderiv ℝ v x)

/-- The matrix diag(1,-1). -/
def stretch : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] theorem stretch_apply (x : Point) : stretch x = (x.1, -x.2) := rfl

namespace Euclidean

variable {D : Point →L[ℝ] Point} {v : VectorField} {B : ℝ}

theorem expand (D : Point →L[ℝ] Point) (z : Point) :
    D z = z.1 • D (1,0) + z.2 • D (0,1) := by
  calc
    D z = D (z.1 • (1,0) + z.2 • (0,1)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul]

private theorem row_sum {a b : ℝ} (hp : |a + b| ≤ B) (hm : |a - b| ≤ B) :
    |a| + |b| ≤ B := by
  rw [abs_le] at hp hm
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith

theorem rows (D : Point →L[ℝ] Point) :
    |(D (1,0)).1| + |(D (0,1)).1| ≤ ‖D‖ ∧
    |(D (1,0)).2| + |(D (0,1)).2| ≤ ‖D‖ := by
  have hp := D.le_opNorm ((1,0) + (0,1))
  have hm := D.le_opNorm ((1,0) - (0,1))
  have hp' : ‖((1,0) + (0,1) : Point)‖ = 1 := by simp [Prod.norm_def]
  have hm' : ‖((1,0) - (0,1) : Point)‖ = 1 := by simp [Prod.norm_def]
  rw [map_add, hp', mul_one, Prod.norm_def, max_le_iff] at hp
  rw [map_sub, hm', mul_one, Prod.norm_def, max_le_iff] at hm
  exact ⟨row_sum hp.1 hm.1, row_sum hp.2 hm.2⟩

private theorem row_sq (a b x y : ℝ) (h : |a| + |b| ≤ B) :
    (x * a + y * b)^2 ≤ B * (|a| * x^2 + |b| * y^2) := by
  have he : 2 * x * y * a * b ≤ |a| * |b| * (x^2 + y^2) := by
    calc
      _ ≤ |2 * x * y * a * b| := le_abs_self _
      _ = |a| * |b| * (2 * |x| * |y|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        ring
      _ ≤ _ := by
        gcongr
        nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  calc
    (x * a + y * b)^2 = a^2 * x^2 + b^2 * y^2 + 2 * x * y * a * b := by ring
    _ ≤ a^2 * x^2 + b^2 * y^2 + |a| * |b| * (x^2 + y^2) :=
      add_le_add le_rfl he
    _ = _ := by
      conv_lhs => rw [← sq_abs a, ← sq_abs b]
      ring

/-- A two-dimensional Schur estimate with a common bound on rows and columns. -/
theorem schur (hB : 0 ≤ B)
    (hr₁ : |(D (1,0)).1| + |(D (0,1)).1| ≤ B)
    (hr₂ : |(D (1,0)).2| + |(D (0,1)).2| ≤ B)
    (hc₁ : |(D (1,0)).1| + |(D (1,0)).2| ≤ B)
    (hc₂ : |(D (0,1)).1| + |(D (0,1)).2| ≤ B)
    (z : Point) : Plane.sq (D z) ≤ B^2 * Plane.sq z := by
  rw [expand D z]
  simp only [Plane.sq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine le_trans (add_le_add (row_sq _ _ _ _ hr₁) (row_sq _ _ _ _ hr₂)) ?_
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg z.1))
      (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg z.2))) hB
  linarith only [h]

theorem sq_le_of_trace (h : (D (1,0)).1 + (D (0,1)).2 = 0) (z : Point) :
    Plane.sq (D z) ≤ ‖D‖^2 * Plane.sq z := by
  obtain ⟨h₁,h₂⟩ := rows D
  have ha : |(D (1,0)).1| = |(D (0,1)).2| := by
    rw [add_eq_zero_iff_eq_neg.mp h, abs_neg]
  refine schur (norm_nonneg _) h₁ h₂ ?_ ?_ z
  · rw [ha, add_comm]; exact h₂
  · rw [← ha, add_comm]; exact h₁

private theorem square_bound (D : Point →L[ℝ] Point) (z : Point) :
    Plane.sq (D z) ≤ (2 * ‖D‖)^2 * Plane.sq z := by
  obtain ⟨h₁,h₂⟩ := rows D
  have ha := abs_nonneg (D (1,0)).1
  have hb := abs_nonneg (D (0,1)).1
  have hc := abs_nonneg (D (1,0)).2
  have hd := abs_nonneg (D (0,1)).2
  refine schur (by positivity) ?_ ?_ ?_ ?_ z <;> linarith

theorem op_le (hB : 0 ≤ B) (h : ∀ z, Plane.sq (D z) ≤ B^2 * Plane.sq z) :
    opEuclid D ≤ B := by
  refine csSup_le ⟨0, 0, by simp [Plane.sq], by simp [Plane.sq]⟩ ?_
  rintro r ⟨z,hz,rfl⟩
  exact Real.sqrt_le_iff.mpr
    ⟨hB,(h z).trans (mul_le_of_le_one_right (sq_nonneg _) hz)⟩

theorem le_op (D : Point →L[ℝ] Point) {z : Point} (hz : Plane.sq z ≤ 1) :
    √(Plane.sq (D z)) ≤ opEuclid D := by
  unfold opEuclid
  refine le_csSup ?_ ⟨z,hz,rfl⟩
  refine ⟨2 * ‖D‖, ?_⟩
  rintro r ⟨w,hw,rfl⟩
  exact Real.sqrt_le_iff.mpr ⟨by positivity,
    (square_bound D w).trans (mul_le_of_le_one_right (sq_nonneg _) hw)⟩

theorem fst_le_op (D : Point →L[ℝ] Point) :
    |(D (1,0)).1| ≤ opEuclid D := by
  refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_op D (z := (1,0)) (by simp [Plane.sq]))
  rw [sq_abs, Plane.sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Euclidean

theorem opEuclid_le_of_trace {D : Point →L[ℝ] Point}
    (h : (D (1,0)).1 + (D (0,1)).2 = 0) : opEuclid D ≤ ‖D‖ :=
  Euclidean.op_le (norm_nonneg _) (Euclidean.sq_le_of_trace h)

theorem opEuclid_le_two_mul (D : Point →L[ℝ] Point) : opEuclid D ≤ 2 * ‖D‖ :=
  Euclidean.op_le (by positivity) (Euclidean.square_bound D)

theorem peakEuclid_bounds {v : VectorField} {B : ℝ}
    (h : ∀ x, opEuclid (fderiv ℝ v x) ≤ B) :
    |(fderiv ℝ v 0 (1,0)).1| ≤ peakEuclid v ∧ peakEuclid v ≤ B := by
  have hb : BddAbove (range fun x => opEuclid (fderiv ℝ v x)) :=
    ⟨B, forall_mem_range.mpr h⟩
  exact ⟨(Euclidean.fst_le_op _).trans (le_ciSup hb 0), ciSup_le h⟩

end LogEuler.Plane.Rough
