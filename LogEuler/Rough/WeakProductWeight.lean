/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakProductEnergy
public import LogEuler.Rough.WeakProductFactor
public import LogEuler.Rough.WeakResolventBasic

/-! Energy comparisons for a largest pole and its lower factors. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace LogEuler.Plane.Rough.Weak

variable {l u b t : ℝ} {f g : Spec} {k : Point} {L : List ℝ}

def productWeight (b : ℝ) (L : List ℝ) (k : Point) : ℝ :=
  R b k * Pole.factors L (Plane.sq k)

theorem measurable_productWeight (b : ℝ) (L : List ℝ) : Measurable (productWeight b L) :=
  (measurable_R b).mul (measurable_factors_sq L)

theorem productWeight_le (hl : 0 < l) (hb : 0 ≤ b) (hL : ∀ t ∈ L, 0 ≤ t ∧ t ≤ b)
    (hk : Plane.sq k ∈ Icc l u) : |productWeight b L k| ≤ 1/l := by
  have h := Pole.factors_bounds (P:=L) (fun t ht => (hL t ht).1) (hl.trans_le hk.1)
  rw [productWeight,abs_mul,abs_of_pos h.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) h.2).trans (R_le hl hb hk)

namespace Product

theorem l2_product (hf : L2 f) (hf' : band l u f) (hl : 0 < l) (hb : 0 ≤ b)
    (hL : ∀ t ∈ L, 0 ≤ t ∧ t ≤ b) : L2 (mul (productWeight b L) f) :=
  hf.mul_band hf' (measurable_productWeight b L) (fun _ hk => productWeight_le hl hb hL hk)

theorem l2_atom (hf : L2 f) (hf' : band l u f) (hl : 0 < l) (ht : 0 ≤ t) :
    L2 (mul (atomWeight t) f) := by
  apply hf.mul_band hf' (measurable_atomWeight t) (C:=1)
  intro k hk
  have hz := hl.trans_le hk.1
  rw [atomWeight,abs_of_pos (Pole.sa_pos ht hz)]
  exact Pole.sa_le_one ht hz

theorem l2_R (hf : L2 f) (hf' : band l u f) (hl : 0 < l) (hb : 0 ≤ b) :
    L2 (mul (R b) f) :=
  hf.mul_band hf' (measurable_R b) (fun _ hk => R_le hl hb hk)

theorem finite_R (hf : L2 f) (hf' : band l u f) (hl : 0 < l) (hb : 0 ≤ b) :
    finite (R b) f :=
  hf.finite_band hf' (measurable_R b) (fun _ hk => R_le hl hb hk)

theorem energy_R_nonneg (hf' : band l u f) (hl : 0 < l) (hb : 0 ≤ b) :
    0 ≤ energy (R b) f := by
  apply energy_nonneg_band hf'
  intro k hk
  exact inv_nonneg.mpr (add_nonneg (hl.le.trans hk.1) hb)

theorem energy_atom (hf : L2 f) (hf' : band l u f) (hl : 0 < l) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    energy (R b) (mul (atomWeight t) f) ≤ energy (R b) f := by
  have hw := finite_R (l2_atom hf hf' hl ht) (hf'.mul _) hl hb
  have hv := finite_R hf hf' hl hb
  suffices 1 * energy (R b) (mul (atomWeight t) f) ≤ 1 * energy (R b) f by simpa using this
  apply energy_mul_le_band hf' hw hv
  intro k hk
  have hz := hl.trans_le hk.1
  have hq := Pole.sa_pos ht hz
  have hp := Pole.sa_le_one ht hz
  have hr : 0 ≤ R b k := inv_nonneg.mpr (add_nonneg hz.le hb)
  apply mul_le_of_le_one_right (by positivity)
  unfold atomWeight
  nlinarith


/-- Cancellation of the largest pole scales. No division by b is needed. -/
theorem energy_gain (hf : L2 f) (hg : L2 g) (hl : 0 < l)
    (hf' : band l u f) (hg' : band l u g) (hb : 0 ≤ b) (ht : 0 ≤ t) (htb : t ≤ b)
    (hL : ∀ a ∈ L, 0 ≤ a ∧ a ≤ b) :
    t * Real.sqrt (energy (R t) (mul (productWeight b L) f)) * Real.sqrt (energy (R t) g)
      ≤ Real.sqrt (energy (R b) f) * Real.sqrt (energy (R b) g) := by
  apply sqrt_gain (b:=b) ht (energy_R_nonneg (hf'.mul _) hl ht) (energy_R_nonneg hf' hl hb)
    (energy_R_nonneg hg' hl hb)
  · have hw := finite_R (l2_product hf hf' hl hb hL) (hf'.mul _) hl ht
    have hv := finite_R hf hf' hl hb
    rw [← one_mul (energy (R b) f)]
    apply energy_mul_le_band hf' hw hv
    intro k hk
    rw [one_mul]
    have hz := hl.trans_le hk.1
    have he := Pole.factors_bounds (P:=L) (fun a ha => (hL a ha).1) hz
    exact gain_left hz ht hb he.1.le he.2
  · apply energy_le_band hg' (finite_R hg hg' hl ht) (finite_R hg hg' hl hb)
    intro k hk
    exact gain_right (hl.trans_le hk.1) ht htb

end Product
end LogEuler.Plane.Rough.Weak
