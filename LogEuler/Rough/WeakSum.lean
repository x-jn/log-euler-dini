/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakSumFinite
public import LogEuler.Rough.WeakSumLimit
public import LogEuler.Rough.WeakProduct

/-! The diagonal strain inequality for the exact relative energy multiplier. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Rough.Weak
open ResolventSum

private theorem diagonal_product {A g : Spec} {B b l u : ℝ} {L : List ℝ} {n : ℕ}
    (hA : Strain A B) (hg : L2 g) (hl : 0 < l) (hlu : l ≤ u) (hb : band l u g)
    (hb0 : 0 ≤ b) (hn : L.length < n) (hL : ∀ t ∈ L, 0 ≤ t ∧ t ≤ b) :
    ‖trilinear A (mul (productWeight b L) g) g -
      trilinear A g (mul (productWeight b L) g)‖ ≤
      8 * (n : ℝ) * B * energy (R b) g := by
  refine (product_bound hA hg hg hl hlu hb hb hb0 hL).trans ?_
  have hE := Product.energy_R_nonneg hb hl hb0
  rw [mul_assoc _ (√(energy (R b) g)), Real.mul_self_sqrt hE]
  have hc : (L.length : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show L.length + 1 ≤ n from hn)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num)) hA.1) hE

/-- The strain constant is independent of the band, the field and the spectrum.
The input spectrum need not be Hermitian. -/
theorem good.band_strain {m : ℝ → ℝ} {p : ℝ} (hm : good m p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Spec) (B : ℝ) (g : Spec) (l u : ℝ),
      Strain A B → L2 g → 0 < l → l ≤ u → band l u g →
      ‖trilinear A (mul (Q m p) g) g - trilinear A g (mul (Q m p) g)‖ ≤
        C * B * energy (Q m p) g := by
  obtain ⟨n, D, hD, ha⟩ := approximate hm
  refine ⟨8 * (n : ℝ) * D, by positivity, ?_⟩
  intro A B g l u hA hg hl hlu hb
  have hB := hA.1
  have hQ := hg.finite_band hb (Q_measurable hm) (fun _ hk => Q_le hm hl hk)
  apply limit_bound hm hA hg hl hb
  intro ε hε
  obtain ⟨T, hT, hcost, herr⟩ := ha hl hlu hε
  obtain ⟨hi, hf, hs⟩ := finite_bound hA hg hl hb hT
    (fun _ _ hb0 hn hL => diagonal_product hA hg hl hlu hb hb0 hn hL)
  refine ⟨value T, hi, hs.trans ?_, herr⟩
  have hc : 1 * energy (cost T) g ≤ D * energy (Q m p) g := by
    apply energy_le_band hb hf hQ
    intro k hk
    rw [one_mul]
    exact hcost k (hl.trans_le hk.1)
  rw [one_mul] at hc
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 8 * (n : ℝ) * B)).trans_eq ?_
  ring

end LogEuler.Plane.Rough.Weak
