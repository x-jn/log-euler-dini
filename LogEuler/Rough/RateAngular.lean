/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.All.Angular
import LogEuler.Clock

/-! Pointwise control of the mixed strain kernel by arbitrarily small powers.
No lower bound on the angular correction and no sign condition are used. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {α p r : ℝ}

private theorem symbol_growth (hp : 0 < p) (h : m = logPower p ∨ m = doublePower p)
    (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → |m (√q)| ≤ C * (1+q)^(α/4) := by
  let b := α/(4*p)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨(1/b)^p,by positivity,?_⟩
  intro q hq
  have hq' : 0 < 1 + q := by positivity
  have hlog : single (√q) ≤ (1/b) * (1+q)^b := by
    have h' := log_le_sub_one_of_pos (rpow_pos_of_pos hq' b)
    rw [log_rpow hq'] at h'
    rw [single,sq_sqrt hq.le,one_div,le_inv_mul_iff₀ hb]
    linarith
  have hbound : |m (√q)| ≤ (single (√q))^p := by
    rcases h with h|h
    · rw [h,abs_of_nonneg (logPower.nonneg _ _)]
      exact le_rfl
    · rw [h,abs_of_nonneg (doublePower.nonneg _ _),doublePower]
      apply rpow_le_rpow _ _ hp.le
      · exact log_nonneg (le_add_of_nonneg_right (single.nonneg _))
      · linarith only [log_le_sub_one_of_pos (show 0 < 1+single (√q) from
          add_pos_of_pos_of_nonneg zero_lt_one (single.nonneg _))]
  refine hbound.trans ((rpow_le_rpow (single.nonneg _) hlog hp.le).trans_eq ?_)
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hq'.le,
    show b*p = α/4 by unfold b; field_simp]

/-- A decreasing radial majorant at positive radii. -/
def radialMajorant (α r : ℝ) := (1 + 4/r^2)^(α/4) / r^2

theorem radialMajorant_nonneg (α r : ℝ) : 0 ≤ radialMajorant α r := by
  unfold radialMajorant
  positivity

theorem radialMajorant_anti (hα : 0 < α) {s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    radialMajorant α s ≤ radialMajorant α r := by
  have hsq := pow_le_pow_left₀ hr.le hrs 2
  unfold radialMajorant
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
    (div_le_div_of_nonneg_right ?_ (by positivity))
  exact rpow_le_rpow (by positivity) (add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq) _) (by positivity)

theorem radialMajorant_near (hα : 0 < α) (hr : 0 < r) (hr' : r ≤ 1) :
    r^α * radialMajorant α r ≤ 5^(α/4) * r^(-(2-α/2)) := by
  have hh : 1 + 4/r^2 ≤ 5/r^2 := by
    field_simp
    nlinarith
  calc
    r^α * radialMajorant α r ≤ r^α * ((5/r^2)^(α/4) / r^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (rpow_le_rpow (by positivity) hh (by positivity)) (by positivity)) (by positivity)
    _ = 5^(α/4) * r^(-(2-α/2)) := by
      rw [div_rpow (by norm_num) (by positivity),← rpow_two r,← rpow_mul hr.le]
      rw [show r^α * (5^(α/4) / r^(2*(α/4)) / r^(2:ℝ)) =
        5^(α/4) * (r^α / r^(2*(α/4)) / r^(2:ℝ)) by ring]
      rw [← rpow_sub hr,← rpow_sub hr]
      congr 2
      ring

/-- Uniform pointwise control of the exact mixed kernel. -/
theorem angular_majorant
    (hm : ∃ p : ℝ, 0 < p ∧ (m = logPower p ∨ m = doublePower p))
    (hα : 0 < α) {d : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hd : ∀ q : ℝ, 0 < q → |d q| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Point, 0 < ‖x‖ →
      |angular m d x| ≤ C * radialMajorant α ‖x‖ := by
  obtain ⟨p,hp,he⟩ := hm
  obtain ⟨A,hA,hm⟩ := symbol_growth hp he hα
  refine ⟨A*B/π,by positivity,?_⟩
  intro x hx
  let q := 4/Plane.sq x
  have h₁ : |x.1| ≤ ‖x‖ := by simpa using norm_fst_le x
  have h₂ : |x.2| ≤ ‖x‖ := by simpa using norm_snd_le x
  have hs : ‖x‖^2 ≤ Plane.sq x := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases le_total |x.1| |x.2| with hl|hl
    · rw [max_eq_right hl,sq_abs,Plane.sq]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hl,sq_abs,Plane.sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hs' : 0 < Plane.sq x := (by positivity : 0 < ‖x‖^2).trans_le hs
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 4 / ‖x‖^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hs
  change |x.1*x.2*q^2 / (16*π) * m (√q) * d q| ≤ _
  simp only [abs_mul, abs_div, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 16),
    abs_of_nonneg (sq_nonneg q)]
  calc
    _ ≤ ‖x‖ * ‖x‖ * (4 / ‖x‖^2)^2 / (16*π) *
        (A * (1 + 4/‖x‖^2)^(α/4)) * B := by
      refine mul_le_mul ?_ (hd q hq) (abs_nonneg _) (by positivity)
      refine mul_le_mul ?_ ((hm q hq).trans ?_) (abs_nonneg _) (by positivity)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) hx.le)
            (pow_le_pow_left₀ hq.le hq' 2) (by positivity) (by positivity)) (by positivity)
      · exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow (by positivity) (add_le_add_right hq' _) (by positivity)) hA.le
    _ = A*B/π * radialMajorant α ‖x‖ := by
      unfold radialMajorant
      field_simp
      ring

end LogEuler.Plane.Rough
