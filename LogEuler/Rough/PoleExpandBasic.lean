/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PoleBasic

/-! Cumulative mass of the poles of a positive rational approximant. -/
@[expose] public section
noncomputable section
open Set
namespace LogEuler.Plane.Rough.Pole

/-- Each repeated pole is counted with its own weight. A pole at zero contributes
also at the threshold zero. -/
def cum (L : List (ℝ × ℝ)) (s : ℝ) : ℝ :=
  (L.map fun p => if p.2 ≤ s then p.1 else 0).sum

@[simp] theorem cum_nil (s : ℝ) : cum [] s = 0 := by simp [cum]

@[simp] theorem cum_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) (s : ℝ) :
    cum (p :: L) s = (if p.2 ≤ s then p.1 else 0) + cum L s := by simp [cum]

@[simp] theorem cum_append (L M : List (ℝ × ℝ)) (s : ℝ) :
    cum (L ++ M) s = cum L s + cum M s := by simp [cum]

variable {L : List (ℝ × ℝ)} {s : ℝ}

theorem positive.cum_nonneg (h : positive L) (s : ℝ) : 0 ≤ cum L s := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp, hL⟩ := positive_cons.mp h
    rw [cum_cons]
    exact add_nonneg (ite_nonneg hp.1 le_rfl) (ih hL)

/-- At every strictly positive threshold, each counted atom has transfer
factor at least one half. This estimate does not require strictly positive poles. -/
theorem positive.cum_le_measureSum (h : positive L) (hs : 0 < s) :
    cum L s ≤ 2 * measureSum L s := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp, hL⟩ := positive_cons.mp h
    rw [cum_cons, measureSum_cons, mul_add]
    refine add_le_add ?_ (ih hL)
    split
    next hps =>
      have hhalf : (1:ℝ)/2 ≤ sa p.2 s := by
        refine le_trans ?_ (sa_anti hp.2 hps hs)
        unfold sa
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith only [mul_le_mul_of_nonneg_left hhalf hp.1]
    next => exact mul_nonneg zero_le_two (mul_nonneg hp.1 (sa_pos hp.2 hs).le)

end LogEuler.Plane.Rough.Pole
