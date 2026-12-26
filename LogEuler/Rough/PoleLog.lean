/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PoleBasic
import Mathlib.Tactic.FieldSimp

/-! A finite logarithmic telescope with global one-sided error. -/
@[expose] public section
noncomputable section
namespace LogEuler.Plane.Rough.Pole

private def logList (n : ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | i+1 => (1/((i:ℝ)+1), n/((i:ℝ)+1)) :: logList n i

private theorem logList_positive {n : ℝ} (hn : 0 < n) (i : ℕ) : positive (logList n i) := by
  induction i with
  | zero => exact positive_nil
  | succ i ih =>
    rw [logList, positive_cons]
    exact ⟨⟨by positivity, by positivity⟩,ih⟩

private theorem increment {x n a : ℝ} (hx : 0 < x) (hn : 0 < n) (hna : n ≤ a) :
    x / (a+x) ≤ Real.log (a+x) - Real.log a ∧
    Real.log (a+x) - Real.log a ≤ (1+x/n) * (x / (a+x)) := by
  have ha := hn.trans_le hna
  have hp : 0 < a+x := by positivity
  constructor
  · have h := Real.log_le_sub_one_of_pos (show 0 < a/(a+x) by positivity)
    rw [Real.log_div ha.ne' hp.ne'] at h
    rw [show x/(a+x) = 1-a/(a+x) by field_simp; ring]
    linarith
  · have h := Real.log_le_sub_one_of_pos (show 0 < (a+x)/a by positivity)
    rw [Real.log_div hp.ne' ha.ne'] at h
    apply h.trans
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hna (show 0 ≤ x^2 by positivity)]

private theorem logList_bound {x n : ℝ} (hx : 0 < x) (hn : 0 < n) (i : ℕ) :
    measureSum (logList n i) x ≤ Real.log (n+i*x) - Real.log n ∧
    Real.log (n+i*x) - Real.log n ≤ (1+x/n) * measureSum (logList n i) x := by
  induction i with
  | zero => simp [logList]
  | succ i ih =>
    have hi : n ≤ n+i*x := by exact le_add_of_nonneg_right (by positivity)
    obtain ⟨hl,hu⟩ := increment hx hn hi
    rw [logList, measureSum_cons, Nat.cast_succ]
    change 1/((i:ℝ)+1) * sa (n/((i:ℝ)+1)) x + _ ≤ _ ∧ _ ≤
      _ * (1/((i:ℝ)+1) * sa (n/((i:ℝ)+1)) x + _)
    rw [show 1/((i:ℝ)+1) * sa (n/((i:ℝ)+1)) x = x/(n+i*x+x) by
      unfold sa
      field_simp
      ring, show n+((i:ℝ)+1)*x = n+i*x+x by ring]
    constructor <;> linarith

theorem approx_log : Approx (fun z => Real.log (1+z)) := by
  intro l u q hl hlu hq
  have hu := hl.trans_le hlu
  obtain ⟨n,hn⟩ := exists_nat_gt (u / (q-1))
  have hq1 : 0 < q-1 := by linarith
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have he (z : ℝ) (hz : 0 < z) :
      Real.log (n + n*z) - Real.log n = Real.log (1+z) := by
    rw [← Real.log_div (by positivity) hn'.ne', show ((n:ℝ)+n*z)/n = 1+z by field_simp]
  have hp := logList_positive hn' n
  refine ⟨_,hp, fun z hz => ?_, fun z hz => ?_⟩
  · exact (logList_bound hz hn' n).1.trans_eq (he z hz)
  · have hz' := hl.trans_le hz.1
    change Real.log (1+z) ≤ q * measureSum (logList n n) z
    rw [← he z hz']
    refine (logList_bound hz' hn' n).2.trans (mul_le_mul_of_nonneg_right ?_ (hp.measureSum_nonneg hz'))
    have hzn : z / n ≤ q-1 := (div_le_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hq1).mp hn,hz.2])
    linarith

end LogEuler.Plane.Rough.Pole
