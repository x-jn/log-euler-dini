/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.LayerSob
public import LogEuler.Rough.LayerBudget
import LogEuler.All.Slow

/-! The Sobolev and Dini budgets use a common threshold for all layer shapes. -/
@[expose] public section
noncomputable section
open Filter
namespace LogEuler.Plane.Rough

/-- Above the weighted Dini regime, the physical layer bounds imply a uniformly
small combined norm. The parameters and the dyadic depth factor are fixed
before the number of layers, the radii and the individual fields. -/
theorem layer_sum_small {a p C B ε : ℝ} {L : ℕ} {m : ℝ → ℝ}
    (ha : 0 ≤ a) (hu : a ≤ 1)
    (hm : (m = logPower p ∧ 0 < p) ∨ (m = doublePower p ∧ a < p))
    (hL : 0 < L) (hC : 1 ≤ C) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {A : ℝ} {r : ℕ → ℝ} {f : ℕ → Field},
      0 ≤ A → A ≤ B / ((N : ℝ) * m (2^N)) →
      (∀ j < N, ((2 : ℝ)^(L*N))⁻¹ ≤ r j ∧ r j ≤ 1) →
      (∀ j < N, Rapid (f j)) →
      (∀ j < N, ∀ x, C*r j < ‖x‖ → f j x = 0) →
      (∀ j < N, ∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ A*C/(r j)^i) →
      (∀ j < N, ∀ k < N, j ≠ k → ∀ x, f j x ≠ 0 → f k x = 0) →
      XBound a (∑ j ∈ Finset.range N, f j) ε := by
  have hc := zero_lt_one.trans_le hC
  have hslow : Higher.Slowly m := by
    rcases hm with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · exact Higher.log_slow hp
    · exact Higher.double_slow (ha.trans_lt hp)
  have hcost : 0 < 4*C^3*B := by positivity
  filter_upwards [layer_budget ha hu hm hL hcost hε, eventually_ge_atTop (1 : ℕ)] with N hN hN'
  intro A r f hA hA' hr hf hs hd ho
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_le_iff.mp hN')
  have hm' : 0 < m (2^N) := hslow.1 _ (by positivity)
  obtain ⟨hf', hsob, hb, hg⟩ := layer_sum hC
    (show 0 < ((2 : ℝ)^(L*N))⁻¹ by positivity) hA hr hf hs hd ho
  have hC' : C ≤ 4*C^3 := by
    calc
      C = C*1 := (mul_one _).symm
      _ ≤ C*C^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hC) hc.le
      _ ≤ 4*C^3 := by linarith only [show 0 ≤ C^3 by positivity]
  have hscale : 4*C^3*A ≤ (4*C^3*B) / ((N : ℝ) * m (2^N)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hA' (by positivity)
  have hab : A*C ≤ (4*C^3*B) / ((N : ℝ) * m (2^N)) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hC' hA).trans hscale
  refine hN _ hf' (fun x => (hb x).trans hab) (fun x => (hg x).trans ?_) (hsob.mono ?_)
  · rw [div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right hab (by positivity)
  · refine (mul_le_mul_of_nonneg_left hscale hn.le).trans_eq ?_
    field_simp

end LogEuler.Plane.Rough
