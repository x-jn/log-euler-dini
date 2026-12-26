/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PullEstimate

/-! Uniform L¹ Cauchy estimates along trajectories. The differentials
of the velocities are evaluated at their respective forward positions. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Real Saddle

variable {m : ℝ → ℝ} {T L M : ℝ} {f : ℕ → Field} {θ : ℕ → History}
  {u : ℕ → Wind} {Φ : ℕ → Flow}

def AlongDuCauchy (T : ℝ) (u : ℕ → Wind) (Φ : ℕ → Flow) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T, ∀ x,
    ‖fderiv ℝ (u n t) (Φ n 0 x t) - fderiv ℝ (u j t) (Φ j 0 x t)‖ ≤ ε

/-- A uniform L¹ Cauchy statement at all three orders. The assumptions
on the two pulled-back coefficients are separate from the initial-data
assumption. No spatial derivative of the flow enters the bound. -/
theorem pull_cauchy (hm : SymbolBound m)
    (h : ∀ n, Closed m (f n) T (θ n) (u n)) (hΦ : ∀ n, Tracks (u n) T (Φ n))
    (hL : 0 ≤ L) (hl : ∀ n, ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (u n s) x‖ ≤ L)
    (hs : ∀ n, ∀ s ∈ Icc 0 T, SobBound (θ n s) M)
    (h₀ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, SobBound (f n-f j) ε)
    (hd : AlongDuCauchy T u Φ)
    (he : UniL1Cauchy (Icc 0 T) (fun n => pullForce (θ n) (u n) (Φ n))) :
    ∀ i : ℕ, i ≤ 2 → UniL1Cauchy (Icc 0 T) (fun n => pullJet i (θ n) (Φ n)) := by
  intro i hi ε hε
  have hT := (h 0).1
  have hM := (hs 0 0 ⟨le_rfl,hT.le⟩).nonneg
  let C := exp (2*L*T) * (1 + T*(2*M+1))
  have hp : 0 < C := by unfold C; positivity
  let δ := ε / C
  have hδ : 0 < δ := div_pos hε hp
  obtain ⟨N,hN⟩ := h₀ δ hδ
  obtain ⟨P,hP⟩ := hd δ hδ
  obtain ⟨Q,hQ⟩ := he δ hδ
  refine ⟨max N (max P Q), ?_⟩
  intro n hn j hj t ht
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hn
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  obtain ⟨hj₁,hj⟩ := max_le_iff.mp hj
  obtain ⟨hj₂,hj₃⟩ := max_le_iff.mp hj
  have hb := pull_estimate hm hm (h n) (h j) (hΦ n) (hΦ j)
    hL hδ.le (hl n) (hs j) (hN n hn₁ j hj₁) (hP n hn₂ j hj₂) (hQ n hn₃ j hj₃) hi ht
  refine hb.2.trans_eq ?_
  calc
    _ = C*δ := by unfold C; ring
    _ = ε := mul_div_cancel₀ ε hp.ne'

theorem pull_gradient_cauchy
    (hc : UniL1Cauchy (Icc 0 T) (fun n => pullJet 1 (θ n) (Φ n))) :
    UniL1Cauchy (Icc 0 T)
      (fun n t x => fderiv ℝ (θ n t) (Φ n 0 x t)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  refine ⟨N, fun n hn j hj t ht => ?_⟩
  simpa only [pullJet,grad_diff_norm] using hN n hn j hj t ht

end LogEuler.Plane.Rough
