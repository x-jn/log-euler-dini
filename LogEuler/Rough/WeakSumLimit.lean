/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakSumScalar
public import LogEuler.Rough.WeakSumPair

/-! The approximation limit is taken after the band and the inputs are fixed. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Rough.Weak.ResolventSum

private theorem remove_error {a b M : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * M) : a ≤ b := by
  by_contra! hlt
  have hM : 0 < M := by linarith only [h 1 zero_lt_one, hlt]
  have h₁ := sub_pos.mpr hlt
  have h₂ := h ((a-b)/2/M) (by positivity)
  rw [div_mul_cancel₀ _ hM.ne'] at h₂
  linarith

theorem limit_bound {A g : Spec} {m : ℝ → ℝ} {p l u B X : ℝ}
    (hm : good m p) (hA : Strain A B) (hg : L2 g) (hl : 0 < l) (hb : band l u g)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : Field,
      Integrable (pair A g v) μ ∧ (‖∫ x, pair A g v x ∂μ‖ ≤ X) ∧
        ∀ k : Point, Plane.sq k ∈ Icc l u → |v k - Q m p k| ≤ ε * Q m p k) :
    ‖trilinear A (mul (Q m p) g) g - trilinear A g (mul (Q m p) g)‖ ≤ X := by
  have hw := hg.mul_band hb (Q_measurable hm) (fun _ hk => Q_le hm hl hk)
  obtain ⟨hI, he⟩ := pair_integral hA hg hb hw
  rw [← he]
  refine remove_error (M := 2 * (m (√u) / l + 1) *
    (∫ x : Pair, ‖form A g g x.1 x.2‖ ∂μ)) ?_
  intro ε hε
  obtain ⟨v,hi,hv,heps⟩ := h ε hε
  have hδ (k : Point) (hk : Plane.sq k ∈ Icc l u) :
      |Q m p k - v k| ≤ ε * (m (√u) / l + 1) := by
    rw [abs_sub_comm]
    exact (heps k hk).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Q_le hm hl hk)) hε.le)
  have hdiff := pair_error hA hg hb hI hi hδ
  have hineq := (norm_add_le _ _).trans (add_le_add hdiff hv)
  rw [sub_add_cancel] at hineq
  exact hineq.trans_eq (by ring)

end LogEuler.Plane.Rough.Weak.ResolventSum
