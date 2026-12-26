/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakCubicJoin
public import LogEuler.Rough.WeakWeight

/-! Absolute convergence of the Fourier cubic with either velocity symbol. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Rough.Weak

variable {m : ℝ → ℝ} {p : ℝ}

private theorem same_constant (hm : good m p) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Field, (R = P m ∨ R = Q m p) →
      Cubic.Estimate (Q m p) R p C := by
  obtain ⟨A,hA,hW⟩ := hm.weight
  obtain ⟨hq,hq',_,hQ,_⟩ := hW (Q m p) (Or.inr rfl)
  have hs (R : Field) (hr : R = P m ∨ R = Q m p) :
      ∃ C : ℝ, 0 < C ∧ Cubic.Estimate (Q m p) R p C := by
    obtain ⟨hw,hn,hb,hi,hj,hk⟩ := hW R hr
    exact Cubic.estimate hm.1 hA hq hq' hQ hw hn hb hi hj hk
  obtain ⟨C,hC,hP⟩ := hs (P m) (Or.inl rfl)
  obtain ⟨D,_,hD⟩ := hs (Q m p) (Or.inr rfl)
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  rintro _ (rfl|rfl)
  · exact hP.mono (le_max_left _ _)
  · exact hD.mono (le_max_right _ _)

/-- The extra Fourier bound on the second spectrum is needed only at
the Euler endpoint. The first spectrum uses its velocity energy near zero.
The same constant works for P and Q. -/
theorem cubic_bound (hm : good m p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : Field} {g h f : Spec} {b : ℝ},
      (R = P m ∨ R = Q m p) → L2 g → L2 h → L2 f → regular (Q m p) g →
      0 ≤ b → (p = 0 → ∀ k, ‖h k‖ ≤ b) →
      Integrable (Function.uncurry fun k l =>
        Vel (Q m p) g k * Vel R h l * ‖f (k-l)‖) (volume.prod volume) ∧
      (∫ k, ∫ l, Vel (Q m p) g k * Vel R h l * ‖f (k-l)‖) ≤
        C * (size g + √(∫ k, Vel (Q m p) g k ^ 2)) * (size h+b) * size f := by
  obtain ⟨C,hC,h⟩ := same_constant hm
  refine ⟨C,hC,?_⟩
  intro R g w f b hr hg hw hf hi hb hz
  have H := h R hr hg hw hf hi hb hz
  exact ⟨H.1, H.nested⟩

end LogEuler.Plane.Rough.Weak
