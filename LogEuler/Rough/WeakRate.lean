/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakEquation
public import LogEuler.Rough.WeakDiagonal
public import LogEuler.Rough.WeakSum
public import LogEuler.Rough.WeakExtra

/-! Strain controls the exact nonlinear energy rate on the whole plane. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Weak

namespace Pairing

variable {m : ℝ → ℝ} {p : ℝ} {g h d : Spec}

private theorem rate_algebra {a b c : ℂ} {A B C : ℝ}
    (ha : 2 * |a.re| ≤ A) (hb : 2 * |b.re| ≤ B) (hc : ‖c‖ ≤ C) :
    |2 * ((fac:ℂ) * (a-b-c)).re| ≤ fac * (A+B+2*C) := by
  have hf : 0 ≤ fac := by unfold fac; positivity
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, abs_mul, abs_of_nonneg hf,
    abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hf
  have he := (abs_sub (a.re-b.re) c.re).trans
    (add_le_add (abs_sub _ _) ((Complex.abs_re_le_norm _).trans hc))
  linarith only [ha,hb,he]

private theorem extra_diagonal
    (hi : Integrable (Function.uncurry (form (mul (P m) d) d (mul (Q m p) d)))
      (volume.prod volume))
    (hj : Integrable (Function.uncurry (form (mul (Q m p) d) d (mul (Q m p) d)))
      (volume.prod volume)) :
    Integrable (Function.uncurry (form (mul (extra p) d) d (mul (Q m p) d)))
      (volume.prod volume) := by
  refine (hj.sub hi).congr (ae_of_all _ ?_)
  rintro ⟨k,l⟩
  simp only [Pi.sub_apply, Function.uncurry, form, mul, Q, Complex.ofReal_add]
  ring

/-- The constants are uniform in the difference and in the Euler low-mode
bounds. Those bounds are needed only to justify the absolute integrals. -/
theorem rate_bound (hm : good m p) {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {g h d : Spec} {a b e : ℝ},
      h+d = g → L2 g → L2 h → L2 d → Hermitian d → finite (Q m p) d →
      regular (Q m p) d → 0 ≤ a → 0 ≤ b → 0 ≤ e →
      (p = 0 → ∀ k, ‖g k‖ ≤ a) → (p = 0 → ∀ k, ‖h k‖ ≤ b) →
      (p = 0 → ∀ k, ‖d k‖ ≤ e) → Strain (mul (P m) h) B →
      Integrable (fun k => (‖k‖ * ‖h k‖)^2) →
      √(∫ k, (‖k‖ * ‖h k‖)^2) ≤ H →
      |2 * (∫ k, work m p g h d k).re| ≤ (C + D * size d) * energy (Q m p) d := by
  obtain ⟨A,hA,ha⟩ := hm.band_strain
  obtain ⟨E,hE,he⟩ := extra_strain hm
  obtain ⟨F,hF,hf⟩ := extra_trilinear hm
  obtain ⟨_,_,hb⟩ := bound hm
  have hp : 0 ≤ fac := by unfold fac; positivity
  refine ⟨fac * (A*B+2*F*H), fac * A * E, by positivity, by positivity, ?_⟩
  intro g h d a b e heq hg hh hd hdH hfin hreg hna hnb hne hga hhb hde hS hint hspec
  subst g
  have hi := (hb (Or.inl rfl) hd hg hg hreg hna hga).1
  have hj := (hb (Or.inl rfl) hd hh hh hreg hnb hhb).1
  have hx := (hb (Or.inl rfl) hd hh hd hreg hnb hhb).1
  have hy := (hb (Or.inr rfl) hd hd hg hreg hne hde).1
  have hz := extra_diagonal (hb (Or.inl rfl) hd hd hd hreg hne hde).1
    (hb (Or.inr rfl) hd hd hd hreg hne hde).1
  obtain ⟨hij,herr⟩ := hf d h hfin hd hh hint
  rw [cancel hdH hi hj hx hy hz hij]
  have hx' := diagonal_of_windows (Q_nonneg hm) hA hS hd hfin hx (fun f l u => ha _ _ f l u hS)
  have hz' := diagonal_of_windows (Q_nonneg hm) hA (he d hd hdH) hd hfin hz (fun f l u => ha _ _ f l u (he d hd hdH))
  have hw : 0 ≤ energy (Q m p) d :=
    integral_nonneg fun k => mul_nonneg (Q_nonneg hm k) (sq_nonneg _)
  have herr' := herr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hspec hF) hw)
  exact (rate_algebra hx' hz' herr').trans_eq (by ring)

end Pairing

end LogEuler.Plane.Rough.Weak
