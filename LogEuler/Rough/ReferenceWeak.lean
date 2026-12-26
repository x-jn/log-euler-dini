/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ReferenceWeakClass
public import LogEuler.Rough.ReferenceWeakFlux
public import LogEuler.Rough.TestBounded

/-! Every reference solution satisfies the angular-frequency weak equation. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Real Weak
open scoped ComplexConjugate
namespace Reference

variable {p S a : ℝ} {m : ℝ → ℝ} {f : Field} {θ : History} {u : Wind}

private def cosTest (k : Point) : Field := fun x => cos (probe k x)
private def sinTest (k : Point) : Field := fun x => -sin (probe k x)

private theorem cosTest_deriv (k x : Point) :
    fderiv ℝ (cosTest k) x = -sin (probe k x) • probe k :=
  (probe k).hasFDerivAt.cos.fderiv

private theorem sinTest_deriv (k x : Point) :
    fderiv ℝ (sinTest k) x = -(cos (probe k x) • probe k) :=
  (probe k).hasFDerivAt.sin.neg.fderiv

private theorem cosTest_bound (k : Point) :
    ∃ B : ℝ, ∀ x, |cosTest k x| ≤ B ∧ ‖fderiv ℝ (cosTest k) x‖ ≤ B := by
  refine ⟨max 1 ‖probe k‖, fun x => ⟨(abs_cos_le_one _).trans (le_max_left _ _), ?_⟩⟩
  rw [cosTest_deriv, norm_smul, norm_neg, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)).trans (le_max_right _ _)

private theorem sinTest_bound (k : Point) :
    ∃ B : ℝ, ∀ x, |sinTest k x| ≤ B ∧ ‖fderiv ℝ (sinTest k) x‖ ≤ B := by
  refine ⟨max 1 ‖probe k‖, fun x => ⟨?_, ?_⟩⟩
  · rw [sinTest, abs_neg]
    exact (abs_sin_le_one _).trans (le_max_left _ _)
  · rw [sinTest_deriv, norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans (le_max_right _ _)

private theorem test_flux (θ : History) (u : Wind) (k : Point) (s : ℝ) (x : Point) :
    -Complex.I * phase k x * (θ s x : ℂ) * (probe k (u s x) : ℂ) =
      (flux θ u (cosTest k) s x : ℂ) + (flux θ u (sinTest k) s x : ℂ) * Complex.I := by
  have h₁ (r : ℝ) : (r • probe k) (u s x) = r * dot k (u s x) := rfl
  have h₂ (r : ℝ) : (-(r • probe k)) (u s x) = -(r * dot k (u s x)) := rfl
  simp only [flux, cosTest_deriv, sinTest_deriv, h₁, h₂, probe_apply]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      phase, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg] <;>
    ring

private theorem spec_test (f : Field) (k : Point) :
    spec f k = ((∫ x, f x * cosTest k x : ℝ) : ℂ) +
      ((∫ x, f x * sinTest k x : ℝ) : ℂ) * Complex.I := by
  simp only [spec, transform, sinTest, cosTest, probe_apply, mul_neg]

/-- The time identity is valid at every frequency and on the closed slab. -/
theorem mode_dynamics
    (hp : 0 ≤ p) (hm : m = logPower p ∨ m = doublePower p)
    (h : Solves m a f S θ u) (k : Point) :
    ContinuousOn (fun t => rhs m (spec (θ t)) k) (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, spec (θ t) k = spec f k +
        ∫ s in (0:ℝ)..t, rhs m (spec (θ s)) k := by
  obtain ⟨hi,hc,hs⟩ := h.bounded_test (φ := cosTest k)
    (by unfold cosTest; fun_prop) (cosTest_bound k)
  obtain ⟨hi',hc',hs'⟩ := h.bounded_test (φ := sinTest k)
    (by unfold sinTest; fun_prop) (sinTest_bound k)
  let C := fun s => ∫ x, flux θ u (cosTest k) s x
  let D := fun s => ∫ x, flux θ u (sinTest k) s x
  have he (s : ℝ) (ht : s ∈ Icc 0 S) :
      rhs m (spec (θ s)) k = (C s : ℂ) + (D s : ℂ) * Complex.I := by
    have hv := h.2.2.2.2.1 s ht
    obtain ⟨b,hb⟩ := h.2.2.1.1 s ht
    rw [(rhs_flux ⟨p,hp,hm⟩ hb hv k).2]
    simp_rw [test_flux]
    rw [integral_add (hi s ht).ofReal ((hi' s ht).ofReal.mul_const _),
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  have hC : ContinuousOn (fun s => (C s : ℂ)) (Icc 0 S) :=
    Complex.continuous_ofReal.comp_continuousOn hc
  have hD : ContinuousOn (fun s => (D s : ℂ) * Complex.I) (Icc 0 S) :=
    (Complex.continuous_ofReal.comp_continuousOn hc').mul continuousOn_const
  refine ⟨(hC.add hD).congr he, ?_⟩
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  rw [spec_test, ← h.2.1, spec_test, hs t ht, hs' t ht]
  simp only [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  rw [setIntegral_congr_fun measurableSet_Icc (fun s hs => he s (hsub hs)),
    integral_add (hC.mono hsub).integrableOn_Icc (hD.mono hsub).integrableOn_Icc,
    integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  unfold C D
  push_cast
  ring

end Reference

/-- A reference solution is a Fourier weak solution for the exact multiplier,
including Euler at exponent zero. -/
theorem reference_solution {p S a : ℝ} {m : ℝ → ℝ} {f : Field} {θ : History} {u : Wind}
    (hp : 0 ≤ p) (hm : m = logPower p ∨ m = doublePower p) (h : Solves m a f S θ u) :
    Weak.Solution m p S f (fun t => Weak.spec (θ t)) := by
  refine ⟨h.1, Reference.reference_class p h.2.2.1, ?_, Eventually.of_forall ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨b,hb⟩ := h.2.2.1.1 t ht
    exact Eventually.of_forall fun k =>
      (Reference.rhs_flux ⟨p,hp,hm⟩ hb (h.2.2.2.2.1 t ht) k).1
  · intro k
    obtain ⟨hc,he⟩ := Reference.mode_dynamics hp hm h k
    exact ⟨hc.integrableOn_Icc, he⟩

end LogEuler.Plane.Rough
