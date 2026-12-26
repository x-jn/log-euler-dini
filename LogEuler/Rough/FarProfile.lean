/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.SpeedMoment
public import LogEuler.Higher.Frequency
import LogEuler.Moments
import LogEuler.Zoom.DilationFourier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spatial derivatives of the higher velocity profiles away from the origin

A Gaussian times an arbitrary smooth function of temperate growth
belongs to the Schwartz class. The two angular Fourier transforms at
unit heat time therefore have all Schwartz seminorms finite. The exact
heat dilation converts these bounds into the single weight used by the
normalized velocity law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped SchwartzMap ContDiff
namespace LogEuler.Plane.Rough.Far

open Higher

private theorem sq_temperate : Function.HasTemperateGrowth sq := by
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth.pow 2).add
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth.pow 2)

private theorem gaussian_moment (m : ℕ) (k : Point) :
    (1 + ‖k‖)^m * exp (-sq k) ≤ exp 2 * (m.factorial : ℝ) := by
  have hr : ‖k‖ ^ 2 ≤ sq k := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
    rcases le_total |k.1| |k.2| with h | h
    · rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hd : (1 + ‖k‖) ≤ 2 + sq k := by nlinarith [sq_nonneg (‖k‖-1)]
  have hp := Real.pow_div_factorial_le_exp (2 + sq k) (by linarith [sq_nn k]) m
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc
    _ ≤ (exp (2 + sq k) * m.factorial) * exp (-sq k) :=
      mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) hd m).trans ((div_le_iff₀ hf).mp hp)) (exp_pos _).le
    _ = _ := by rw [mul_right_comm, ← exp_add, add_neg_cancel_right]

private theorem temperate_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by simp), fun n => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (n+1)

private theorem gaussian_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : Function.HasTemperateGrowth f) :
    ∃ g : Point → Point →L[ℝ] E, Function.HasTemperateGrowth g ∧
      fderiv ℝ (fun k => exp (-sq k) • f k) = fun k => exp (-sq k) • g k := by
  let Q := fun k => -sq k
  have hQ : Function.HasTemperateGrowth Q := sq_temperate.neg
  let B := StrongDual.smulRightL ℝ Point E
  refine ⟨_, (temperate_derivative hf).add
    (B.bilinear_hasTemperateGrowth (temperate_derivative hQ) hf), ?_⟩
  funext k
  have hk := (((hQ.1.differentiable (by simp) k).hasFDerivAt.exp).smul
    (hf.1.differentiable (by simp) k).hasFDerivAt).fderiv
  refine hk.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  change exp (Q k) • fderiv ℝ f k v + (exp (Q k) * fderiv ℝ Q k v) • f k =
    exp (Q k) • (fderiv ℝ f k v + (fderiv ℝ Q k v) • f k)
  rw [smul_add, mul_smul]

private theorem gaussian_decay (m j : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : Function.HasTemperateGrowth f) :
    ∃ C : ℝ, ∀ k : Point, (1 + ‖k‖)^m *
      ‖iteratedFDeriv ℝ j (fun y => exp (-sq y) • f y) k‖ ≤ C := by
  induction j generalizing E with
  | zero =>
    obtain ⟨d,C,hC,hd⟩ := hf.norm_iteratedFDeriv_le_uniform 0
    refine ⟨C * (exp 2 * ((m+d).factorial : ℝ)), fun k => ?_⟩
    have hh := hd 0 le_rfl k
    rw [norm_iteratedFDeriv_zero] at hh
    rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    calc
      _ ≤ (1+‖k‖)^m * (exp (-sq k) * (C * (1+‖k‖)^d)) := by gcongr
      _ = C * ((1+‖k‖)^(m+d) * exp (-sq k)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_moment _ _) hC
  | succ j ih =>
    obtain ⟨g,hg,he⟩ := gaussian_step hf
    simp_rw [← norm_iteratedFDeriv_fderiv, he]
    exact ih hg

private theorem gaussian_rapid {f : Field} (hf : Function.HasTemperateGrowth f) :
    Rapid (fun k => exp (-sq k) * f k) := by
  exact ⟨sq_temperate.1.neg.exp.mul hf.1, fun m j => gaussian_decay m j hf⟩

/-- The unit-time velocity profile, with its exact angular normalization,
is represented by a vector-valued Schwartz map on the product plane. -/
theorem unit_profile_schwartz (n : ℕ) :
    ∃ S : 𝓢(Point,Point), (⇑S) = Higher.profile n 1 := by
  let f : Field := fun k => exp (-sq k) * ((sq k)^n * (-k.2))
  let g : Field := fun k => exp (-sq k) * ((sq k)^n * k.1)
  have hf : Rapid f := gaussian_rapid
    ((sq_temperate.pow n).mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth.neg)
  have hg : Rapid g := gaussian_rapid
    ((sq_temperate.pow n).mul (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth)
  let A : Point →L[ℝ] Point := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
  let B : Point →L[ℝ] Point := (0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨((2*π)^2)⁻¹ • (hf.spectrum.postcompCLM A + hg.spectrum.postcompCLM B), ?_⟩
  funext z
  change ((2*π)^2)⁻¹ • (A (hf.spectrum z) + B (hg.spectrum z)) = _
  rw [hf.spectrum_apply, hg.spectrum_apply, Higher.profile]
  congr 1
  have hi := profile_integrable_freq n (h := 1) zero_lt_one z
  have he (k : Point) : dot z k = dot k z := by unfold dot; ring
  apply Prod.ext
  · change (transform f z).2 + 0 = _
    rw [add_zero, fst_integral hi]
    apply integral_congr_ae
    filter_upwards with k
    simp only [f, he, symbol, heatMultiplier, Prod.smul_fst, smul_eq_mul, neg_mul, one_mul]
    ring
  · change 0 + (transform g z).2 = _
    rw [zero_add, snd_integral hi]
    apply integral_congr_ae
    filter_upwards with k
    simp only [g, he, symbol, heatMultiplier, Prod.smul_snd, smul_eq_mul, neg_mul, one_mul]
    ring

/-- Frequency dilation contributes two powers from the Jacobian and
one from the rotated frequency vector. -/
theorem profile_dilation (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Higher.profile n h = fun z => ((√h)⁻¹)^3 • Higher.profile n 1 ((√h)⁻¹ • z) := by
  let L := (√h)⁻¹
  have hL : 0 < L := by unfold L; positivity
  have hunit : h * L^2 = 1 := by
    unfold L
    rw [inv_pow, sq_sqrt hh.le, mul_inv_cancel₀ hh.ne']
  funext z
  let F := fun k : Point => symbol n h k • (sin (dot k z) • (k.2,-k.1))
  let G := fun k : Point => symbol n 1 k • (sin (dot k (L • z)) • (k.2,-k.1))
  have he : (fun k => F (L • k)) = fun k => L • G k := by
    funext k
    have hs : sq (L • k) = L^2 * sq k := by
      simp only [sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, mul_add]
    have hm : symbol n h (L • k) = symbol n 1 k := by
      simp only [symbol, heatMultiplier, hs, neg_mul, ← mul_assoc, hunit, one_mul]
    have hd : dot (L • k) z = dot k (L • z) := by
      simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hr : ((L • k).2, -(L • k).1) = L • (k.2,-k.1) := by simp [Prod.smul_mk]
    unfold F G
    rw [hm,hd,hr,smul_comm (sin _),smul_comm (symbol _ _ _)]
  have hi : (∫ k, F k) = L^3 • ∫ k, G k := by
    have hi' := Zoom.int_scale hL F
    rw [he, integral_smul] at hi'
    rw [show L^3 = L^2 * L by ring, mul_smul, hi', smul_inv_smul₀ (by positivity)]
  change ((2*π)^2)⁻¹ • (∫ k, F k) = L^3 • (((2*π)^2)⁻¹ • ∫ k, G k)
  rw [hi, smul_comm]

private theorem derivative_dilation (L : ℝ) {f : Point → Point}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) (z : Point) :
    iteratedFDeriv ℝ j (fun y => L^3 • f (L • y)) z =
      (L^3 * L^j) • iteratedFDeriv ℝ j f (L • z) := by
  let A := L • (1 : Point →L[ℝ] Point)
  change iteratedFDeriv ℝ j (L^3 • (f ∘ A)) z = _
  have hcomp : ContDiff ℝ ∞ (f ∘ A) := hf.comp A.contDiff
  have hj : (j : ℕ∞ω) ≤ ∞ := by simp
  rw [iteratedFDeriv_const_smul_apply (hcomp.of_le hj).contDiffAt,
    A.iteratedFDeriv_comp_right hf z hj, mul_smul]
  congr 1
  apply ContinuousMultilinearMap.ext
  intro v
  change iteratedFDeriv ℝ j f (L • z) (fun i => L • v i) =
    (L^j) • (iteratedFDeriv ℝ j f (L • z) v)
  simpa using (iteratedFDeriv ℝ j f (L • z)).map_smul_univ (fun _ => L) v

private theorem dilation_factor {h : ℝ} (hh : 0 < h) (j : ℕ) {z : Point} (hz : 1 ≤ ‖z‖) :
    (((√h)⁻¹)^3 * ((√h)⁻¹)^j) * ((h+2)*√h) ≤
      3 * (1 + ‖(√h)⁻¹ • z‖)^(j+2) := by
  let L := (√h)⁻¹
  have hL : 0 < L := by unfold L; positivity
  have hLz : L ≤ 1 + ‖L • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    exact (le_mul_of_one_le_right hL.le hz).trans (le_add_of_nonneg_left zero_le_one)
  have ht : 1 ≤ 1 + ‖L • z‖ := le_add_of_nonneg_right (norm_nonneg _)
  calc
    _ = L^j + 2 * L^(j+2) := by
      rw [pow_add, show h + 2 = (√h)^2 + 2 by rw [sq_sqrt hh.le]]
      unfold L
      field_simp
    _ ≤ (1 + ‖L • z‖)^(j+2) + 2 * (1 + ‖L • z‖)^(j+2) := by
      exact add_le_add ((pow_le_pow_left₀ hL.le hLz j).trans
        (pow_le_pow_right₀ ht (by omega)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLz _) (by norm_num))
    _ = _ := by change _ = 3 * (1 + ‖L • z‖)^(j+2); ring

/-- On the complement of the open unit ball every spatial derivative
is dominated by the same integrable heat weight. The constant depends
only on the profile index and derivative order. -/
theorem profile_bound (n j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
      ContDiff ℝ ∞ (Higher.profile n h) ∧ ∀ z : Point, 1 ≤ ‖z‖ →
        ‖iteratedFDeriv ℝ j (Higher.profile n h) z‖ ≤ C * Zoom.speedWeight h := by
  obtain ⟨S,hS⟩ := unit_profile_schwartz n
  have hSm : ContDiff ℝ ∞ (⇑S) := S.smooth ⊤
  obtain ⟨M,hM⟩ : ∃ M : ℝ, ∀ z : Point,
      (1+‖z‖)^(j+2) * ‖iteratedFDeriv ℝ j S z‖ ≤ M :=
    ⟨_, fun z => SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (j+2,j)) le_rfl le_rfl S z⟩
  refine ⟨3 * (|M| + 1), by positivity, fun h hh => ?_⟩
  rw [profile_dilation n hh, ← hS]
  refine ⟨(hSm.comp ((√h)⁻¹ • (1 : Point →L[ℝ] Point)).contDiff).const_smul _, ?_⟩
  intro z hz
  rw [derivative_dilation _ hSm, norm_smul, Real.norm_of_nonneg (by positivity),
    Zoom.speedWeight, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_right_comm]
  calc
    _ ≤ 3 * (1 + ‖(√h)⁻¹ • z‖)^(j+2) * ‖iteratedFDeriv ℝ j S ((√h)⁻¹ • z)‖ :=
      mul_le_mul_of_nonneg_right (dilation_factor hh j hz) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hM _).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (by norm_num)

end LogEuler.Plane.Rough.Far
