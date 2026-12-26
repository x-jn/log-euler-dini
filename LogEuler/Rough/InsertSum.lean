/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertBand
public import LogEuler.Rough.InsertScale
public import LogEuler.Rough.InsertWind
import Mathlib.Analysis.Calculus.FDeriv.Add
import LogEuler.Differentiation
import LogEuler.Moments

/-! Uniform estimates on a separated block of annular velocities. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {N l : ℕ} {D C ε : ℝ}

private def MatrixBound (T : Point →L[ℝ] Point) (q e : ℝ) : Prop :=
  ‖T‖ ≤ q + e ∧ -e ≤ (T (0,1)).2 ∧ (T (1,0)).1 ≤ e

private theorem matrix_small {T : Point →L[ℝ] Point} {q e : ℝ}
    (hq : 0 ≤ q) (hT : ‖T‖ ≤ e) : MatrixBound T q e := by
  have hy : ‖(T (0,1)).2‖ ≤ e :=
    (norm_snd_le _).trans (by simpa [Prod.norm_def] using T.le_of_opNorm_le hT (0,1))
  have hx : ‖(T (1,0)).1‖ ≤ e :=
    (norm_fst_le _).trans (by simpa [Prod.norm_def] using T.le_of_opNorm_le hT (1,0))
  rw [Real.norm_eq_abs] at hx hy
  exact ⟨hT.trans (le_add_of_nonneg_left hq), (abs_le.mp hy).1, (abs_le.mp hx).2⟩

/-- For the maximum norm the diagonal part costs precisely the positive strain. -/
private theorem matrix_diag {T : Point →L[ℝ] Point} {q : ℝ} (hq : 0 ≤ q)
    (hT : T (1,0) = (-q,0) ∧ T (0,1) = (0,q)) : MatrixBound T q 0 := by
  refine ⟨?_, by simpa [hT.2] using hq, by simpa [hT.1] using hq⟩
  rw [add_zero]
  refine T.opNorm_le_bound hq (fun x => ?_)
  have he : T x = (x.1 * (-q), x.2 * q) := by
    calc
      T x = T (x.1 • ((1,0):Point) + x.2 • ((0,1):Point)) := by
        congr 1
        ext <;> simp
      _ = _ := by rw [map_add, map_smul, map_smul, hT.1, hT.2]; ext <;> simp
  rw [he, Prod.norm_def, mul_comm q]
  simp only [norm_mul, norm_neg, Real.norm_of_nonneg hq]
  exact max_le (mul_le_mul_of_nonneg_right (norm_fst_le x) hq)
    (mul_le_mul_of_nonneg_right (norm_snd_le x) hq)

private theorem matrix_add {T U : Point →L[ℝ] Point} {q r e d : ℝ}
    (hT : MatrixBound T q e) (hU : MatrixBound U r d) :
    MatrixBound (T+U) (q+r) (e+d) := by
  obtain ⟨h₁,h₂,h₃⟩ := hT
  obtain ⟨h₄,h₅,h₆⟩ := hU
  refine ⟨(norm_add_le _ _).trans (by linarith only [h₁,h₄]), ?_, ?_⟩
  · change -(e+d) ≤ (T (0,1)).2 + (U (0,1)).2
    linarith only [h₂,h₅]
  · exact add_le_add h₃ h₆

private theorem matrix_sum {T : ℕ → Point →L[ℝ] Point} {q e : ℕ → ℝ}
    (h : ∀ j < N, MatrixBound (T j) (q j) (e j)) :
    MatrixBound (∑ j ∈ Finset.range N, T j) (∑ j ∈ Finset.range N, q j)
      (∑ j ∈ Finset.range N, e j) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact matrix_small le_rfl (by simp)
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact matrix_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self _))

private theorem exceptional_index (N : ℕ) (hD : 1 ≤ D) (hgap : D^2 < (2:ℝ)^l) (x : Point) :
    ∃ k : ℕ, ∀ j, j ≠ k → ¬ ringAt D (scale l N j) x := by
  by_cases h : ∃ k, ringAt D (scale l N k) x
  · obtain ⟨k,hk⟩ := h
    exact ⟨k, fun j hj hy =>
      Set.disjoint_left.mp (ringAt_disjoint (N := N) hD hgap hj) hy hk⟩
  exact ⟨0, fun j _ hy => h ⟨j,hy⟩⟩

private theorem sum_error (he : 0 < ε) (hn : 0 < (N:ℝ))
    (hC : C * (N:ℝ)⁻¹ ≤ ε/2) (k : ℕ) :
    (∑ j ∈ Finset.range N, (ε/2 * (N:ℝ)⁻¹ + if j = k then C * (N:ℝ)⁻¹ else 0)) ≤ ε := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_ite_eq']
  have hh : (N:ℝ) * (ε/2 * (N:ℝ)⁻¹) = ε/2 := by field_simp
  split <;> linarith only [hh,he,hC]

/-- At most one transition annulus contributes its full C/N error. The other
annuli give either a nonnegative central strain or zero, up to ε/(2N). -/
theorem Enhanced.sum_band (hm : Enhanced m) {R A ε : ℝ} (hR : 1 ≤ R) (hA : 0 < A)
    (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {f : ℕ → Field} {v : ℕ → VectorField},
      (∀ j < N, Rapid (f j)) → (∀ j < N, OddOdd (f j)) →
      (∀ j < N, Ring R (scale l N j) (f j)) → (∀ j < N, Velocity m (f j) (v j)) →
      (∀ j < N, Jets 2 (scale l N j) (cost m (A*(N:ℝ)⁻¹) (scale l N j)) (f j)) →
      (∀ j < N, 0 ≤ center (v j)) →
      let W := ∑ j ∈ Finset.range N, v j
      OneBound W (center W + ε) ∧ (∀ x, -ε ≤ (fderiv ℝ W x (0,1)).2) ∧
        (∀ x, (fderiv ℝ W x (1,0)).1 ≤ ε) := by
  obtain ⟨D,hD,C,_,hs⟩ := hm.single_band hR hA (half_pos he)
  obtain ⟨L,hL⟩ := eventually_atTop.mp hs
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually (eventually_gt_atTop (D^2))]
    with l hl hgap
  filter_upwards [eventually_gt_atTop (0:ℕ), (scale_tendsto hl).eventually (eventually_ge_atTop L),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (C / (ε/2)))]
    with N hN hN' hc
  intro f v hf ho hr hv hj hp
  let W := ∑ j ∈ Finset.range N, v j
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hC : C * (N:ℝ)⁻¹ ≤ ε/2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hn, mul_comm]
    exact (div_le_iff₀ (half_pos he)).mp hc
  have hsmooth (j : ℕ) (h : j < N) : ContDiff ℝ ∞ (v j) :=
    (hv j h).smooth_of_bound hm.symb (hf j h).moments
  have hW : center W = ∑ j ∈ Finset.range N, center (v j) := center_sum hsmooth
  have hW' : 0 ≤ center W := by
    rw [hW]
    exact Finset.sum_nonneg fun j h => hp j (Finset.mem_range.mp h)
  have hall (j : ℕ) (h : j < N) :=
    hL (scale l N j) (hN'.trans (scale_mono l N (Nat.zero_le j)))
      (w := (N:ℝ)⁻¹) (by positivity) (hf j h) (hr j h) (hv j h) (hj j h)
  have hmatrix (x : Point) : MatrixBound (fderiv ℝ W x) (center W) ε := by
    obtain ⟨k,hk⟩ := exceptional_index N (hR.trans hD.le) hgap x
    let e (j : ℕ) := ε/2 * (N:ℝ)⁻¹ + if j = k then C * (N:ℝ)⁻¹ else 0
    have hsum : (∑ j ∈ Finset.range N, e j) ≤ ε := sum_error he hn hC k
    have hpoint (j : ℕ) (h : j < N) :
        MatrixBound (fderiv ℝ (v j) x) (center (v j)) (e j) := by
      obtain ⟨_,hglobal,hin,hout⟩ := hall j h
      by_cases h' : j = k
      · apply matrix_small (hp j h)
        simp only [e, ite_eq_left h']
        exact (hglobal x).trans (le_add_of_nonneg_left (by positivity))
      simp only [e, ite_eq_right h', add_zero]
      by_cases hi : scale l N j * ‖x‖ ≤ D⁻¹
      · have hdiag := matrix_diag (hp j h)
          ((hv j h).central_of_odd (ho j h) hm.symb (hf j h) rfl)
        simpa only [sub_add_cancel, zero_add, add_zero] using
          matrix_add (matrix_small (q := 0) le_rfl (hin x hi)) hdiag
      have hout' : D ≤ scale l N j * ‖x‖ :=
        le_of_not_gt (fun hlt => hk j h' ⟨(lt_of_not_ge hi).le, hlt.le⟩)
      exact matrix_small (hp j h) (hout x hout')
    have hdiff : fderiv ℝ W x = ∑ j ∈ Finset.range N, fderiv ℝ (v j) x :=
      fderiv_sum (fun j h => (hsmooth j (Finset.mem_range.mp h)).differentiable (by simp) x)
    rw [hdiff,hW]
    obtain ⟨h₁,h₂,h₃⟩ := matrix_sum (T := fun j => fderiv ℝ (v j) x)
      (q := fun j => center (v j)) (e := e) hpoint
    exact ⟨h₁.trans (add_le_add le_rfl hsum), (neg_le_neg hsum).trans h₂, h₃.trans hsum⟩
  refine ⟨⟨?_, fun x => (hmatrix x).1⟩, fun x => (hmatrix x).2.1, fun x => (hmatrix x).2.2⟩
  intro x
  change ‖W x‖ ≤ center W + ε
  rw [show W x = ∑ j ∈ Finset.range N, v j x by simp only [W, Finset.sum_apply]]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun j h => (hall j (Finset.mem_range.mp h)).1 x)).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hh : (N:ℝ) * (ε/2 * (N:ℝ)⁻¹) = ε/2 := by field_simp
  linarith only [hh,he,hW']

end LogEuler.Plane.Rough.Insert
