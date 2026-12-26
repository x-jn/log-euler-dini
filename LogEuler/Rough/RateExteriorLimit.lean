/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Problem
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Smooth convergence away from an exceptional region. The derivative order
is fixed before discarding a finite number of indices. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Exterior

variable {δ : ℕ → ℝ}
  {E : Type} [NormedAddCommGroup E]

/-- No boundedness requirement on the first finitely many increments. -/
theorem cauchy {ι : Type} {S : Set ι} {F : ℕ → ι → E} (hd : Summable δ)
    (h : ∀ᶠ n in atTop, ∀ x ∈ S, ‖(F (n+1) - F n) x‖ ≤ δ n) :
    UniformCauchySeqOn F atTop S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine Metric.uniformCauchySeqOn_iff.2 ?_
  intro ε hε
  obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.1 hd.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨max N K,?_⟩
  intro m hm n hn x hx
  have hal (i j : ℕ) (hi : max N K ≤ i) (hj : max N K ≤ j) (hij : i ≤ j) :
      dist (F i x) (F j x) < ε := by
    have he := hK j ((le_max_right _ _).trans hj) i ((le_max_right _ _).trans hi)
    rw [Real.dist_eq] at he
    refine (dist_le_Ico_sum_dist (fun k => F k x) hij).trans_lt ?_
    calc
      _ ≤ ∑ k ∈ Finset.Ico i j, δ k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [dist_comm,dist_eq_norm]
        exact hN k ((le_max_left _ _).trans (hi.trans (Finset.mem_Ico.mp hk).1)) x hx
      _ < ε := by rw [Finset.sum_Ico_eq_sub δ hij]; exact (le_abs_self _).trans_lt he
  rcases le_total m n with he|he
  · exact hal _ _ hm hn he
  · rw [dist_comm]; exact hal _ _ hn hm he

variable [NormedSpace ℝ E] [CompleteSpace E] {S : Set Point} {F : ℕ → Point → E} {G : Point → E}

private theorem finite (k : ℕ) (hs : IsOpen S) (hd : Summable δ)
    (hf : ∀ n, ContDiff ℝ ∞ (F n))
    (he : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (F (n+1) - F n) x‖ ≤ δ n)
    (hl : ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    ∀ x ∈ S, ContDiffAt ℝ k G x := by
  induction k generalizing E with
  | zero =>
    have h : UniformCauchySeqOn F atTop S := by
      apply cauchy hd
      simpa only [norm_iteratedFDeriv_zero] using he 0
    have hc := (h.tendstoUniformlyOn_of_tendsto hl).continuousOn
      (Eventually.of_forall (fun n => (hf n).continuous.continuousOn)).frequently
    intro x hx
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨S,hs.mem_nhds hx,hc⟩
  | succ k ih =>
    let D := fun n => fderiv ℝ (F n)
    have hD (n : ℕ) : ContDiff ℝ ∞ (D n) := (hf n).fderiv_right (by simp)
    have hD' (j : ℕ) : ∀ᶠ n in atTop, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ j (D (n+1) - D n) x‖ ≤ δ n := by
      filter_upwards [he (j+1)] with n hn
      intro x hx
      have hsub : D (n+1) - D n = fderiv ℝ (F (n+1) - F n) :=
        funext fun y => (fderiv_sub ((hf (n+1)).differentiable (by simp) y)
          ((hf n).differentiable (by simp) y)).symm
      rw [hsub,norm_iteratedFDeriv_fderiv]
      exact hn x hx
    have h : UniformCauchySeqOn D atTop S := by
      apply cauchy hd
      simpa only [norm_iteratedFDeriv_zero] using hD' 0
    let H := fun x => atTop.limUnder fun n => D n x
    have hH (x) (hx : x ∈ S) : Tendsto (fun n => D n x) atTop (𝓝 (H x)) :=
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.cauchySeq hx))
    have hdiff (x) (hx : x ∈ S) : HasFDerivAt G (H x) x :=
      hasFDerivAt_of_tendstoUniformlyOn hs (h.tendstoUniformlyOn_of_tendsto hH)
        (fun n y _ => ((hf n).differentiable (by simp) y).hasFDerivAt) hl hx
    intro x hx
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨H,⟨S,hs.mem_nhds hx,hdiff⟩,ih hD hD' hH x hx⟩

/-- On any positive-radius exterior, summable tails of the derivatives of
each fixed order force smoothness of the prescribed pointwise limit. -/
theorem smooth (hd : Summable δ) (hf : ∀ n, ContDiff ℝ ∞ (F n))
    (he : ∀ n : ℕ, ∀ j ≤ n, ∀ x : Point, ((n:ℝ)+1)⁻¹ ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (F (n+1) - F n) x‖ ≤ δ n)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    ∀ x : Point, x ≠ 0 → ContDiffAt ℝ ∞ G x := by
  intro x hx
  let r := ‖x‖/2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hx)
  let S := {y : Point | r < ‖y‖}
  have hs : IsOpen S := isOpen_lt continuous_const continuous_norm
  have hx' : x ∈ S := half_lt_self (norm_pos_iff.mpr hx)
  have hrad : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine contDiffAt_infty.2 fun k => finite k hs hd hf ?_ (fun y _ => hl y) x hx'
  intro j
  filter_upwards [eventually_ge_atTop j,hrad.eventually_lt_const hr] with n hn hr'
  intro y hy
  exact he n j hn y (hr'.le.trans (le_of_lt hy))

end LogEuler.Plane.Rough.Exterior
