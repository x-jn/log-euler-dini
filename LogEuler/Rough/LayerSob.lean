/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Sob

/-!
# Sobolev estimates for finite layers

The plane carries the maximum norm. An enclosing square of radius C r has
area 4 (C r)², cancelling the largest permitted derivative loss r⁻².
For uniform bounds on sums we only ask that two different scalar values
cannot both be nonzero at the same point.
-/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

/-- A compact layer at any radius up to one has a radius-independent bound. -/
theorem layer_sob {C r A : ℝ} {f : Field}
    (hC : 1 ≤ C) (hr : 0 < r) (hr1 : r ≤ 1) (hA : 0 ≤ A)
    (hf : Rapid f) (hs : ∀ x, C*r < ‖x‖ → f x = 0)
    (hd : ∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ A*C/r^i) :
    SobBound f (4*C^3*A) := by
  intro i hi
  have hc := zero_lt_one.trans_le hC
  let R := C*r
  have hR : 0 < R := mul_pos hc hr
  let D := Icc (-R) R ×ˢ Icc (-R) R
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hz (x : Point) (hx : x ∉ D) : iteratedFDeriv ℝ i f x = 0 := by
    have ho : C*r < ‖x‖ := by
      by_contra! h
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
      exact hx ⟨abs_le.mp h.1, abs_le.mp h.2⟩
    have he : f =ᶠ[𝓝 x] (0 : Field) :=
      (continuousAt_const.eventually_lt continuous_norm.continuousAt ho).mono
        (fun y hy => hs y hy)
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero]
    rfl
  have hK : HasCompactSupport (iteratedFDeriv ℝ i f) := by
    refine HasCompactSupport.of_support_subset_isCompact hD ?_
    intro x hx
    exact by_contra fun ho => hx (hz x ho)
  have hI : Integrable (iteratedFDeriv ℝ i f) :=
    (hf.1.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport hK
  refine ⟨hI, ?_⟩
  have hb : IntegrableOn (fun _ : Point => A*C/r^2) D := integrableOn_const hD.measure_ne_top
  have he (x : Point) (hx : x ∉ D) : ‖iteratedFDeriv ℝ i f x‖ = 0 := by
    rw [hz x hx, norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (setIntegral_mono_on hI.norm.integrableOn hb hD.measurableSet (fun x _ =>
    (hd i hi x).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_of_le_one hr.le hr1 hi)))).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ R - -R)]
  dsimp [R]
  field_simp
  ring

/-- The Sobolev estimate for a sum does not need the layers to be disjoint. -/
theorem layer_sum_sob {N : ℕ} {f : ℕ → Field} {B : ℝ}
    (hf : ∀ j < N, Rapid (f j)) (hb : ∀ j < N, SobBound (f j) B) :
    Rapid (∑ j ∈ Finset.range N, f j) ∧
    SobBound (∑ j ∈ Finset.range N, f j) (N * B) := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    refine ⟨⟨contDiff_const, fun _ _ => ⟨0, fun _ => ?_⟩⟩, SobBound.zero⟩
    simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero, le_refl]
  | succ n ih =>
    obtain ⟨h, h'⟩ := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      (fun j hj => hb j (Nat.lt_succ_of_lt hj))
    have h₁ := hf n (Nat.lt_succ_self n)
    have h₂ := hb n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact ⟨((approxSob_const h).add (approxSob_const h₁)).1 0, h'.add h₂ h h₁⟩

/-- At a nonzero point a sum of disjoint layers locally agrees with a single layer. -/
private theorem local_layer {N : ℕ} {f : ℕ → Field}
    (hf : ∀ j < N, Rapid (f j))
    (ho : ∀ j < N, ∀ k < N, j ≠ k → ∀ x, f j x ≠ 0 → f k x = 0)
    {x : Point} (hx : (∑ j ∈ Finset.range N, f j) x ≠ 0) :
    ∃ j < N, (∑ k ∈ Finset.range N, f k) =ᶠ[𝓝 x] f j := by
  rw [Finset.sum_apply] at hx
  obtain ⟨j, hj, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hj' := Finset.mem_range.mp hj
  refine ⟨j, hj', ?_⟩
  filter_upwards [(hf j hj').1.continuous.continuousAt.eventually_ne h] with y hy
  rw [Finset.sum_apply]
  exact Finset.sum_eq_single_of_mem j hj (fun k hk hkj =>
    ho j hj' k (Finset.mem_range.mp hk) hkj.symm y hy)

/-- A continuous gradient bound on the nonzero locus extends across the zero set. -/
private theorem layer_gradient {f : Field} {B : ℝ} (hf : Rapid f) (hb : 0 ≤ B)
    (hd : ∀ x, f x ≠ 0 → ‖fderiv ℝ f x‖ ≤ B) (x : Point) : ‖fderiv ℝ f x‖ ≤ B := by
  by_contra! h
  have he : f =ᶠ[𝓝 x] Function.const Point (0 : ℝ) := by
    filter_upwards [continuousAt_const.eventually_lt
      (hf.1.continuous_fderiv (by simp)).norm.continuousAt h] with y hy
    exact by_contra fun hne => (hd y hne).not_gt hy
  rw [he.fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero] at h
  exact hb.not_gt h

/-- A common amplitude and Lipschitz bound for finitely many disjoint layers. -/
theorem layer_sum {N : ℕ} {C r₀ A : ℝ} {r : ℕ → ℝ} {f : ℕ → Field}
    (hC : 1 ≤ C) (hr₀ : 0 < r₀) (hA : 0 ≤ A)
    (hr : ∀ j < N, r₀ ≤ r j ∧ r j ≤ 1)
    (hf : ∀ j < N, Rapid (f j))
    (hs : ∀ j < N, ∀ x, C*r j < ‖x‖ → f j x = 0)
    (hd : ∀ j < N, ∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i (f j) x‖ ≤ A*C/(r j)^i)
    (ho : ∀ j < N, ∀ k < N, j ≠ k → ∀ x, f j x ≠ 0 → f k x = 0) :
    Rapid (∑ j ∈ Finset.range N, f j) ∧
    SobBound (∑ j ∈ Finset.range N, f j) (N * (4*C^3*A)) ∧
    (∀ x, |(∑ j ∈ Finset.range N, f j) x| ≤ A*C) ∧
    ∀ x, ‖fderiv ℝ (∑ j ∈ Finset.range N, f j) x‖ ≤ A*C/r₀ := by
  have hc := zero_lt_one.trans_le hC
  obtain ⟨h, h'⟩ := layer_sum_sob hf (fun j hj =>
    layer_sob hC (hr₀.trans_le (hr j hj).1) (hr j hj).2 hA (hf j hj) (hs j hj) (hd j hj))
  refine ⟨h, h', ?_, layer_gradient h (by positivity) ?_⟩
  · intro x
    by_cases hx : (∑ j ∈ Finset.range N, f j) x = 0
    · rw [hx, abs_zero]
      positivity
    obtain ⟨j, hj, he⟩ := local_layer hf ho hx
    rw [he.eq_of_nhds]
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, div_one] using
      hd j hj 0 (by decide) x
  · intro x hx
    obtain ⟨j, hj, he⟩ := local_layer hf ho hx
    rw [he.fderiv_eq]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hr₀ (hr j hj).1)
    simpa only [norm_iteratedFDeriv_one, pow_one] using hd j hj 1 (by decide) x

end LogEuler.Plane.Rough
