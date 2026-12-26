/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ModBasic

/-! Weighted Dini estimates for composition with an arbitrary Lipschitz
map. The cost is uniform over maps with the same Lipschitz bound. -/
@[expose] public section
noncomputable section
open Real Set Filter
namespace LogEuler.Plane.Rough

variable {a b I : ℝ} {f g : Field}

private theorem dyadic_shift (I : ℝ) : exp I ≤ (2:ℝ)^⌈2*I⌉₊ := by
  have h2 : (1/2:ℝ) ≤ log 2 := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
  linarith only [Nat.le_ceil (2*I),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg ⌈2*I⌉₊)]

private theorem weight_shift (ha : 0 ≤ a) (hI : 0 ≤ I) (j : ℕ) :
    wt a (j + ⌈2*I⌉₊) ≤ (2:ℝ)^a * log (exp 1 + I)^a * wt a j := by
  have he : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have hdist : exp 1 + ((j + ⌈2*I⌉₊ : ℕ) : ℝ) ≤ (exp 1 + I) * (exp 1 + j) := by
    rw [Nat.cast_add]
    have hn := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*I)
    have hu : (j:ℝ) ≤ (exp 1 + I)*j :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    linarith only [hn,hu,he,mul_le_mul_of_nonneg_right he (exp_pos 1).le,
      mul_le_mul_of_nonneg_right he hI]
  have hx := log_weight_ge_one hI
  have hy := log_weight_ge_one (Nat.cast_nonneg j)
  have hlog := log_le_log (by positivity) hdist
  rw [log_mul (by positivity) (by positivity)] at hlog
  have hle : log (exp 1 + ((j + ⌈2*I⌉₊ : ℕ) : ℝ)) ≤
      2 * log (exp 1 + I) * log (exp 1 + j) := by
    linarith only [hlog, le_mul_of_one_le_left (zero_le_one.trans hy) hx,
      le_mul_of_one_le_right (zero_le_one.trans hx) hy]
  have hpow := rpow_le_rpow
    (zero_le_one.trans (log_weight_ge_one (Nat.cast_nonneg _))) hle ha
  rw [Real.mul_rpow (mul_nonneg (by norm_num) (zero_le_one.trans hx))
    (zero_le_one.trans hy), Real.mul_rpow (by norm_num) (zero_le_one.trans hx)] at hpow
  exact hpow

/-- Every fine output scale is controlled by one input scale. The same
index shift works for all fields and all maps with the stated bound. -/
theorem ModBound.parts_flow_le (hf : ModBound a f b) (ha : 0 ≤ a) (hI : 0 ≤ I)
    (hΦ : ∃ Φ : Point → Point, g = f ∘ Φ ∧ ∀ x y, ‖Φ x-Φ y‖ ≤ exp I*‖x-y‖)
    (j : ℕ) : parts a g (j+⌈2*I⌉₊) ≤
      (2:ℝ)^a * log (exp 1 + I)^a * parts a f j := by
  obtain ⟨Φ,rfl,hΦ⟩ := hΦ
  have ho : Zoom.osc (f ∘ Φ) (j+⌈2*I⌉₊) ≤ Zoom.osc f j := by
    refine Zoom.osc_le fun x y hxy => Zoom.le_osc hf.1 ((hΦ x y).trans ?_)
    refine (mul_le_mul (dyadic_shift I) hxy (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  unfold parts
  rw [← mul_assoc]
  exact mul_le_mul (weight_shift ha hI j) ho (Zoom.osc_nonneg _ _)
    (mul_nonneg (mul_nonneg (by positivity) (rpow_nonneg
      (zero_le_one.trans (log_weight_ge_one hI)) _)) (wt_pos _ _).le)

/-- The weight exponent need not be restricted to one for the
composition estimate. Only the later Osgood argument uses that endpoint. -/
theorem ModBound.flow_pow (hf : ModBound a f b) (ha : 0 ≤ a) (hI : 0 ≤ I)
    (hΦ : ∃ Φ : Point → Point, g = f ∘ Φ ∧ ∀ x y, ‖Φ x-Φ y‖ ≤ exp I*‖x-y‖) :
    ModBound a g (4*(2:ℝ)^a*b*(1+I)*log (exp 1+I)^a) := by
  let N := ⌈2*I⌉₊
  let M := (2:ℝ)^a * log (exp 1+I)^a
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_rpow (by norm_num) ha)
    (one_le_rpow (log_weight_ge_one hI) ha)
  have hM' := zero_le_one.trans hM
  have hb := hf.nonneg
  have hg (x : Point) : |g x| ≤ b := by
    obtain ⟨Φ,rfl,_⟩ := hΦ
    exact hf.1 (Φ x)
  have hN : wt a N ≤ M := by
    simpa only [Nat.zero_add, wt, Nat.cast_zero,add_zero,log_exp,one_rpow,mul_one]
      using weight_shift ha hI 0
  have hlo : (∑ j ∈ Finset.range N, parts a g j) ≤ (N:ℝ) * (M * (2*b)) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, M * (2*b) := by
        refine Finset.sum_le_sum fun j hj => (parts_cap hg a j).trans ?_
        exact mul_le_mul_of_nonneg_right
          ((wt_mono ha (Finset.mem_range.mp hj).le).trans hN) (by positivity)
      _ = _ := by simp
  have hh (j : ℕ) : parts a g (j+N) ≤ M * parts a f j := hf.parts_flow_le ha hI hΦ j
  have hs := Summable.of_nonneg_of_le (fun j => parts_nonneg a g (j+N)) hh
    (hf.2.1.mul_left M)
  have hhi : (∑' j, parts a g (j+N)) ≤ M*b := by
    refine (hs.tsum_le_tsum hh (hf.2.1.mul_left M)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hf.2.2 hM'
  have hsum := (summable_nat_add_iff N).mp hs
  have hcost : (N:ℝ)*2+1 ≤ 4*(1+I) := by
    unfold N
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*I by positivity)]
  have htotal : (N:ℝ) * (M * (2*b)) + M*b ≤ 4*(2:ℝ)^a*b*(1+I)*log (exp 1+I)^a := by
    calc
      _ = ((N:ℝ)*2+1)*(M*b) := by ring
      _ ≤ 4*(1+I)*(M*b) := mul_le_mul_of_nonneg_right hcost (mul_nonneg hM' hb)
      _ = _ := by unfold M; ring
  refine ⟨fun x => (hg x).trans ((le_mul_of_one_le_left hb hM).trans
    ((le_add_of_nonneg_left (by positivity)).trans htotal)),hsum,?_⟩
  rw [← hsum.sum_add_tsum_nat_add N]
  exact (add_le_add hlo hhi).trans htotal

theorem mod_flow_pow (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : Field} {b I : ℝ}, ModBound a f b → 0 ≤ I →
      (∃ Φ : Point → Point, g = f ∘ Φ ∧ ∀ x y, ‖Φ x-Φ y‖ ≤ exp I*‖x-y‖) →
      ModBound a g (C*b*(1+I)*log (exp 1+I)^a) :=
  ⟨4*(2:ℝ)^a,by positivity,fun hf hI hΦ => hf.flow_pow ha hI hΦ⟩

theorem mod_flow (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : Field} {b I : ℝ}, ModBound a f b → 0 ≤ I →
      (∃ Φ : Point → Point, g = f ∘ Φ ∧ ∀ x y, ‖Φ x-Φ y‖ ≤ exp I*‖x-y‖) →
      ModBound a g (C*b*(1+I)*log (exp 1+I)) := by
  obtain ⟨C,hC,h⟩ := mod_flow_pow ha
  refine ⟨C,hC,?_⟩
  intro f g b I hf hI hΦ
  have hb := hf.nonneg
  refine (h hf hI hΦ).mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (rpow_le_rpow_of_exponent_le (log_weight_ge_one hI) ha').trans_eq (rpow_one _)

end LogEuler.Plane.Rough
