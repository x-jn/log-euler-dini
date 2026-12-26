/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ModBasic
public import LogEuler.Rough.Sob
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Small weighted Dini and Sobolev cost of a single block

The coarse scales pay the amplitude times the number of scales and the
weight at the cutoff. Beyond the cutoff, dyadic decay of the oscillation
absorbs the growth of the weight. The same amplitude can still exceed
every fixed positive power of the outer radius.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace LogEuler.Plane.Rough

variable {a p b C ε β : ℝ} {L : ℕ} {m : ℝ → ℝ} {f : Field}

private theorem layer_shift (ha : 0 ≤ a) (hu : a ≤ 1) (j J : ℕ) :
    wt a (j+J) ≤ 2 * (3/2)^j * wt a J := by
  have hJ := log_weight_ge_one (Nat.cast_nonneg J)
  have hj := Nat.cast_nonneg (α := ℝ) j
  have he : 1 ≤ exp 1 + J :=
    (one_le_exp zero_le_one).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h₁ : exp 1 + ((j+J : ℕ) : ℝ) ≤ (1 + j) * (exp 1 + J) := by
    rw [Nat.cast_add]
    linarith only [mul_le_mul_of_nonneg_left he hj]
  have h₂ := log_le_log (by positivity) h₁
  rw [log_mul (by positivity) (by positivity)] at h₂
  have h₃ : log (exp 1 + ((j+J : ℕ) : ℝ)) ≤ (1 + j) * log (exp 1 + J) := by
    linarith only [h₂, log_le_sub_one_of_pos (show 0 < 1 + (j:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hJ hj]
  have h₄ : (1 + (j:ℝ))^a ≤ 2 * (3/2)^j := by
    refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hj) hu).trans ?_
    rw [rpow_one]
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2 by norm_num) j
    rw [show (1:ℝ) + 1/2 = 3/2 by norm_num] at h
    linarith
  unfold wt
  refine (rpow_le_rpow (zero_le_one.trans (log_weight_ge_one (Nat.cast_nonneg _))) h₃ ha).trans ?_
  rw [mul_rpow (by positivity) (zero_le_one.trans hJ)]
  exact mul_le_mul_of_nonneg_right h₄ (wt_pos a J).le

/-- An explicit bound at any cutoff, uniform in the field and in the location
of its support. In particular, the infinite tail costs at most eight times
the amplitude multiplied by the weight at the cutoff. -/
theorem layer_mod (ha : 0 ≤ a) (hu : a ≤ 1) (J : ℕ)
    (hf : Rapid f) (hb : ∀ x, |f x| ≤ b)
    (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ b * (2:ℝ)^J) :
    ModBound a f ((2 * (J:ℝ) + 8) * wt a J * b) := by
  have hb' : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  have hw := wt_pos a J
  have head : ∑ j ∈ Finset.range J, parts a f j ≤ (J:ℝ) * (wt a J * (2*b)) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range J, wt a J * (2*b) := by
        refine Finset.sum_le_sum fun j hj => (parts_cap hb a j).trans ?_
        exact mul_le_mul_of_nonneg_right (wt_mono ha (Finset.mem_range.mp hj).le) (by positivity)
      _ = _ := by simp
  have tail (j : ℕ) : parts a f (j+J) ≤ (2 * wt a J * b) * (3/4)^j := by
    have ho : Zoom.osc f (j+J) ≤ b * (1/2:ℝ)^j := by
      apply Zoom.osc_le
      intro x y hxy
      rw [← Real.norm_eq_abs]
      refine ((convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hf.1.differentiable (by simp) z) (fun z _ => hd z)
        (mem_univ y) (mem_univ x)).trans ?_
      refine (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ b * (2:ℝ)^J)).trans_eq ?_
      rw [pow_add, div_pow, one_pow]
      field_simp
    refine (mul_le_mul (layer_shift ha hu j J) ho (Zoom.osc_nonneg _ _) (by positivity)).trans_eq ?_
    rw [show (3/4:ℝ) = (3/2)*(1/2) by norm_num, mul_pow]
    ring
  have hs := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 3/4 by norm_num)
    (by norm_num)).mul_left (2 * wt a J * b)
  have hi := Summable.of_nonneg_of_le (fun j => parts_nonneg a f (j+J)) tail hs
  have hg := (summable_nat_add_iff J).mp hi
  refine ⟨fun x => (hb x).trans (le_mul_of_one_le_left hb'
    (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) J])
      (wt_ge_one ha J))), hg, ?_⟩
  rw [← hg.sum_add_tsum_nat_add J]
  refine (add_le_add head (hi.tsum_le_tsum tail hs)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private theorem layer_weight (ha : 0 ≤ a) (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, wt a (L*N) ≤ (2:ℝ)^a * log (N:ℝ)^a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1 + L)),
    eventually_ge_atTop (1:ℕ)] with N hN h₁
  have h₂ : 1 ≤ (N:ℝ) := by exact_mod_cast h₁
  have h₃ : exp 1 + ((L*N:ℕ):ℝ) ≤ (N:ℝ)^2 := by
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) N),
      le_mul_of_one_le_right (exp_pos 1).le h₂]
  have h := log_le_log (by positivity) h₃
  rw [log_pow, Nat.cast_ofNat] at h
  rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 2) (log_nonneg h₂)]
  exact rpow_le_rpow (zero_le_one.trans (log_weight_ge_one (Nat.cast_nonneg _))) h ha

/-- The weight at the fine cutoff is negligible relative to the multiplier
at the coarse cutoff. The threshold is strict in the double-logarithm case. -/
theorem layer_gain (ha : 0 ≤ a)
    (hm : (m = logPower p ∧ 0 < p) ∨ (m = doublePower p ∧ a < p))
    (L : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, wt a (L*N) ≤ d * m (2^N) := by
  rcases hm with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
  · have ht : ∀ᶠ N : ℕ in atTop, ‖log (N:ℝ)^a‖ ≤ d/2^a * ‖(N:ℝ)^p‖ :=
      tendsto_natCast_atTop_atTop.eventually
        ((isLittleO_log_rpow_rpow_atTop a hp).bound (by positivity))
    filter_upwards [layer_weight ha L, ht, eventually_ge_atTop (1:ℕ)] with N hw ht hn
    have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (rpow_nonneg (log_nonneg hn') _),
      Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at ht
    refine hw.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (2:ℝ)^a ≠ 0)]
    exact mul_le_mul_of_nonneg_left (Higher.log_dyadic_bounds hp hn).1 hd.le
  · have ht : Tendsto (fun N : ℕ => log (N:ℝ)^(p-a)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hp)).comp
        (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [layer_weight ha L,
      ht.eventually (eventually_ge_atTop ((2:ℝ)^a / (d * (1/2)^p))),
      eventually_gt_atTop (1:ℕ)] with N hw ht hn
    have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
    have hl := log_pos hn'
    have hp' := ha.trans_lt hp
    have h := (div_le_iff₀ (by positivity : 0 < d * (1/2:ℝ)^p)).mp ht
    calc
      _ ≤ (2:ℝ)^a * log (N:ℝ)^a := hw
      _ ≤ log (N:ℝ)^(p-a) * (d * (1/2)^p) * log (N:ℝ)^a :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = d * ((1/2)^p * log (N:ℝ)^p) := by
        rw [rpow_sub hl]
        field_simp
      _ ≤ d * ((1/2)^p * (1 + log (N:ℝ))^p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (rpow_le_rpow hl.le (le_add_of_nonneg_left zero_le_one) hp'.le)
          (by positivity)) hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Higher.double_dyadic_bounds hp' hn.le).1 hd.le

private theorem layer_positive (hp : 0 < p) (hm : m = logPower p ∨ m = doublePower p)
    (J : ℕ) : 0 < m (2^J) := by
  rcases hm with rfl | rfl
  · exact (Higher.log_slow hp).1 _ (by positivity)
  · exact (Higher.double_slow hp).1 _ (by positivity)

/-- The threshold in N is independent of the block. The amplitude, gradient
and Sobolev hypotheses concern the entire inserted field. -/
theorem layer_budget (ha : 0 ≤ a) (hu : a ≤ 1)
    (hm : (m = logPower p ∧ 0 < p) ∨ (m = doublePower p ∧ a < p))
    (hL : 0 < L) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ f : Field, Rapid f →
      (∀ x, |f x| ≤ C / ((N:ℝ) * m (2^N))) →
      (∀ x, ‖fderiv ℝ f x‖ ≤ (C / ((N:ℝ) * m (2^N))) * (2:ℝ)^(L*N)) →
      SobBound f (C / m (2^N)) → XBound a f ε := by
  let D := 10 * (L:ℝ) * C
  have hD : 0 < D := by unfold D; positivity
  filter_upwards [layer_gain ha hm L (show 0 < ε/D by positivity),
    eventually_ge_atTop (1:ℕ)] with N hw hn
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hL)
  have hs : 0 < m (2^N) := by
    rcases hm with ⟨hm,hp⟩ | ⟨hm,hp⟩
    · exact layer_positive hp (.inl hm) N
    · exact layer_positive (ha.trans_lt hp) (.inr hm) N
  have hmain : D * wt a (L*N) / m (2^N) ≤ ε := by
    apply (div_le_iff₀ hs).mpr
    refine (mul_le_mul_of_nonneg_left hw hD.le).trans_eq ?_
    field_simp
  have hwt := wt_pos a (L*N)
  intro f hf hb hd hsob
  apply (xBound_iff_of_rapid hf).mpr
  constructor
  · apply (layer_mod ha hu (L*N) hf hb hd).mono
    have hc : 2 * ((L*N:ℕ):ℝ) + 8 ≤ 10 * (L:ℝ) * N := by
      rw [Nat.cast_mul]
      have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
      linarith only [one_le_mul_of_one_le_of_one_le hL' hN]
    refine le_trans ?_ hmain
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hwt.le)
      (by positivity : 0 ≤ C / ((N:ℝ) * m (2^N)))).trans_eq ?_
    unfold D
    field_simp
  · apply hsob.mono
    have hc : C ≤ D := le_mul_of_one_le_left hC.le (by linarith)
    exact (div_le_div_of_nonneg_right
      (hc.trans (le_mul_of_one_le_right hD.le (wt_ge_one ha _))) hs.le).trans hmain

private theorem layer_upper (hp : 0 < p) (hm : m = logPower p ∨ m = doublePower p)
    {J : ℕ} (hJ : 1 ≤ J) : m (2^J) ≤ (3:ℝ)^p * (J:ℝ)^p := by
  refine le_trans ?_ (Higher.log_dyadic_bounds hp hJ).2
  rcases hm with rfl | rfl
  · exact le_rfl
  · unfold doublePower logPower
    have hs : 0 ≤ single (2^J) := (Nat.cast_nonneg J).trans (Higher.single_dyadic J)
    exact rpow_le_rpow (log_nonneg (le_add_of_nonneg_right hs))
      (by linarith [log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hs)]) hp.le

/-- Even using the multiplier at the fine cutoff, the amplitude divided by
any positive power of the outer radius tends to infinity. -/
theorem layer_ratio (hp : 0 < p) (hm : m = logPower p ∨ m = doublePower p)
    (hL : 0 < L) (hC : 0 < C) (hβ : 0 < β) :
    Tendsto (fun N : ℕ => (C / ((N:ℝ) * m (2^(L*N)))) / (((2:ℝ)^N)⁻¹)^β)
      atTop atTop := by
  let D := (3:ℝ)^p * (L:ℝ)^p
  have hD : 0 < D := by unfold D; positivity
  have hg : 0 < β * log 2 := mul_pos hβ (log_pos one_lt_two)
  have ht : Tendsto (fun N : ℕ => exp (β * log 2 * N) / (N:ℝ)^(1+p)) atTop atTop :=
    (tendsto_exp_mul_div_rpow_atTop (1+p) _ hg).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop (div_pos hC hD))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hs := layer_positive hp hm (L*N)
  have hupper : m (2^(L*N)) ≤ D * (N:ℝ)^p := by
    refine (layer_upper hp hm (Nat.succ_le_iff.mpr (Nat.mul_pos hL hn))).trans_eq ?_
    rw [Nat.cast_mul, mul_rpow (by positivity) (by positivity), ← mul_assoc]
  have he : (((2:ℝ)^N)⁻¹)^β = (exp (β * log 2 * N))⁻¹ := by
    rw [inv_rpow (by positivity), rpow_def_of_pos (by positivity), log_pow]
    ring_nf
  rw [he, div_inv_eq_mul, rpow_add hn', rpow_one]
  calc
    _ = C / ((N:ℝ) * (D * (N:ℝ)^p)) * exp (β * log 2 * N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC.le (mul_pos hn' hs)
        (mul_le_mul_of_nonneg_left hupper hn'.le)) (exp_pos _).le

end LogEuler.Plane.Rough
