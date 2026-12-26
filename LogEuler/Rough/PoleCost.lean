/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PoleExpandBasic

/-! Uniform estimates for finite positive sums of resolvents from cumulative pole mass. -/
@[expose] public section
noncomputable section
namespace LogEuler.Plane.Rough.Pole

private def cutCost (M : List (ℝ × ℝ)) (z s : ℝ) : ℝ :=
  (M.map fun p => if p.2 ≤ s then p.1 / (z + p.2) else 0).sum

variable {M : List (ℝ × ℝ)} {z s t A B R H p : ℝ}

private theorem cutCost_cons (u : ℝ × ℝ) (M : List (ℝ × ℝ)) (z s : ℝ) :
    cutCost (u :: M) z s =
      (if u.2 ≤ s then u.1 / (z + u.2) else 0) + cutCost M z s := by
  simp [cutCost]

private theorem cutCost_le (hm : positive M) (hz : 0 < z) (s : ℝ) :
    cutCost M z s ≤ cum M s / z := by
  induction M with
  | nil => simp [cutCost]
  | cons u M ih =>
    obtain ⟨⟨hw, ha⟩, hm⟩ := positive_cons.mp hm
    rw [cutCost_cons, cum_cons, add_div]
    refine add_le_add ?_ (ih hm)
    split
    · exact div_le_div_of_nonneg_left hw hz (le_add_of_nonneg_right ha)
    · simp

private theorem cutCost_step (hm : positive M) (hz : 0 < z) (s : ℝ) (ht : 0 < t) :
    cutCost M z s ≤ cutCost M z t + cum M s / t := by
  induction M with
  | nil => simp [cutCost]
  | cons u M ih =>
    obtain ⟨⟨hw, ha⟩, hm⟩ := positive_cons.mp hm
    rw [cutCost_cons, cutCost_cons, cum_cons, add_div, add_add_add_comm]
    refine add_le_add ?_ (ih hm)
    by_cases hs : u.2 ≤ s
    · rw [ite_eq_left hs, ite_eq_left hs]
      split
      · exact le_add_of_nonneg_right (div_nonneg hw ht.le)
      next h =>
        rw [zero_add]
        exact div_le_div_of_nonneg_left hw ht
          ((le_of_not_ge h).trans (le_add_of_nonneg_left hz.le))
    · rw [ite_eq_right hs, ite_eq_right hs, zero_div, add_zero]
      exact ite_nonneg (div_nonneg hw (add_nonneg hz.le ha)) le_rfl

private theorem cutCost_all (h : ∀ u ∈ M, u.2 ≤ s) (z : ℝ) :
    (M.map fun u => u.1 / (z + u.2)).sum = cutCost M z s := by
  unfold cutCost
  congr 1
  exact List.map_congr_left fun u hu => (ite_eq_left (h u hu)).symm

/-- Halve only until the current threshold is at most the spectral parameter.
The denominator then controls every remaining atom, even a pole at zero. -/
private theorem cutCost_small (hm : positive M) (hz : 0 < z)
    (hc : ∀ s : ℝ, 0 < s → s ≤ 1 → cum M s ≤ A * s ^ p)
    (hAB : A ≤ B) (hB : B * (1 / 2 : ℝ) ^ (p - 1) + 2 * A ≤ B) (n : ℕ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hsz : s ≤ 2 ^ n * z) :
    cutCost M z s ≤ B * s ^ (p - 1) := by
  induction n generalizing s with
  | zero =>
    have hsz' : s ≤ z := by simpa using hsz
    calc
      cutCost M z s ≤ cum M s / z := cutCost_le hm hz _
      _ ≤ cum M s / s := div_le_div_of_nonneg_left (hm.cum_nonneg s) hs hsz'
      _ ≤ A * s ^ p / s := div_le_div_of_nonneg_right (hc s hs hs1) hs.le
      _ = A * s ^ (p - 1) := by rw [Real.rpow_sub_one hs.ne', mul_div_assoc]
      _ ≤ B * s ^ (p - 1) := mul_le_mul_of_nonneg_right hAB (by positivity)
  | succ n ih =>
    have ht : 0 < s / 2 := by positivity
    have hns : s / 2 ≤ 2 ^ n * z := by
      rw [pow_succ] at hsz
      linarith only [hsz]
    have hpw : (s / 2) ^ (p - 1) = (1 / 2 : ℝ) ^ (p - 1) * s ^ (p - 1) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hs.le]
      rw [one_div, inv_mul_eq_div]
    calc
      cutCost M z s ≤ cutCost M z (s / 2) + cum M s / (s / 2) :=
        cutCost_step hm hz s ht
      _ ≤ B * (s / 2) ^ (p - 1) + A * s ^ p / (s / 2) :=
        add_le_add (ih ht (by linarith) hns)
          (div_le_div_of_nonneg_right (hc s hs hs1) ht.le)
      _ = (B * (1 / 2 : ℝ) ^ (p - 1) + 2 * A) * s ^ (p - 1) := by
        rw [hpw, Real.rpow_sub_one hs.ne', div_div_eq_mul_div]
        ring
      _ ≤ B * s ^ (p - 1) := mul_le_mul_of_nonneg_right hB (by positivity)

/-- Doubling the threshold gives a geometric gain of a factor sqrt 2 / 2.
The induction stops as soon as all poles have been included. -/
private theorem cutCost_large (hm : positive M) (hz : 0 < z) (hR : 0 < R)
    (hH : 0 ≤ H) (hc : ∀ s : ℝ, R ≤ s → cum M (2 * s) ≤ H * Real.sqrt (s / R))
    (n : ℕ) (hs : R ≤ s) (hb : ∀ u ∈ M, u.2 ≤ 2 ^ n * s) :
    (M.map fun u => u.1 / (z + u.2)).sum ≤
      cutCost M z s + 4 * H * Real.sqrt (s / R) / s := by
  induction n generalizing s with
  | zero =>
    have hs' := hR.trans_le hs
    rw [cutCost_all (s := s) (by simpa using hb)]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    have hs' := hR.trans_le hs
    have hb' : ∀ u ∈ M, u.2 ≤ 2 ^ n * (2 * s) := by
      simpa only [pow_succ, mul_assoc] using hb
    have hstep : cutCost M z (2 * s) ≤ cutCost M z s + H * Real.sqrt (s / R) / s :=
      (cutCost_step hm hz _ hs').trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (hc s hs) hs'.le))
    calc
      _ ≤ cutCost M z (2 * s) + 4 * H * Real.sqrt (2 * s / R) / (2 * s) :=
        ih (s := 2 * s) (by linarith) hb'
      _ ≤ cutCost M z s + H * Real.sqrt (s / R) / s +
            4 * H * Real.sqrt (2 * s / R) / (2 * s) := add_le_add hstep le_rfl
      _ = cutCost M z s + (1 + 2 * Real.sqrt 2) * (H * Real.sqrt (s / R) / s) := by
        rw [mul_div_assoc 2 s R, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ ≤ cutCost M z s + 4 * (H * Real.sqrt (s / R) / s) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (by linarith [Real.sqrt_two_lt_three_halves]) (by positivity))
      _ = _ := by ring

private theorem cost_tail (hm : positive M) (hz : 0 < z) (hR : 0 < R)
    (hH : 0 ≤ H) (hc : ∀ s : ℝ, R ≤ s → cum M (2 * s) ≤ H * Real.sqrt (s / R)) :
    (M.map fun u => u.1 / (z + u.2)).sum ≤ cutCost M z R + 4 * H / R := by
  obtain ⟨T, ht⟩ := (M.finite_toSet.image Prod.snd).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / R) (by norm_num : (1 : ℝ) < 2)
  have hb : ∀ u ∈ M, u.2 ≤ 2 ^ n * R := by
    intro u hu
    exact (show u.2 ≤ T from ht ⟨u, hu, rfl⟩).trans ((div_lt_iff₀ hR).mp hn).le
  simpa only [div_self hR.ne', Real.sqrt_one, mul_one] using
    cutCost_large hm hz hR hH hc n le_rfl hb

/-- Uniform resolvent cost for positive pole lists with a power bound near zero
and at most square root growth relative to each scale above one. The constant
is chosen before both the list and the spectral parameter. -/
theorem cost_bound {F : ℝ → ℝ} {C p : ℝ} (hC : 0 ≤ C) (hp : 1 < p)
    (hl : ∀ s : ℝ, 0 < s → s ≤ 1 → F s ≤ s ^ p)
    (hn : ∀ s : ℝ, 0 < s → 0 ≤ F s)
    (hh : ∀ R s : ℝ, 1 ≤ R → R ≤ s → F (2 * s) ≤ C * Real.sqrt (s / R) * F R)
    (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : List (ℝ × ℝ)), positive M →
      (∀ s : ℝ, 0 < s → cum M s ≤ 2 ^ k * F s) → ∀ z : ℝ, 0 < z →
      (M.map fun u => u.1 / (z + u.2)).sum ≤
        D * (F z / z + 1 / ((z + 1) * (z + 2))) := by
  let A : ℝ := 2 ^ k
  let q : ℝ := (1 / 2 : ℝ) ^ (p - 1)
  let B : ℝ := 2 * A / (1 - q)
  let K : ℝ := 4 * A * C
  have hA : 0 < A := by unfold A; positivity
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hp)
  have hB : 0 < B := div_pos (by positivity) (sub_pos.mpr hq1)
  have hBq : B * q + 2 * A = B := by
    have he : B * (1 - q) = 2 * A := div_mul_cancel₀ _ (sub_pos.mpr hq1).ne'
    linarith only [he]
  have hAB : A ≤ B := by linarith only [hBq, mul_pos hB hq, hA]
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨6 * (B + K), by positivity, ?_⟩
  intro M hm hc z hz
  have htail (R : ℝ) (hR : 1 ≤ R) :
      (M.map fun u => u.1 / (z + u.2)).sum ≤ cutCost M z R + K * (F R / R) := by
    have hR' : 0 < R := zero_lt_one.trans_le hR
    have hcap (s : ℝ) (hs : R ≤ s) :
        cum M (2 * s) ≤ A * C * F R * Real.sqrt (s / R) := by
      have hs' := hR'.trans_le hs
      calc
        _ ≤ A * F (2 * s) := hc _ (by positivity)
        _ ≤ A * (C * Real.sqrt (s / R) * F R) :=
          mul_le_mul_of_nonneg_left (hh R s hR hs) hA.le
        _ = _ := by ring
    have hH : 0 ≤ A * C * F R := mul_nonneg (mul_nonneg hA.le hC) (hn R hR')
    refine (cost_tail hm hz hR' hH hcap).trans_eq ?_
    unfold K
    ring
  have hFz := div_nonneg (hn z hz) hz.le
  have hδ : 0 < 1 / ((z + 1) * (z + 2)) := by positivity
  rcases le_total z 1 with hz1 | hz1
  · have hsmall (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) : cum M s ≤ A * s ^ p :=
      (hc s hs).trans (mul_le_mul_of_nonneg_left (hl s hs hs1) hA.le)
    obtain ⟨n, hpow⟩ := pow_unbounded_of_one_lt (1 / z) (by norm_num : (1 : ℝ) < 2)
    have hcut : cutCost M z 1 ≤ B := by
      simpa only [Real.one_rpow, mul_one] using
        cutCost_small hm hz hsmall hAB hBq.le n zero_lt_one le_rfl ((div_lt_iff₀ hz).mp hpow).le
    have hF : F 1 / 1 ≤ 1 := by
      simpa only [div_one, Real.one_rpow] using hl 1 zero_lt_one le_rfl
    have hden : (z + 1) * (z + 2) ≤ 6 := by nlinarith [mul_le_mul_of_nonneg_left hz1 hz.le]
    have hreci := one_div_le_one_div_of_le
      (by positivity : 0 < (z + 1) * (z + 2)) hden
    calc
      _ ≤ cutCost M z 1 + K * (F 1 / 1) := htail 1 le_rfl
      _ ≤ B + K := add_le_add hcut (mul_le_of_le_one_right hK hF)
      _ = 6 * (B + K) * (1 / 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hreci.trans (le_add_of_nonneg_left hFz))
        (by positivity)
  · calc
      _ ≤ cutCost M z z + K * (F z / z) := htail z hz1
      _ ≤ A * F z / z + K * (F z / z) :=
        add_le_add ((cutCost_le hm hz z).trans
          (div_le_div_of_nonneg_right (hc z hz) hz.le)) le_rfl
      _ = (A + K) * (F z / z) := by ring
      _ ≤ _ := mul_le_mul (by linarith only [hAB, hB, hK])
        (le_add_of_nonneg_right hδ.le) hFz (by positivity)

end LogEuler.Plane.Rough.Pole
