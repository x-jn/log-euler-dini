/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PoleCompose
public import LogEuler.Rough.PoleLog
public import LogEuler.Rough.Fraction

/-! Globally dominated lower approximants to the roots of both multiplier families. -/
@[expose] public section
noncomputable section
namespace LogEuler.Plane.Rough.Pole

variable {F G : ℝ → ℝ} {p : ℝ} {k : ℕ}

theorem Approx.congr (hF : Approx F) (he : ∀ z : ℝ, 0 < z → F z = G z) : Approx G := by
  intro l u q hl hlu hq
  obtain ⟨L,hL,ha,hb⟩ := hF l u q hl hlu hq
  exact ⟨L,hL, fun z hz => (ha z hz).trans_eq (he z hz),
    fun z hz => (he z (hl.trans_le hz.1)).symm.le.trans (hb z hz)⟩

/-- The relative estimates also give uniform absolute errors on a fixed window. -/
theorem Approx.uniform (hF : Approx F) {l u ε : ℝ} (hl : 0 < l)
    (hlu : l ≤ u) (hε : 0 < ε) :
    ∃ L, positive L ∧ (∀ z : ℝ, 0 < z → measureSum L z ≤ F z) ∧
      ∀ z ∈ Set.Icc l u, |F z - measureSum L z| ≤ ε := by
  have hb : 0 < |F u|+1 := by positivity
  have hq := div_pos hε hb
  obtain ⟨L,hL,ha,hc⟩ := hF l u (1+ε/(|F u|+1)) hl hlu (by linarith)
  refine ⟨L,hL,ha,fun z hz => ?_⟩
  have hz' := hl.trans_le hz.1
  have hm : measureSum L z ≤ |F u|+1 :=
    (hL.mono hz' hz.2).trans ((ha u (hl.trans_le hlu)).trans
      ((le_abs_self (F u)).trans (le_add_of_nonneg_right zero_le_one)))
  rw [abs_of_nonneg (sub_nonneg.mpr (ha z hz'))]
  have h := mul_le_mul_of_nonneg_left hm hq.le
  rw [div_mul_cancel₀ _ hb.ne'] at h
  linarith only [h, hc z hz]

theorem approx_one : Approx (fun _ => 1) := by
  intro l u q hl _ hq
  have he : ∀ z : ℝ, 0 < z → measureSum [(1,0)] z = 1 :=
    fun z hz => by simp [sa,hz.ne']
  refine ⟨[(1,0)],by simp, fun z hz => (he z hz).le,fun z hz => ?_⟩
  rw [he z (hl.trans_le hz.1), mul_one]
  exact hq.le

theorem Approx.power (hF : Approx F) (hf : ∀ z : ℝ, 0 < z → 0 < F z)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) : Approx (fun z => (F z) ^ p) := by
  rcases hp.eq_or_lt with hp | hp
  · subst p
    simpa using approx_one
  rcases hp1.eq_or_lt with hp1 | hp1
  · subst p
    simpa using hF
  exact (approx_power hp hp1).comp hF hf

theorem Approx.power_root (hF : Approx F) (hf : ∀ z : ℝ, 0 < z → 0 < F z)
    (hp : 0 ≤ p) (hk : 0 < k) (hpk : p ≤ (k:ℝ)) :
    Approx (fun z => (F z ^ p) ^ (1/(k:ℝ))) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  apply (hF.power hf (div_nonneg hp hk'.le) ((div_le_one hk').mpr hpk)).congr
  intro z hz
  rw [← Real.rpow_mul (hf z hz).le, mul_one_div]

theorem approx_logPower (hp : 0 ≤ p) (hk : 0 < k) (hpk : p ≤ (k:ℝ)) :
    Approx (fun z => (logPower p (Real.sqrt z)) ^ (1/(k:ℝ))) := by
  have hpos : ∀ z : ℝ, 0 < z → 0 < Real.log (1+z) :=
    fun _ hz => Real.log_pos (by linarith)
  apply (approx_log.power_root hpos hp hk hpk).congr
  intro z hz
  simp only [logPower,single,Real.sq_sqrt hz.le]

theorem approx_doublePower (hp : 0 ≤ p) (hk : 0 < k) (hpk : p ≤ (k:ℝ)) :
    Approx (fun z => (doublePower p (Real.sqrt z)) ^ (1/(k:ℝ))) := by
  have hpos : ∀ z : ℝ, 0 < z → 0 < Real.log (1+z) :=
    fun _ hz => Real.log_pos (by linarith)
  have hpos' : ∀ z : ℝ, 0 < z → 0 < Real.log (1+Real.log (1+z)) :=
    fun z hz => hpos _ (hpos z hz)
  apply ((approx_log.comp approx_log hpos).power_root hpos' hp hk hpk).congr
  intro z hz
  simp only [doublePower,single,Real.sq_sqrt hz.le]

/-- Raise the lower approximant back to the prescribed integer power.
The global domination is retained, with relative error ε on the window. -/
theorem approx_root_window (hF : Approx (fun z => F z ^ (1/(k:ℝ))))
    (h0 : ∀ z : ℝ, 0 < z → 0 ≤ F z) (hk : 0 < k)
    {l u ε : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hε : 0 < ε) :
    ∃ L, positive L ∧ (∀ z : ℝ, 0 < z → measureSum L z ^ k ≤ F z) ∧
      ∀ z ∈ Set.Icc l u, F z ≤ (1+ε) * measureSum L z ^ k := by
  have hr : 1 < (1+ε) ^ (k:ℝ)⁻¹ := Real.one_lt_rpow (by linarith) (by positivity)
  obtain ⟨L,hL,ha,hb⟩ := hF _ _ _ hl hlu hr
  refine ⟨L,hL, fun z hz => ?_, fun z hz => ?_⟩
  · have h := pow_le_pow_left₀ (hL.measureSum_nonneg hz) (ha z hz) k
    simpa only [one_div, Real.rpow_inv_natCast_pow (h0 z hz) hk.ne'] using h
  · have hz' := hl.trans_le hz.1
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (h0 z hz') _) (hb z hz) k
    simpa only [one_div, mul_pow, Real.rpow_inv_natCast_pow (h0 z hz') hk.ne',
      Real.rpow_inv_natCast_pow (show 0 ≤ 1+ε by positivity) hk.ne'] using h

end LogEuler.Plane.Rough.Pole
