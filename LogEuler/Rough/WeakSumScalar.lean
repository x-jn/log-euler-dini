/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakWeightBasic
public import LogEuler.Rough.Pole
public import LogEuler.Rough.PoleExpand
public import LogEuler.Rough.PoleCost
public import LogEuler.Rough.PoleRatio
import Mathlib.Tactic.FieldSimp

/-! Finite sums of products approximating the relative energy multiplier.
The correction is represented by the signed pair of poles 1 and 2. -/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane.Rough.Weak.ResolventSum
open Pole

/-- The order bound counts the largest pole as well as the remaining factors. -/
def Valid (n : ℕ) (T : List Term) : Prop :=
  ∀ t ∈ T, 0 ≤ t.2.1 ∧ t.2.2.length < n ∧ ∀ a ∈ t.2.2, 0 ≤ a ∧ a ≤ t.2.1

def value (T : List Term) (k : Point) : ℝ :=
  (T.map fun t => t.1 * (Plane.sq k + t.2.1)⁻¹ * factors t.2.2 (Plane.sq k)).sum

/-- Total variation is used for the weights, and the bounded factors are dropped. -/
def cost (T : List Term) (k : Point) : ℝ :=
  (T.map fun t => |t.1| * (Plane.sq k + t.2.1)⁻¹).sum

variable {m : ℝ → ℝ} {p l u : ℝ} {n : ℕ} {T : List Term} {k : Point}

theorem symbol_pos (hm : good m p) {s : ℝ} (hs : 0 < s) : 0 < m (√s) := by
  have hh : 0 < log (1 + s) := log_pos (by linarith)
  rcases hm.2 with rfl | rfl
  · rw [logPower, single, sq_sqrt hs.le]
    exact rpow_pos_of_pos hh _
  · rw [doublePower, single, sq_sqrt hs.le]
    exact rpow_pos_of_pos (log_pos (by linarith)) _

theorem symbol_mono (hm : good m p) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    m (√s) ≤ m (√t) := by
  have ht := hs.trans_le hst
  have hh : 0 < log (1 + s) := log_pos (by linarith)
  have hx : log (1 + s) ≤ log (1 + t) := log_le_log (by positivity) (by linarith)
  obtain ⟨hp, hm⟩ := hm
  rcases hm with rfl | rfl
  · simp only [logPower, single, sq_sqrt hs.le, sq_sqrt ht.le]
    exact rpow_le_rpow hh.le hx hp
  · simp only [doublePower, single, sq_sqrt hs.le, sq_sqrt ht.le]
    exact rpow_le_rpow (log_nonneg (by linarith))
      (log_le_log (by positivity) (by linarith)) hp

theorem P_eq (m : ℝ → ℝ) (hk : 0 < Plane.sq k) :
    P m k = m (√(Plane.sq k)) / Plane.sq k := by
  rw [P, potential, ite_eq_right (sqrt_pos.mpr hk).ne', sq_sqrt hk.le]

theorem Q_le (hm : good m p) (hl : 0 < l) (hk : Plane.sq k ∈ Icc l u) :
    |Q m p k| ≤ m (√u) / l + 1 := by
  have hz := hl.trans_le hk.1
  rw [abs_of_nonneg (Q_nonneg hm k), Q, P_eq _ hz]
  refine add_le_add ?_ ?_
  · exact div_le_div₀ (symbol_pos hm (hz.trans_le hk.2)).le (symbol_mono hm hz hk.2)
      hl hk.1
  · unfold extra
    split
    · exact (div_le_one (by positivity)).mpr (by nlinarith)
    · exact zero_le_one

private theorem cost_project {L : List (ℝ × ℝ)} (hL : positive L) (hn : 0 < n)
    (k : Point) :
    cost (expand L n) k =
      ((project (expand L n)).map fun t => t.1 / (Plane.sq k + t.2)).sum := by
  rw [cost, project, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply, abs_of_nonneg (hL.expand_term hn ht).1, div_eq_mul_inv]

private theorem estimate_small {L : List (ℝ × ℝ)} (hL : positive L) (k : Point) :
    cost (expand L 1) k = value (expand L 1) k := by
  unfold cost value
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨hw, _, hlen, _⟩ := hL.expand_term (by decide : 0 < 1) ht
  have he : t.2.2 = [] := List.length_eq_zero_iff.mp hlen
  simp [abs_of_nonneg hw, he]

private theorem base_estimate (hm : good m p) :
    ∃ n : ℕ, ∃ D : ℝ, 0 < n ∧ p ≤ (n : ℝ) ∧ 0 ≤ D ∧
      ∀ L : List (ℝ × ℝ), positive L →
      (∀ z : ℝ, 0 < z → (measureSum L z) ^ n ≤ m (√z)) →
      ∀ k : Point, 0 < Plane.sq k → cost (expand L n) k ≤ D * Q m p k := by
  rcases le_or_gt p 1 with hp | hp
  · refine ⟨1, 1, Nat.one_pos, by simpa using hp, zero_le_one, ?_⟩
    intro L hL hle k hk
    rw [one_mul, estimate_small hL, value, expand_eval L Nat.one_pos hk, Q, P_eq _ hk]
    exact (div_le_div_of_nonneg_right (hle _ hk) hk.le).trans
      (le_add_of_nonneg_right (extra_nonneg _ k))
  obtain ⟨n, hn⟩ := exists_nat_ge p
  have hn0 : 0 < n := by exact_mod_cast (zero_lt_one.trans (hp.trans_le hn) : (0:ℝ) < n)
  obtain ⟨hl, h0, C, hC, hh⟩ := ratio_bounds hp hm.2
  obtain ⟨D, hD, hb⟩ := cost_bound (F := fun z => m (√z)) hC hp hl h0
    (fun R s => hh s R) n
  refine ⟨n, D, hn0, hn, hD.le, ?_⟩
  intro L hL hle k hk
  rw [cost_project hL hn0, Q, P_eq _ hk, extra, ite_eq_left hp]
  exact hb _ (hL.project_expand hn0) (fun s hs => hL.cum_project_le hn0 hs (hle s hs)) _ hk

private def correction (p : ℝ) : List Term :=
  if 1 < p then [(1, 1, []), (-1, 2, [])] else []

private theorem correction_valid (p : ℝ) (hn : 0 < n) : Valid n (correction p) := by
  unfold correction
  split <;> simp [Valid, hn]

private theorem correction_value (p : ℝ) (hk : 0 < Plane.sq k) :
    value (correction p) k = extra p k := by
  unfold correction extra
  split
  · simp only [value, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, factors_nil]
    field_simp
    ring
  · simp [value]

private theorem correction_cost (hm : good m p) (hk : 0 < Plane.sq k) :
    cost (correction p) k ≤ (5 + 2 / m (√1)) * Q m p k := by
  have h1 := symbol_pos hm zero_lt_one
  have hnn := Q_nonneg hm k
  unfold correction
  split
  next hp =>
    have he : cost [(1, 1, []), (-1, 2, [])] k =
        1 / (Plane.sq k + 1) + 1 / (Plane.sq k + 2) := by simp [cost, one_div]
    rw [he]
    rcases le_total (Plane.sq k) 1 with hs | hs
    · have hb : 1 / (Plane.sq k + 1) + 1 / (Plane.sq k + 2) ≤ 5 * extra p k := by
        rw [extra, ite_eq_left hp]
        field_simp
        linarith
      refine hb.trans (mul_le_mul (le_add_of_nonneg_right (by positivity : 0 ≤ 2 / m (√1)))
        ?_ (extra_nonneg p k) (by positivity))
      rw [Q, P_eq _ hk]
      exact le_add_of_nonneg_left (div_nonneg (symbol_pos hm hk).le hk.le)
    · calc
        _ ≤ 1 / Plane.sq k + 1 / Plane.sq k :=
          add_le_add (one_div_le_one_div_of_le hk (by linarith))
            (one_div_le_one_div_of_le hk (by linarith))
        _ = 2 / m (√1) * (m (√1) / Plane.sq k) := by field_simp; ring
        _ ≤ (5 + 2 / m (√1)) * Q m p k := by
          refine mul_le_mul (le_add_of_nonneg_left (by norm_num)) ?_ (by positivity)
            (by positivity)
          rw [Q, P_eq _ hk]
          exact (div_le_div_of_nonneg_right (symbol_mono hm zero_lt_one hs) hk.le).trans
            (le_add_of_nonneg_right (extra_nonneg _ k))
  next =>
    simp only [cost, List.map_nil, List.sum_nil]
    exact mul_nonneg (by positivity) hnn

/-- A single order and cost constant suffice on every compact frequency band.
The relative precision can be chosen after the band. -/
theorem approximate (hm : good m p) :
    ∃ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ {l u ε : ℝ}, 0 < l → l ≤ u → 0 < ε →
      ∃ T : List Term, Valid n T ∧
        (∀ k : Point, 0 < Plane.sq k → cost T k ≤ D * Q m p k) ∧
        ∀ k : Point, Plane.sq k ∈ Icc l u → |value T k - Q m p k| ≤ ε * Q m p k := by
  obtain ⟨n, D, hn, hpn, hD, hb⟩ := base_estimate hm
  have h1 := symbol_pos hm zero_lt_one
  refine ⟨n, D + (5 + 2 / m (√1)), by positivity, ?_⟩
  intro l u ε hl hlu hε
  have ha : Approx (fun z => m (√z) ^ (1 / (n : ℝ))) := by
    obtain ⟨hp, hp'⟩ := hm
    rcases hp' with rfl | rfl
    · exact approx_logPower hp hn hpn
    · exact approx_doublePower hp hn hpn
  obtain ⟨L,hL,hcap,happ⟩ := approx_root_window (F := fun z => m (√z)) ha
    (fun _ hz => (symbol_pos hm hz).le) hn hl hlu hε
  refine ⟨expand L n ++ correction p, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨_,h,h',h''⟩ := hL.expand_term hn ht
      exact ⟨h,by omega,h''⟩
    · exact correction_valid p hn t ht
  · intro k hk
    rw [cost, List.map_append, List.sum_append, add_mul]
    exact add_le_add (hb L hL hcap k hk) (correction_cost hm hk)
  · intro k hk
    have hz := hl.trans_le hk.1
    have he : value (expand L n ++ correction p) k =
        (measureSum L (Plane.sq k)) ^ n / Plane.sq k + extra p k := by
      rw [value, List.map_append, List.sum_append, expand_eval L hn hz]
      rw [← correction_value p hz]
      rfl
    rw [he, Q, P_eq _ hz, add_sub_add_right_eq_sub, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right (hcap _ hz) hz.le)), ← sub_div]
    have herr : m (√(Plane.sq k)) - measureSum L (Plane.sq k) ^ n ≤
        ε * m (√(Plane.sq k)) := by
      linarith only [happ _ hk, mul_le_mul_of_nonneg_left (hcap _ hz) hε.le]
    refine (div_le_div_of_nonneg_right herr hz.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (extra_nonneg _ k)) hε.le

end LogEuler.Plane.Rough.Weak.ResolventSum
