/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore
public import LogEuler.Rough.LayerSobBudget

/-! Separation of the inverse radii and the small initial norm of a finite packet. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {l N j k : ℕ} {R : ℝ}

theorem scale_ge_two (hl : 0 < l) (N j : ℕ) : (2:ℝ)^N ≤ scale l N j := by
  apply pow_le_pow_right₀ (by norm_num)
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hl)

theorem scale_tendsto (hl : 0 < l) :
    Tendsto (fun N => scale l N 0) atTop atTop :=
  tendsto_atTop_mono (fun N => scale_ge_two hl N 0)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

theorem scale_mono (l N : ℕ) : Monotone (scale l N) := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left l (by omega : N+i ≤ N+j))

theorem scale_lower (l N : ℕ) (hjk : j < k) :
    (2:ℝ)^l * scale l N j ≤ scale l N k := by
  unfold scale
  rw [← pow_add, show l + l * (N+j) = l * (N+j+1) by ring]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left l (by omega))

theorem scale_upper (l N : ℕ) (hj : j < N) : scale l N j ≤ (2:ℝ)^((2*l)*N) := by
  unfold scale
  rw [show 2*l*N = l*(N+N) by ring]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left l (by omega))

private theorem ringAt_separated (hR : 1 ≤ R) (hgap : R^2 < (2:ℝ)^l)
    (hjk : j < k) {x : Point} (hj : ringAt R (scale l N j) x)
    (hk : ringAt R (scale l N k) x) : False := by
  have h : (2:ℝ)^l * R⁻¹ ≤ R := by
    refine (mul_le_mul_of_nonneg_left hj.1 (by positivity : (0:ℝ) ≤ 2^l)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (scale_lower l N hjk) (norm_nonneg _)).trans hk.2
  rw [← div_eq_mul_inv, div_le_iff₀ (zero_lt_one.trans_le hR), ← pow_two] at h
  exact hgap.not_ge h

/-- Even the closed annuli are disjoint, including their boundaries. -/
theorem ringAt_disjoint (hR : 1 ≤ R) (hgap : R^2 < (2:ℝ)^l) (hjk : j ≠ k) :
    Disjoint {x | ringAt R (scale l N j) x} {x | ringAt R (scale l N k) x} := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hjk with h|h
  · exact ringAt_separated hR hgap h hx hy
  · exact ringAt_separated hR hgap h hy hx

theorem ring_exclusive {f g : Field} (hR : 1 ≤ R) (hgap : R^2 < (2:ℝ)^l)
    (hjk : j ≠ k) (hf : Ring R (scale l N j) f) (hg : Ring R (scale l N k) g)
    (x : Point) (hx : f x ≠ 0) : g x = 0 := by
  by_contra hy
  exact Set.disjoint_left.mp (ringAt_disjoint (N := N) hR hgap hjk) (hf x hx) (hg x hy)

/-- The depth and shape bounds are fixed before the packet size. All families of
rapid layers satisfying these bounds obey the same smallness threshold. -/
theorem small_packet {a p B R ε : ℝ} {l : ℕ} {m : ℝ → ℝ}
    (ha : 0 ≤ a) (hu : a ≤ 1)
    (hm : (m = logPower p ∧ 0 < p) ∨ (m = doublePower p ∧ a < p))
    (hB : 0 < B) (hR : 1 ≤ R) (he : 0 < ε) (hl : 0 < l) (hgap : R^2 < (2:ℝ)^l) :
    ∀ᶠ N : ℕ in atTop, ∀ {g : ℕ → Field},
      (∀ j < N, Rapid (g j)) →
      (∀ j < N, Ring R (scale l N j) (g j)) →
      (∀ j < N, Jets 2 (scale l N j) (cost m (B*(N:ℝ)⁻¹) (scale l N j)) (g j)) →
      XBound a (∑ j ∈ Finset.range N, g j) ε := by
  have hslow : Higher.Slowly m := by
    rcases hm with ⟨rfl,hp⟩ | ⟨rfl,hp⟩
    · exact Higher.log_slow hp
    · exact Higher.double_slow (ha.trans_lt hp)
  filter_upwards [layer_sum_small ha hu hm (L := 2*l) (by positivity) hR hB he] with N hN
  intro g hg hr hd
  let A := B / ((N:ℝ) * m (2^N))
  have hM : 0 < m (2^N) := hslow.1 _ (by positivity)
  have hA : 0 ≤ A := by unfold A; positivity
  have hc (j : ℕ) : cost m (B*(N:ℝ)⁻¹) (scale l N j) ≤ A := by
    unfold cost A
    rw [div_mul_eq_div_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hM
      (hslow.2.1 _ _ (by positivity) (scale_ge_two hl N j))
  refine hN (r := fun j => (scale l N j)⁻¹) hA le_rfl ?_ hg ?_ ?_ ?_
  · intro j hj
    exact ⟨(inv_le_inv₀ (by positivity) (scale_pos l N j)).mpr (scale_upper l N hj),
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  · intro j hj x hx
    by_contra hne
    have hy := (hr j hj x hne).2
    rw [mul_comm, ← le_div_iff₀ (scale_pos l N j), div_eq_mul_inv] at hy
    exact hx.not_ge hy
  · intro j hj i hi x
    refine (hd j hj i hi x).trans ?_
    rw [inv_pow, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right ((hc j).trans (le_mul_of_one_le_right hA hR))
      (pow_nonneg (scale_pos l N j).le _)
  · intro j hj k hk hjk
    exact ring_exclusive hR hgap hjk (hr j hj) (hr k hk)

end LogEuler.Plane.Rough.Insert
