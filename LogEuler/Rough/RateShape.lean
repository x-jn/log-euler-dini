/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateWitness

/-! Support and quadrant sign for the time-reversed limit. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a T : ℝ} {p : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
  {f : ℕ → Field} {g : ℕ → History} {v : ℕ → Wind} {θ : History}

theorem sign_of_reversed_approx (hs : ∀ n, Closed m (f n) T (g n) (v n))
    (ho : ∀ n, ∀ s ∈ Icc 0 T, OddOdd (g n s))
    (ha : ∀ n, agrees (f n))
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (-g n (T-t) - θ t) ε) :
    ∀ t ∈ Icc 0 T, ∀ z : Point, z.1*z.2*θ t z ≤ 0 := by
  intro t ht z
  have ht' : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine le_of_tendsto ((tendsto_reversed_scalar hl ht z).const_mul (z.1*z.2)) ?_
  filter_upwards with n
  rw [mul_neg,neg_nonpos]
  by_cases hz : g n (T-t) z = 0
  · rw [hz,mul_zero]
  obtain ⟨X,hX,rfl⟩ := (hs n).characteristic_nonzero ht' hz
  rw [(hs n).conserved hX ht'] at hz ⊢
  let F := fun s => (X s).1 * (X s).2 * f n (X 0)
  have hc : ContinuousOn F (Icc 0 (T-t)) :=
    ((hX.1.fst.mul hX.1.snd).mul continuousOn_const).mono (Icc_subset_Icc_right ht'.2)
  by_contra! hneg
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' ht'.1 hc
    (show (0:ℝ) ∈ Icc (F (T-t)) (F 0) from ⟨hneg.le,ha n (X 0)⟩)
  have hr' := Icc_subset_Icc_right ht'.2 hr
  have hzero := (mul_eq_zero.mp he).resolve_right hz
  exact hz (((hs n).conserved hX hr').symm.trans ((ho n _ hr').vanish hzero))

/-- A common compact support for all times. The radius can be enlarged by
the elementary uniform displacement bound, including at the singular end. -/
theorem support_of_reversed_approx {B R : ℝ} (hB : 0 ≤ B)
    (hs : ∀ n, Closed m (f n) T (g n) (v n))
    (hv : ∀ n, ∀ s ∈ Icc 0 T, ∀ x, ‖v n s x‖ ≤ B)
    (hR : ∀ n, ∀ x : Point, R < ‖x‖ → f n x = 0)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (-g n (T-t) - θ t) ε) :
    ∀ t ∈ Icc 0 T, tsupport (θ t) ⊆ Metric.closedBall (0 : Point) (R+B*T) := by
  intro t ht
  have ht' : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine closure_minimal (s := Function.support (θ t)) ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hfar
  have hz (n : ℕ) : g n (T-t) x = 0 := by
    by_contra hne
    obtain ⟨X,hX,hXi⟩ := (hs n).characteristic_nonzero ht' hne
    rw [← hXi,(hs n).conserved hX ht'] at hne
    have h0 : ‖X 0‖ ≤ R := le_of_not_gt fun h => hne (hR n _ h)
    have hb := (Trajectory.bounded_speed hX (fun s hs => hv n s (Ioo_subset_Icc_self hs))
      ht').trans (mul_le_mul_of_nonneg_left ht'.2 hB)
    rw [hXi] at hb
    linarith only [norm_le_norm_sub_add x (X 0), hfar,h0,hb]
  exact hx (tendsto_nhds_unique (tendsto_reversed_scalar hl ht x)
    (by simp only [hz,neg_zero]; exact tendsto_const_nhds))

theorem Increments.support_of_steps (h : Increments p T)
    (hm : ∃ r : ℝ, 0 ≤ r ∧ (m = logPower r ∨ m = doublePower r))
    (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hf : f 0 = 0)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n))
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n))
    (hδ : Summable δ) {R : ℝ}
    (hR : ∀ n, ∀ x : Point, R < ‖x‖ → f n x = 0)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (-g n (T-t) - θ t) ε) :
    ∃ K : Set Point, IsCompact K ∧ ∀ t ∈ Icc 0 T, tsupport (θ t) ⊆ K := by
  obtain ⟨B,_,hB,_,hv,_⟩ := h.speed_and_strain hm hs hf hx hu hδ
  exact ⟨_, isCompact_closedBall 0 _, support_of_reversed_approx hB hs hv hR hl⟩

end LogEuler.Plane.Rough
