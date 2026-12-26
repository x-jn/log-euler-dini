/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore
import LogEuler.Zoom.DilationCalculus
import LogEuler.Plateau
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth compact initial data for a finite block of insertions. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {F : Field} {η w L : ℝ}

private theorem compact_outer {f : Field} (hL : 0 < L)
    (hf : ∀ x, f x ≠ 0 → L * ‖x‖ ≤ 2) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point) (2/L)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hL, mul_comm]
  exact hf x hx

/-- The second coordinate of the template gives the inner radius.
The maximum norm keeps the outer radius equal to two. -/
theorem Template.produce_ring (h : Template η F) (hη : η ∈ Ioc (0 : ℝ) 1)
    (hL : 0 < L) : Ring 2 L (Insert.produce m F w L) := by
  intro x hx
  have hn : F (L • x) ≠ 0 := by
    intro he
    exact hx (by simp [Insert.produce, scaled, he])
  obtain ⟨ha,hb⟩ := h.2.2.2.1 _ hn
  have he : L * ‖x‖ = ‖L • x‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
  rw [ringAt, he, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨le_max_of_le_right ((by norm_num : (2:ℝ)⁻¹ ≤ 1).trans hb.1),
    max_le (ha.2.trans (hη.2.trans (by norm_num))) hb.2⟩

/-- Scaling by a positive amplitude and a positive dilation preserves both
the reflection laws and the sign in all four quadrants. -/
theorem Template.produce (h : Template η F) (hm : Enhanced m) (he : 0 < η) (hle : η ≤ 1)
    (hw : 0 < w) (hL : 0 < L) :
    Rapid (Insert.produce m F w L) ∧ OddOdd (Insert.produce m F w L) ∧
    agrees (Insert.produce m F w L) ∧ Ring 2 L (Insert.produce m F w L) ∧
    HasCompactSupport (Insert.produce m F w L) := by
  have hr := h.produce_ring (m := m) (w := w) ⟨he,hle⟩ hL
  have hc := compact_outer (f := Insert.produce m F w L) hL fun x hx => (hr x hx).2
  have hd : ContDiff ℝ ∞ (Insert.produce m F w L) :=
    Zoom.smooth_rescale (cost m w L) L h.1.1
  refine ⟨rapid_of_smooth_compact hd hc, ?_, ?_, hr, hc⟩
  · intro a b
    simp only [Insert.produce, scaled, Prod.smul_mk, smul_eq_mul, mul_neg,
      (h.2.1 (L*a) (L*b)).1, (h.2.1 (L*a) (L*b)).2, and_self]
  · intro x
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hL)
    have hpos := mul_nonneg (cost_pos hm hw hL).le (h.2.2.1 (L • x))
    refine hpos.trans_eq ?_
    simp only [Insert.produce, scaled, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- A single derivative constant works for every amplitude and length
scale, with the cost kept outside the derivative powers. -/
theorem Template.produce_jets (h : Template η F) (hm : Enhanced m) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L w : ℝ}, 0 < L → 0 < w →
      Jets k L (cost m (C*w) L) (Insert.produce m F w L) := by
  choose B hB using h.1.2 0
  let C := 1 + ∑ i ∈ Finset.range (k+1), |B i|
  have hpos : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨C,hpos,?_⟩
  intro L w hL hw i hi x
  have hb : ‖iteratedFDeriv ℝ i F (L • x)‖ ≤ B i := by
    simpa only [pow_zero, one_mul] using hB i (L • x)
  have hb' : |B i| ≤ ∑ j ∈ Finset.range (k+1), |B j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hu : ‖iteratedFDeriv ℝ i F (L • x)‖ ≤ C :=
    hb.trans ((le_abs_self _).trans (hb'.trans (le_add_of_nonneg_left zero_le_one)))
  have hc := mul_nonneg (cost_pos hm hw hL).le (pow_nonneg hL.le i)
  change ‖iteratedFDeriv ℝ i (fun y => cost m w L • F (L • y)) x‖ ≤ _
  rw [Zoom.iterated_rescale _ _ h.1.1, norm_smul, Real.norm_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left hu hc).trans_eq ?_
  unfold cost
  ring

/-- The packet is supported between the first scale and the final scale.
No separation of the individual supports is required. -/
theorem Template.packet_bounds (h : Template η F) (hη : η ∈ Ioc (0 : ℝ) 1)
    {l N : ℕ} (x : Point) (hx : Insert.packet m F l N x ≠ 0) :
    (2 : ℝ)⁻¹ ≤ scale l N N * ‖x‖ ∧ scale l N 0 * ‖x‖ ≤ 2 := by
  have hs : Monotone (scale l N) := by
    intro i j hij
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.mul_le_mul_left l (Nat.add_le_add_left hij N))
  rw [Insert.packet, Finset.sum_apply] at hx
  obtain ⟨j,hj,hxj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hr := h.produce_ring (m := m) (w := (N:ℝ)⁻¹) hη (scale_pos l N j) x hxj
  exact ⟨hr.1.trans (mul_le_mul_of_nonneg_right
      (hs (Finset.mem_range.mp hj).le) (norm_nonneg _)),
    (mul_le_mul_of_nonneg_right (hs (Nat.zero_le j)) (norm_nonneg _)).trans hr.2⟩

/-- A closed ball that is disjoint from every layer, including when the
dilation step vanishes. -/
theorem Template.packet_dead (h : Template η F) (hη : η ∈ Ioc (0 : ℝ) 1)
    {l N : ℕ} : Dead ((1/4) / scale l N N) (Insert.packet m F l N) := by
  intro x hx
  by_contra hn
  have hbig := (h.packet_bounds hη x hn).1
  have hsmall := (le_div_iff₀ (scale_pos l N N)).mp hx
  rw [mul_comm] at hsmall
  exact (by norm_num : ¬ ((2:ℝ)⁻¹ ≤ 1/4)) (hbig.trans hsmall)

/-- A finite initial packet has compact support, retains both symmetries
and has a genuine open neighborhood of vanishing at the origin. -/
theorem Template.packet (h : Template η F) (hm : Enhanced m) (he : 0 < η) (hle : η ≤ 1)
    {l N : ℕ} (hN : 0 < N) :
    Rapid (Insert.packet m F l N) ∧ OddOdd (Insert.packet m F l N) ∧
    agrees (Insert.packet m F l N) ∧ HasCompactSupport (Insert.packet m F l N) ∧
    (∃ r : ℝ, 0 < r ∧ Dead r (Insert.packet m F l N)) ∧
    ∀ x, Insert.packet m F l N x ≠ 0 → scale l N 0 * ‖x‖ ≤ 2 := by
  have hη : η ∈ Ioc (0 : ℝ) 1 := ⟨he,hle⟩
  have hw : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hN)
  have hp (j : ℕ) := h.produce hm he hle hw (scale_pos l N j)
  have hb (x : Point) (hx : Insert.packet m F l N x ≠ 0) := (h.packet_bounds hη x hx).2
  have hc := compact_outer (scale_pos l N 0) hb
  have hd : ContDiff ℝ ∞ (Insert.packet m F l N) := by
    rw [show Insert.packet m F l N = fun x => ∑ j ∈ Finset.range N, patch m F l N j x by
      funext x; rw [Insert.packet, Finset.sum_apply]]
    exact ContDiff.sum (f := patch m F l N) fun j _ => (hp j).1.1
  refine ⟨rapid_of_smooth_compact hd hc, ?_, ?_, hc,
    ⟨(1/4) / scale l N N, div_pos (by norm_num) (scale_pos l N N), h.packet_dead hη⟩, hb⟩
  · intro x y
    simp only [Insert.packet, Finset.sum_apply, ← Finset.sum_neg_distrib]
    exact ⟨Finset.sum_congr rfl fun j _ => ((hp j).2.1 x y).1,
      Finset.sum_congr rfl fun j _ => ((hp j).2.1 x y).2⟩
  · intro x
    rw [Insert.packet, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_nonneg fun j _ => (hp j).2.2.1 x

end LogEuler.Plane.Rough.Insert

