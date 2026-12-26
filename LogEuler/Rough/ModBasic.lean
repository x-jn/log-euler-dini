/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm

/-! Elementary bounds for the dyadic weighted Dini series. Each use of an
oscillation supremum from below supplies a uniform bound on the field. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace LogEuler.Plane.Rough

variable {a b c : ℝ} {f g : Field}

theorem log_weight_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ log (exp 1 + x) := by
  simpa only [log_exp] using log_le_log (exp_pos 1) (le_add_of_nonneg_right hx)

theorem wt_pos (a : ℝ) (j : ℕ) : 0 < wt a j :=
  rpow_pos_of_pos (zero_lt_one.trans_le (log_weight_ge_one (Nat.cast_nonneg j))) _

theorem wt_ge_one (ha : 0 ≤ a) (j : ℕ) : 1 ≤ wt a j :=
  one_le_rpow (log_weight_ge_one (Nat.cast_nonneg j)) ha

theorem wt_mono (ha : 0 ≤ a) : Monotone (wt a) := by
  intro i j hij
  exact rpow_le_rpow (zero_le_one.trans (log_weight_ge_one (Nat.cast_nonneg i)))
    (log_le_log (by positivity) (add_le_add_right (Nat.cast_le.mpr hij) _)) ha

theorem parts_nonneg (a : ℝ) (f : Field) (j : ℕ) : 0 ≤ parts a f j :=
  mul_nonneg (wt_pos a j).le (Zoom.osc_nonneg f j)

theorem ModBound.nonneg (hf : ModBound a f b) : 0 ≤ b :=
  (abs_nonneg _).trans (hf.1 0)

theorem ModBound.mono (hf : ModBound a f b) (h : b ≤ c) : ModBound a f c :=
  ⟨fun x => (hf.1 x).trans h,hf.2.1,hf.2.2.trans h⟩

theorem ModBound.of_le_exp (hf : ModBound a f b) (hc : c ≤ a) : ModBound c f b := by
  have hl (j : ℕ) : parts c f j ≤ parts a f j :=
    mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le (log_weight_ge_one (Nat.cast_nonneg j)) hc)
      (Zoom.osc_nonneg f j)
  have hs := Summable.of_nonneg_of_le (parts_nonneg c f) hl hf.2.1
  exact ⟨hf.1,hs,(hs.tsum_le_tsum hl hf.2.1).trans hf.2.2⟩

theorem ModBound.parts_add_le (hf : ModBound a f b) (hg : ModBound a g c) (j : ℕ) :
    parts a (f+g) j ≤ parts a f j + parts a g j := by
  unfold parts
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (Zoom.osc_le ?_) (wt_pos _ _).le
  intro x y hxy
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (Zoom.le_osc hf.1 hxy) (Zoom.le_osc hg.1 hxy))

theorem ModBound.add (hf : ModBound a f b) (hg : ModBound a g c) :
    ModBound a (f+g) (b+c) := by
  have hi := hf.2.1.add hg.2.1
  have hs := Summable.of_nonneg_of_le (parts_nonneg a (f+g)) (hf.parts_add_le hg) hi
  refine ⟨fun x => (abs_add_le _ _).trans (add_le_add (hf.1 x) (hg.1 x)),hs,
    (hs.tsum_le_tsum (hf.parts_add_le hg) hi).trans ?_⟩
  rw [hf.2.1.tsum_add hg.2.1]
  exact add_le_add hf.2.2 hg.2.2

theorem ModBound.parts_neg_le (hf : ModBound a f b) (j : ℕ) :
    parts a (-f) j ≤ parts a f j := by
  refine mul_le_mul_of_nonneg_left (Zoom.osc_le ?_) (wt_pos _ _).le
  intro x y hxy
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact Zoom.le_osc hf.1 hxy

theorem ModBound.neg (hf : ModBound a f b) : ModBound a (-f) b := by
  have hs := Summable.of_nonneg_of_le (parts_nonneg a (-f)) hf.parts_neg_le hf.2.1
  exact ⟨fun x => by simpa using hf.1 x,hs,(hs.tsum_le_tsum hf.parts_neg_le hf.2.1).trans hf.2.2⟩

theorem ModBound.sub (hf : ModBound a f b) (hg : ModBound a g c) :
    ModBound a (f-g) (b+c) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem ModBound.parts_sub_le (hf : ModBound a f b) (hg : ModBound a g c) (j : ℕ) :
    parts a (f-g) j ≤ parts a f j + parts a g j := by
  rw [sub_eq_add_neg]
  exact (hf.parts_add_le hg.neg j).trans (add_le_add le_rfl (hg.parts_neg_le j))

theorem parts_cap (hf : ∀ z, |f z| ≤ b) (a : ℝ) (j : ℕ) :
    parts a f j ≤ wt a j * (2*b) := by
  refine mul_le_mul_of_nonneg_left (Zoom.osc_le ?_) (wt_pos _ _).le
  intro x y _
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x) (hf y))

theorem ModBound.uniformContinuous (hf : ModBound a f b) (ha : 0 ≤ a) : UniformContinuous f := by
  refine Metric.uniformContinuous_iff.mpr ?_
  intro ε hε
  obtain ⟨j,hj⟩ := (hf.2.1.tendsto_atTop_zero.eventually (gt_mem_nhds hε)).exists
  refine ⟨((2:ℝ)^j)⁻¹,by positivity,?_⟩
  intro x y hxy
  rw [dist_eq_norm] at hxy
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((Zoom.le_osc hf.1 hxy.le).trans
    (le_mul_of_one_le_left (Zoom.osc_nonneg f j) (wt_ge_one ha j))) hj

end LogEuler.Plane.Rough
