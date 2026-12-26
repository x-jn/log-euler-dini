/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RatePassage
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-! Summable errors between consecutive smooth solutions. The leading term in
the velocity estimate is a telescoping central strain increment. Its tail is
small only on time intervals separated from zero. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {a T b c : ℝ} {δ : ℕ → ℝ} {g : ℕ → History} {v : ℕ → Wind}
  {p : ℕ → ℝ → ℝ}

namespace Steps

def cost (δ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, δ i

@[simp] theorem cost_zero (δ : ℕ → ℝ) : cost δ 0 = 0 := by simp [cost]

theorem cost_succ (δ : ℕ → ℝ) (n : ℕ) : cost δ (n+1) = cost δ n + δ n :=
  Finset.sum_range_succ _ _

theorem cost_le (hδ : Summable δ) (h0 : ∀ i, 0 ≤ δ i) (n : ℕ) :
    cost δ n ≤ ∑' i, δ i :=
  hδ.sum_le_tsum _ fun i _ => h0 i

theorem cost_nonneg (h0 : ∀ i, 0 ≤ δ i) (n : ℕ) : 0 ≤ cost δ n :=
  Finset.sum_nonneg fun i _ => h0 i

private theorem cost_cauchy (hδ : Summable δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, cost δ n - cost δ j ≤ ε := by
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hδ.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨N,fun n hn j hj => ?_⟩
  have he : dist (cost δ n) (cost δ j) < ε := hN n hn j hj
  rw [Real.dist_eq] at he
  exact (le_abs_self _).trans he.le

theorem xsum (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n))
    {s : ℝ} (hs : s ∈ Icc 0 T) {j n : ℕ} (hj : j ≤ n) :
    XBound a (g n s-g j s) (cost δ n - cost δ j) := by
  induction n, hj using Nat.le_induction with
  | base => rw [sub_self (cost δ j)]; exact XBound.sub_self a _
  | succ n _ ih =>
    rw [cost_succ]
    exact ((hx n s hs).triangle ih).mono (by linarith)

theorem x_cauchy (hδ : Summable δ)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ s ∈ Icc 0 T,
      XBound a (g n s-g j s) ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := cost_cauchy hδ ε hε
  refine ⟨N, fun n hn j hj s hs => ?_⟩
  rcases le_total j n with hl|hl
  · exact (xsum hx hs hl).mono (hN n hn j hj)
  · exact (xsum hx hs hl).symm.mono (hN j hj n hn)

theorem x_bound (ht : 0 < T) (hδ : Summable δ)
    (h0 : ∀ s ∈ Icc 0 T, g 0 s = 0)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n)) :
    ∀ n, ∀ s ∈ Icc 0 T, XBound a (g n s) (∑' i, δ i) := by
  have hd (n : ℕ) := (hx n 0 ⟨le_rfl,ht.le⟩).nonneg
  intro n s hs
  have h := xsum hx hs (Nat.zero_le n)
  rw [h0 s hs,sub_zero,cost_zero,sub_zero] at h
  exact h.mono (cost_le hδ hd n)

private theorem one_mono {w : VectorField} (hw : OneBound w b) (h : b ≤ c) :
    OneBound w c := ⟨fun x => (hw.1 x).trans h,fun x => (hw.2 x).trans h⟩

private theorem one_triangle {w x y : VectorField} (hw : Differentiable ℝ w)
    (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (h₁ : OneBound (w-x) b) (h₂ : OneBound (x-y) c) : OneBound (w-y) (b+c) := by
  rw [← sub_add_sub_cancel w x y]
  refine ⟨fun z => ?_,fun z => ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (h₁.1 z) (h₂.1 z))
  · rw [fderiv_add ((hw z).sub (hx z)) ((hx z).sub (hy z))]
    exact (norm_add_le _ _).trans (add_le_add (h₁.2 z) (h₂.2 z))

theorem velocity_sum (hd : ∀ n, ∀ s ∈ Ioc 0 T, Differentiable ℝ (v n s))
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n))
    {s : ℝ} (hs : s ∈ Ioc 0 T) {j n : ℕ} (hj : j ≤ n) :
    OneBound (v n s-v j s) (p n s-p j s+(cost δ n-cost δ j)) := by
  induction n, hj using Nat.le_induction with
  | base =>
    rw [sub_self,sub_self,sub_self,add_zero]
    exact ⟨fun x => by simp,fun x => by simp⟩
  | succ n _ ih =>
    rw [cost_succ]
    exact one_mono (one_triangle (hd _ s hs) (hd _ s hs) (hd _ s hs)
      (hu n s hs) ih) (by linarith)

private theorem strain_cauchy (h : Increments p T) (ht : 0 < T) (hb : 0 < b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ s ∈ Icc b T, p n s - p j s ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (h.uniform ht hb) _ (half_pos hε))
  refine ⟨N,fun n hn j hj s hs => ?_⟩
  have h₁ := hN n hn s hs
  have h₂ := hN j hj s hs
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  linarith

theorem velocity_cauchy (h : Increments p T) (ht : 0 < T) (hδ : Summable δ)
    (hd : ∀ n, ∀ s ∈ Ioc 0 T, Differentiable ℝ (v n s))
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n)) :
    ∀ b ∈ Ioc 0 T, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N,
      ∀ s ∈ Icc b T, OneBound (v n s-v j s) ε := by
  intro b hb ε hε
  obtain ⟨N,hN⟩ := strain_cauchy h ht hb.1 _ (half_pos hε)
  obtain ⟨M,hM⟩ := cost_cauchy hδ _ (half_pos hε)
  have aux (n : ℕ) (hn : max N M ≤ n) (j : ℕ) (hj : max N M ≤ j) (hl : j ≤ n)
      (s : ℝ) (hs : s ∈ Icc b T) : OneBound (v n s-v j s) ε := by
    have hs' : s ∈ Ioc 0 T := ⟨hb.1.trans_le hs.1,hs.2⟩
    refine one_mono (velocity_sum hd hu hs' hl) ?_
    exact (add_le_add (hN n (le_of_max_le_left hn) j (le_of_max_le_left hj) s hs)
      (hM n (le_of_max_le_right hn) j (le_of_max_le_right hj))).trans_eq (add_halves ε)
  refine ⟨max N M,fun n hn j hj s hs => ?_⟩
  rcases le_total j n with hl|hl
  · exact aux n hn j hj hl s hs
  · simpa only [neg_sub] using (aux j hj n hn hl s hs).neg

theorem velocity_bound (h : Increments p T) (hδ : Summable δ) (hd0 : ∀ n, 0 ≤ δ n)
    (hd : ∀ n, ∀ s ∈ Ioc 0 T, Differentiable ℝ (v n s))
    (h0 : ∀ s ∈ Ioc 0 T, v 0 s = 0)
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n)) :
    ∀ n, ∀ s ∈ Ioc 0 T, ∀ x, ‖fderiv ℝ (v n s) x‖ ≤ p n s + ∑' i, δ i := by
  intro n s hs x
  have hi := velocity_sum hd hu hs (Nat.zero_le n)
  rw [h0 s hs,sub_zero,h.2.1 s ⟨hs.1.le,hs.2⟩,sub_zero,cost_zero,sub_zero] at hi
  exact (hi.2 x).trans (add_le_add le_rfl (cost_le hδ hd0 n))

/-- The same spatial neighborhood is used for each single insertion. -/
theorem axis_compare (hδ : Summable δ) (hd0 : ∀ n, 0 ≤ δ n)
    (haxis : ∀ n, ∀ y ∈ Ioc (0:ℝ) 1,
      (v n 0 (0,y)).2 / y ≤ (v (n+1) 0 (0,y)).2 / y + δ n) :
    ∀ n, ∀ᶠ y in 𝓝[>] 0, ∀ᶠ k in atTop,
      (v n 0 (0,y)).2 / y ≤ (v k 0 (0,y)).2 / y + ∑' i, δ i := by
  intro n
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with y hy
  have aux (k : ℕ) (hk : n ≤ k) :
      (v n 0 (0,y)).2 / y ≤ (v k 0 (0,y)).2 / y + (cost δ k-cost δ n) := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      rw [cost_succ]
      linarith only [ih,haxis k y hy]
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (aux k hk).trans (add_le_add le_rfl ((sub_le_self _ (cost_nonneg hd0 n)).trans
    (cost_le hδ hd0 k)))

end Steps
end LogEuler.Plane.Rough
