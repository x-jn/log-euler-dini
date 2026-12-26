/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Evolve
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Data.Nat.Choose.Sum

/-! Pointwise transport estimates for all spatial derivatives on the interior of a slab. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → Point → E} {u : ℝ → Point → Point} {T t L A B G : ℝ}

private theorem norm_material_iso {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E ≃ₗᵢ[ℝ] V) (F : ℝ → Point → E) (u : ℝ → Point → Point) (t : ℝ) (x : Point) :
    ‖material (fun s y => e (F s y)) u t x‖ = ‖material F u t x‖ := by
  change ‖fderiv ℝ (e ∘ Function.uncurry F) (t,x) (1,u t x)‖ = _
  rw [e.comp_fderiv]
  exact e.norm_map _

private theorem smooth_material
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (ht : t ∈ Ioo 0 T) : ContDiff ℝ ∞ (material F u t) := by
  have hd : ContDiff ℝ ∞ (fun y => fderiv ℝ (Function.uncurry F) (t,y)) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have hs : ContDiffAt ℝ ∞ (Function.uncurry F) (t,x) :=
      hF.contDiffAt (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem)
    exact (hs.fderiv_right (m := ∞) (by simp)).comp x (f := fun y => (t,y)) (by fun_prop)
  exact hd.clm_apply ((contDiff_const (c := (1:ℝ))).prodMk
    (smooth_time_slice hu (Ioo_subset_Icc_self ht)))

private theorem comp_bound {f : Point → Point →L[ℝ] E} {g : Point → Point →L[ℝ] Point}
    {k : ℕ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : Point) (hL : 0 < L) (hA : 0 ≤ A)
    (h₁ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ A * L^i)
    (h₂ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g x‖ ≤ B * L^i) :
    ‖iteratedFDeriv ℝ k (fun y => (f y).comp (g y)) x‖ ≤ 2^k * A * B * L^k := by
  let C := ContinuousLinearMap.compL ℝ Point Point E
  refine (C.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg x (n := k)
    (by simp) (ContinuousLinearMap.norm_compL_le ℝ Point Point E)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (A * B * L^k) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik := Finset.mem_range_succ_iff.mp hi
      calc
        _ ≤ (k.choose i : ℝ) * (A * L^i) * (B * L^(k-i)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (h₁ i hik) (by positivity))
            (h₂ _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
        _ = _ := by
          have he : L^i * L^(k-i) = L^k := by rw [← pow_add, Nat.add_sub_of_le hik]
          rw [← he]
          ring
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring

/-- Each spatial differentiation introduces one composition with the velocity
gradient. The binomial sums over all such terms total exactly `2^k - 1`.
The bound is local to the particle and independent of the value of the velocity. -/
theorem material_bound_sharp (k : ℕ)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (ht : t ∈ Ioo 0 T) (x : Point) (hL : 0 < L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (h₁ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (F t) x‖ ≤ A * L^i)
    (h₂ : ∀ i ≤ k, 1 ≤ i → ‖iteratedFDeriv ℝ i (u t) x‖ ≤ B * L^(i-1))
    (h₃ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (material F u t) x‖ ≤ G * L^i) :
    ‖material (fun s => iteratedFDeriv ℝ k (F s)) u t x‖ ≤
      (G + (2^k - 1) * A * B) * L^k := by
  induction k generalizing E A G with
  | zero =>
    have he : ‖material (fun s => iteratedFDeriv ℝ 0 (F s)) u t x‖ =
        ‖material F u t x‖ :=
      norm_material_iso (continuousMultilinearCurryFin0 ℝ Point E).symm F u t x
    rw [he]
    simpa using h₃ 0 le_rfl
  | succ k ih =>
    let D (s : ℝ) := fderiv ℝ (F s)
    let V := fderiv ℝ (u t)
    have hT : 0 < T := ht.1.trans ht.2
    have hD := smooth_space hT hF
    have hf : ContDiff ℝ ∞ (D t) := smooth_time_slice hD (Ioo_subset_Icc_self ht)
    have hv : ContDiff ℝ ∞ V :=
      smooth_time_slice (smooth_space hT hu) (Ioo_subset_Icc_self ht)
    have hm : ContDiff ℝ ∞ (fderiv ℝ (material F u t)) :=
      (smooth_material hF hu ht).fderiv_right (by simp)
    have hdf (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i (D t) x‖ ≤ A * L * L^i := by
      rw [show D t = fderiv ℝ (F t) from rfl, norm_iteratedFDeriv_fderiv]
      refine (h₁ _ (Nat.succ_le_succ hi)).trans_eq ?_
      rw [pow_succ]
      ring
    have hdv (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i V x‖ ≤ B * L^i := by
      rw [show V = fderiv ℝ (u t) from rfl, norm_iteratedFDeriv_fderiv]
      exact h₂ _ (Nat.succ_le_succ hi) (Nat.succ_pos i)
    have hdm (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i (material D u t) x‖ ≤
        (G + 2^k * A * B) * L * L^i := by
      have he : material D u t =
          fderiv ℝ (material F u t) - (fun y => (D t y).comp (V y)) :=
        funext (material_space hF hu ht)
      rw [he, iteratedFDeriv_sub (hm.of_le (by simp))
        ((hf.clm_comp hv).of_le (by simp)), Pi.sub_apply]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_iteratedFDeriv_fderiv]
      have hp := comp_bound (k := i) hf hv x hL (mul_nonneg hA hL.le)
        (fun j hj => hdf j (hj.trans hi)) (fun j hj => hdv j (hj.trans hi))
      have hp' : 2^i * (A*L) * B * L^i ≤ 2^k * (A*L) * B * L^i := by
        gcongr
        norm_num
      refine (add_le_add (h₃ _ (Nat.succ_le_succ hi)) (hp.trans hp')).trans_eq ?_
      rw [pow_succ]
      ring
    let e := (continuousMultilinearCurryRightEquiv' ℝ k Point E).symm
    have he : (fun s => iteratedFDeriv ℝ (k+1) (F s)) =
        fun s y => e (iteratedFDeriv ℝ k (D s) y) :=
      funext fun s => funext fun y => iteratedFDeriv_succ_eq_comp_right
    have hn : ‖material (fun s y => e (iteratedFDeriv ℝ k (D s) y)) u t x‖ =
        ‖material (fun s => iteratedFDeriv ℝ k (D s)) u t x‖ :=
      norm_material_iso e (fun s => iteratedFDeriv ℝ k (D s)) u t x
    rw [he, hn]
    refine (ih (F := D) (A := A*L) (G := (G + 2^k * A * B) * L) hD
      (by positivity) (by positivity) hdf
      (fun i hi => h₂ i (hi.trans (Nat.le_succ k))) hdm).trans_eq ?_
    rw [pow_succ, pow_succ]
    ring

/-- A convenient power-of-two bound uniform in the order, including order zero. -/
theorem material_bound (k : ℕ)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (ht : t ∈ Ioo 0 T) (x : Point) (hL : 0 < L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (h₁ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (F t) x‖ ≤ A * L^i)
    (h₂ : ∀ i ≤ k, 1 ≤ i → ‖iteratedFDeriv ℝ i (u t) x‖ ≤ B * L^(i-1))
    (h₃ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (material F u t) x‖ ≤ G * L^i) :
    ‖material (fun s => iteratedFDeriv ℝ k (F s)) u t x‖ ≤
      (G + 2^k * A * B) * L^k := by
  refine (material_bound_sharp k hF hu ht x hL hA hB hG h₁ h₂ h₃).trans ?_
  gcongr
  exact sub_le_self _ zero_le_one

end LogEuler.Plane.Rough.Insert
