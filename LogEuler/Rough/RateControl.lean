/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateInsertion
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform subcritical coefficient of the singular strain on the finite
approximations. No bound on the number of insertions enters. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a T : ℝ} {p : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
  {f : ℕ → Field} {g : ℕ → History} {v : ℕ → Wind}

theorem Increments.le_peak (h : Increments p T) (ht : 0 < T)
    {s : ℝ} (hs : s ∈ Ioc 0 T) (n : ℕ) : p n s ≤ peak p s := by
  have hp : Monotone (fun j => p j s) :=
    monotone_nat_of_le_succ fun j => sub_nonneg.mp
      (h.2.2.choose_spec.2 j s ⟨hs.1.le,hs.2⟩).1
  have hlim : Tendsto (fun j => p j s) atTop (𝓝 (peak p s)) :=
    (h.uniform ht hs.1).tendsto_at ⟨le_rfl,hs.2⟩
  exact ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun _ hj => hp hj)

/-- The half-limit gives a common estimate for the full family at all positive
times. The exponent 3/4 can be replaced by any number strictly above 1/2. -/
theorem Increments.positive_cap (h : Increments p T) (ht : 0 < T)
    {b : ℝ} (hb : 1/2 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ s ∈ Ioc 0 T, p n s ≤ C+b/s := by
  have he : ∀ᶠ s in 𝓝[>] 0, s * peak p s ≤ b := (h.half ht).eventually_le_const hb
  obtain ⟨d,hd,hsmall⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp he
  have hc : ContinuousOn (peak p) (Icc d T) :=
    (h.uniform ht hd).continuousOn (Eventually.of_forall
      (fun n => (h.1 n).mono (Icc_subset_Icc_left hd.le))).frequently
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|K|, abs_nonneg _, fun n s hs => (h.le_peak ht hs n).trans ?_⟩
  rcases lt_or_ge s d with hl|hl
  · have hl' : peak p s ≤ b/s :=
      (le_div_iff₀ hs.1).mpr ((mul_comm _ _).trans_le (hsmall (show s ∈ Ioo 0 d from ⟨hs.1,hl⟩)))
    exact hl'.trans (le_add_of_nonneg_left (abs_nonneg _))
  · have hk : peak p s ≤ |K| :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
        ((hK s ⟨hl,hs.2⟩).trans (le_abs_self _)))
    exact hk.trans (le_add_of_nonneg_right
      (div_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hb.le) hs.1.le))

/-- A bounded velocity and an integrable-over-positive-subslabs derivative
majorant follow from the same one-step estimates as the passage theorem. -/
theorem Increments.speed_and_strain (h : Increments p T)
    (hm : ∃ r : ℝ, 0 ≤ r ∧ (m = logPower r ∨ m = doublePower r))
    (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hf : f 0 = 0)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n))
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n))
    (hδ : Summable δ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ n, ∀ s ∈ Icc 0 T, ∀ x, ‖v n s x‖ ≤ B) ∧
      (∀ n, ∀ s ∈ Ioc 0 T, ∀ x y,
        ‖v n s x - v n s y‖ ≤ (C+(3/4)/s) * ‖x-y‖) := by
  have ht := (hs 0).1
  have hd0 (n : ℕ) := (hx n 0 ⟨le_rfl,ht.le⟩).nonneg
  have hcost : 0 ≤ ∑' i, δ i := tsum_nonneg hd0
  have hd (n : ℕ) (s : ℝ) (hs' : s ∈ Ioc 0 T) : Differentiable ℝ (v n s) := by
    have hcs : ContDiff ℝ ∞ (v n s) := (hs n).2.2.2.1.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨⟨hs'.1.le,hs'.2⟩,mem_univ _⟩)
    exact hcs.differentiable (by simp)
  have hzero := Steps.empty_level hs hf
  have hg := Steps.x_bound ht hδ (fun s hs => (hzero s hs).1) hx
  have hv := Steps.velocity_bound h hδ hd0 hd (fun s hs => (hzero s ⟨hs.1.le,hs.2⟩).2) hu
  obtain ⟨K,hK,hvk⟩ := velocity_bound_of hm
  obtain ⟨C,hC,hp⟩ := h.positive_cap ht (by norm_num : (1:ℝ)/2 < 3/4)
  refine ⟨K * ∑' i, δ i,C + ∑' i, δ i,mul_nonneg hK.le hcost, add_nonneg hC hcost,
    fun n s ht => (hvk (hg n s ht) ((hs n).2.2.2.2.2 s ht).2.1).2, ?_⟩
  intro n s hs' x y
  have hder (z : Point) : ‖fderiv ℝ (v n s) z‖ ≤ C+(∑' i, δ i)+(3/4)/s :=
    (hv n s hs' z).trans (by linarith only [hp n s hs'])
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd n s hs' z) (fun z _ => hder z) (mem_univ y) (mem_univ x)

end LogEuler.Plane.Rough
