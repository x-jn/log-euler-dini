/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PullPair
public import LogEuler.Rough.Compose
public import LogEuler.Rough.Solution
public import LogEuler.Rough.FieldCauchy
import Mathlib.Analysis.Calculus.FDeriv.Add
public import LogEuler.Tail.Core
import all LogEuler.Tail.HeatSize

/-!
# Recovering spatial derivatives from their Lagrangian values

For a single smooth flow, the inverse Lipschitz bound and the path of the
origin transfer a polynomial weight to label space. No common weighted
derivative bound across the different initial data is required.
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

open Saddle Picard.Tail

section Single

variable {m : ℝ → ℝ} {f : Field} {θ : History} {u : Wind} {T : ℝ} {Φ : Flow}

private theorem label_weight (hT : 0 < T) (hΦ : Tracks u T Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ x, 1+‖x‖ ≤ C * (1+‖Φ 0 x t‖) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  obtain ⟨L,hL,hLip⟩ := hΦ.2.2
  have hL0 := zero_le_one.trans hL
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hΦ.1 0 h0 0).1.1
  refine ⟨1 + L * (1 + |B|), by positivity, fun t ht x => ?_⟩
  have h := hLip t ht 0 h0 (Φ 0 x t) (Φ 0 0 t)
  rw [hΦ.2.1 0 h0 t ht 0 h0 x, hΦ.2.1 0 h0 t ht 0 h0 0,
    (hΦ.1 0 h0 x).2,(hΦ.1 0 h0 0).2,sub_zero] at h
  have hy := (norm_sub_le (Φ 0 x t) (Φ 0 0 t)).trans
    (add_le_add le_rfl ((hB t ht).trans (le_abs_self _)))
  have hz := h.trans (mul_le_mul_of_nonneg_left hy hL0)
  linarith only [hz, norm_nonneg (Φ 0 x t), hL0,
    mul_nonneg (mul_nonneg hL0 (abs_nonneg B)) (norm_nonneg (Φ 0 x t))]

private theorem label_majorant (h : Closed m f T θ u) (hΦ : Tracks u T Φ) (i : ℕ) :
    ∃ G : Field, Integrable G ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖pullJet i θ Φ t x‖ ≤ G x := by
  obtain ⟨C,hC,hw⟩ := label_weight h.1 hΦ
  obtain ⟨A,hA⟩ := h.2.2.2.2.1 4 i
  refine ⟨fun x => (C^4*A)*weight x, unit_weight_integrable.const_mul _, fun t ht x => ?_⟩
  change ‖pullJet i θ Φ t x‖ ≤ (C^4*A)*weight x
  rw [Picard.Tail.weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hw t ht x) 4)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA t ht _) (by positivity)

theorem pullJet_tight (h : Closed m f T θ u) (hΦ : Tracks u T Φ) (i : ℕ) :
    (∀ t ∈ Icc 0 T, Integrable (pullJet i θ Φ t)) ∧ TightL1On (Icc 0 T) (pullJet i θ Φ) := by
  obtain ⟨G,hG,hb⟩ := label_majorant h hΦ i
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (pullJet i θ Φ t) := by
    have hc : Continuous (pullJet i θ Φ t) :=
      (pullJet_continuous h hΦ i).comp_continuous (f := fun x => (t,x))
        (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
    exact hG.mono' hc.aestronglyMeasurable (Eventually.of_forall (hb t ht))
  refine ⟨hi,fun ε hε => ?_⟩
  obtain ⟨R,hR,ht⟩ := TightL1On.const (s := Icc 0 T) hG ε hε
  refine ⟨R,hR,fun t hts => ?_⟩
  exact (integral_mono (hi t hts).norm.integrableOn hG.norm.integrableOn
    (fun x => (hb t hts x).trans (le_abs_self _))).trans (ht t hts)

end Single

section Family

variable {m : ℝ → ℝ} {f : ℕ → Field} {θ : ℕ → History} {u : ℕ → Wind} {T : ℝ}
  {Φ : ℕ → Flow}

/-- An arbitrary spatial order can be restored to physical space as soon
as its pullbacks are L¹ Cauchy and the inverse maps are uniformly Cauchy. -/
theorem physical_of_pull (h : ∀ n, Closed m (f n) T (θ n) (u n))
    (hΦ : ∀ n, Tracks (u n) T (Φ n)) (hA : ∀ n, Area (Φ n) T)
    (hx : UniMapCauchy (Icc 0 T) (fun n t x => Φ n t x 0)) {i : ℕ}
    (hc : UniL1Cauchy (Icc 0 T) (fun n => pullJet i (θ n) (Φ n))) :
    UniL1Cauchy (Icc 0 T) (fun n t => iteratedFDeriv ℝ i (θ n t)) := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (h 0).1.le
  have ht (n : ℕ) := pullJet_tight (h n) (hΦ n) i
  have hu (n : ℕ) := LocalUniformOn.of_continuousOn isCompact_Icc
    (pullJet_continuous (h n) (hΦ n) i)
  have hm (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      MeasurePreserving (fun x => Φ n t x 0) volume volume :=
    Dipole.pull_meas (hΦ n) (hA n) ht h₀
  have hp := hc.comp_preserving (fun n => (ht n).1) hu (fun n => (ht n).2) hm hx
  intro ε hε
  obtain ⟨N,hN⟩ := hp ε hε
  refine ⟨N,fun n hn j hj t hts => ?_⟩
  have he (k : ℕ) (x : Point) : Φ k 0 (Φ k t x 0) t = x :=
    ((hΦ k).2.1 t hts 0 h₀ t hts x).trans ((hΦ k).1 t hts x).2
  simpa only [Function.comp_apply,pullJet,he] using hN n hn j hj t hts

theorem physical_sob_of_pull (h : ∀ n, Closed m (f n) T (θ n) (u n))
    (hΦ : ∀ n, Tracks (u n) T (Φ n)) (hA : ∀ n, Area (Φ n) T)
    (hx : UniMapCauchy (Icc 0 T) (fun n t x => Φ n t x 0))
    (hc : ∀ i : ℕ, i ≤ 2 → UniL1Cauchy (Icc 0 T) (fun n => pullJet i (θ n) (Φ n))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      SobBound (θ n t - θ j t) ε := by
  intro ε hε
  have hs (i : ℕ) (hi : i ≤ 2) := physical_of_pull h hΦ hA hx (hc i hi) ε hε
  obtain ⟨N₀,h₀⟩ := hs 0 (by decide)
  obtain ⟨N₁,h₁⟩ := hs 1 (by decide)
  obtain ⟨N₂,h₂⟩ := hs 2 le_rfl
  refine ⟨max N₀ (max N₁ N₂),fun n hn j hj t ht => ?_⟩
  have hr := ((h n).rapid_at ht).sub ((h j).rapid_at ht)
  have hd (i : ℕ) (hi : i ≤ 2) :
      (∫ x, ‖iteratedFDeriv ℝ i (θ n t - θ j t) x‖) ≤ ε := by
    rw [iteratedFDeriv_sub (((h n).rapid_at ht).1.of_le (by simp))
      (((h j).rapid_at ht).1.of_le (by simp))]
    interval_cases i
    · exact h₀ n (by omega) j (by omega) t ht
    · exact h₁ n (by omega) j (by omega) t ht
    · exact h₂ n (by omega) j (by omega) t ht
  exact sobBound_of_rapid hr (by simpa only [norm_iteratedFDeriv_zero] using hd 0 (by decide))
    (by simpa only [norm_iteratedFDeriv_one] using hd 1 (by decide))
    (by simpa only [sob_norm_two] using hd 2 le_rfl)

end Family

variable {p a b T : ℝ} {f : ℕ → Field} {θ : ℕ → History} {u : ℕ → Wind} {Φ : ℕ → Flow}

/-- Recover both fields. The inverse maps used here are the inverses of
the same maps that occur in the material jet estimate. -/
theorem double_x_of_pull (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hΦ : ∀ n, Tracks (u n) T (Φ n))
    (hf : ∀ n, XBound a (f n) b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, XBound a (f n - f j) ε)
    (hpull : ∀ i : ℕ, i ≤ 2 → UniL1Cauchy (Icc 0 T) (fun n => pullJet i (θ n) (Φ n))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t - θ j t) ε ∧ OneBound (u n t - u j t) ε := by
  have hA (n : ℕ) := double_area hp (hpa.trans ha) (h n) (hΦ n)
  have hl (n : ℕ) : (∫ x, |f n x|) ≤ b := by
    simpa only [Real.norm_eq_abs] using (hf n).l1.2
  have hc' (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N,
      ModBound a (f n - f j) δ ∧ (∫ x, |f n x-f j x|) ≤ δ := by
    obtain ⟨N,hN⟩ := hc δ hδ
    refine ⟨N,fun n hn j hj => ⟨(hN n hn j hj).2.1, ?_⟩⟩
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hN n hn j hj).l1.2
  have hx : UniMapCauchy (Icc 0 T) (fun n t x => Φ n t x 0) := by
    intro ε hε
    obtain ⟨δ,hδ,hpair⟩ := pair_flow hp hpa ha b T hε
    obtain ⟨N,hN⟩ := hc' δ hδ
    refine ⟨N,fun n hn j hj t ht x => ?_⟩
    obtain ⟨hd,hi⟩ := hN n hn j hj
    exact (hpair (h n) (h j) (hf n).2.1 (hf j).2.1 (hl n) (hl j)
      (hΦ n) (hA n) (hΦ j) (hA j) hd.1 hi t ht x).2
  intro ε hε
  obtain ⟨N,hN⟩ := physical_sob_of_pull h hΦ hA hx hpull ε hε
  obtain ⟨M,hM⟩ := field_cauchy_of_inverse hp hpa ha h (fun n => (hf n).2.1)
    hl hc' hΦ hA hx ε hε
  refine ⟨max N M,fun n hn j hj t ht => ?_⟩
  have hs := hN n (le_of_max_le_left hn) j (le_of_max_le_left hj) t ht
  obtain ⟨hm,_,hu⟩ := hM n (le_of_max_le_right hn) j (le_of_max_le_right hj) t ht
  have hr := ((h n).rapid_at ht).sub ((h j).rapid_at ht)
  refine ⟨(xBound_iff_of_rapid hr).mpr ⟨hm,hs⟩, fun x => (hu x).1, fun x => ?_⟩
  have hd (k : ℕ) : Differentiable ℝ (u k t) :=
    (((h k).2.2.2.2.2 t ht).2.1.smooth_of_bound (SymbolBound.doublePower_bound hp)
      ((h k).rapid_at ht).moments).differentiable (by simp)
  rw [fderiv_sub (hd n x) (hd j x)]
  exact (hu x).2

end LogEuler.Plane.Rough
