/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Stability of the weak transport identity under uniform convergence on a closed slab.
The test and its spatial derivative supply integrable majorants on the whole plane. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {T B : ℝ} {θ : History} {u : Wind} {φ : Field}

theorem Test.integrable_flux (hφ : Test φ) {t : ℝ} (hc : Continuous (θ t))
    (hu : Continuous (u t)) : Integrable (flux θ u φ t) := by
  have h : Continuous (flux θ u φ t) :=
    hc.mul ((hφ.1.continuous_fderiv (by simp)).clm_apply hu)
  refine h.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hφ.2.fderiv ℝ) ?_)
  intro x hx
  by_contra hz
  apply hx
  simp [flux, image_eq_zero_of_notMem_tsupport hz]

theorem Test.integrable_pair (hφ : Test φ) {q : Field} (hc : Continuous q) :
    Integrable (fun x => q x * φ x) :=
  (hc.mul hφ.1.continuous).integrable_of_hasCompactSupport (hφ.2.mul_left (f := q))

private theorem small_factor {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * C < ε := by
  let δ := min 1 (ε / (|C| + 1))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, min_le_left _ _, ?_⟩
  calc
    δ * C < δ * (|C| + 1) := by gcongr; linarith [le_abs_self C]
    _ ≤ ε := (le_div_iff₀ (by positivity : 0 < |C| + 1)).mp (min_le_right _ _)

private theorem uniform_integrals {F : ℕ → History} {G : History} {D : Field}
    (hD : Integrable D)
    (hF : ∀ n, ∀ t ∈ Icc 0 T, Integrable (F n t))
    (hG : ∀ t ∈ Icc 0 T, Integrable (G t))
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x, ‖F n t x - G t x‖ ≤ δ * D x) :
    TendstoUniformlyOn (fun n t => ∫ x, F n t x) (fun t => ∫ x, G t x) atTop (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hd, hd', hδ⟩ := small_factor hε (∫ x, D x)
  filter_upwards [h δ hd hd'] with n hn
  intro t ht
  rw [dist_comm, dist_eq_norm, ← integral_sub (hF n t ht) (hG t ht)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hD.const_mul δ)
    (Eventually.of_forall (hn t ht))) ?_
  rw [integral_const_mul]
  exact hδ

private theorem flux_error (D : Point →L[ℝ] ℝ) {a b δ : ℝ} {v w : Point}
    (ha : |a - b| ≤ δ) (hv : ‖v - w‖ ≤ δ) (hd : δ ≤ 1)
    (hb : |b| ≤ B) (hw : ‖w‖ ≤ B) :
    ‖a * D v - b * D w‖ ≤ δ * ((2 * |B| + 1) * ‖D‖) := by
  have hd0 := (abs_nonneg _).trans ha
  have hb' : ‖b‖ ≤ |B| := (Real.norm_eq_abs b).le.trans (hb.trans (le_abs_self _))
  have hv' : ‖v‖ ≤ |B| + 1 :=
    calc
      ‖v‖ ≤ ‖v - w‖ + ‖w‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + |B| := add_le_add (hv.trans hd) (hw.trans (le_abs_self B))
      _ = _ := add_comm _ _
  calc
    ‖a * D v - b * D w‖ = ‖(a - b) * D v + b * D (v - w)‖ := by rw [map_sub]; ring_nf
    _ ≤ ‖(a - b) * D v‖ + ‖b * D (v - w)‖ := norm_add_le _ _
    _ ≤ δ * (‖D‖ * (|B| + 1)) + |B| * (‖D‖ * δ) := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul ((Real.norm_eq_abs _).le.trans ha)
        ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv' (norm_nonneg _)))
        (norm_nonneg _) hd0)
        (mul_le_mul hb' ((D.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _) (abs_nonneg _))
    _ = _ := by ring

private theorem uniform_time_integral {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hc : ∀ n, ContinuousOn (F n) (Icc 0 T)) (hg : ContinuousOn G (Icc 0 T))
    (h : TendstoUniformlyOn F G atTop (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s in (0:ℝ)..t, F n s) atTop (𝓝 (∫ s in (0:ℝ)..t, G s)) := by
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hd, -, hδ⟩ := small_factor hε |t - 0|
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hd] with n hn
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    (((hc n).mono hs).intervalIntegrable_of_Icc ht.1)
    ((hg.mono hs).intervalIntegrable_of_Icc ht.1)]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const ?_) hδ
  intro x hx
  have hx' := uIoc_subset_uIcc hx
  rw [uIcc_of_le ht.1] at hx'
  simpa only [dist_comm (G x), dist_eq_norm] using (hn x (hs hx')).le

/-- Passing to a uniform limit on the slab requires spatial continuity, but no
convergence of derivatives or uniform spatial support of the approximants. -/
theorem transport_limit {g : ℕ → History} {v : ℕ → Wind}
    (h : ∀ n, Transport T (g n) (v n))
    (hc' : ∀ n, ∀ t ∈ Icc 0 T, Continuous (g n t))
    (hc : ∀ t ∈ Icc 0 T, Continuous (θ t) ∧ Continuous (u t))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, |θ t x| ≤ B ∧ ‖u t x‖ ≤ B)
    (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x, |g n t x - θ t x| ≤ ε)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ x, ‖v n t x - u t x‖ ≤ ε) :
    Transport T θ u := by
  intro φ hφ
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (flux θ u φ t) :=
    hφ.integrable_flux (hc t ht).1 (hc t ht).2
  have hD : Integrable (fun x => ‖fderiv ℝ φ x‖) :=
    ((hφ.1.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hφ.2.fderiv ℝ)).norm
  have hf := uniform_integrals (F := fun n => flux (g n) (v n) φ)
    (hD.const_mul (2 * |B| + 1)) (fun n => (h n φ hφ).1) hi (by
      intro δ hd hd'
      filter_upwards [hg δ hd, hv δ hd] with n hn hn'
      intro t ht x
      exact flux_error _ (hn t ht x) (hn' t ht x) hd' (hb t ht x).1 (hb t ht x).2)
  have hfn (n : ℕ) := (h n φ hφ).2.1
  have hfc := hf.continuousOn (Eventually.of_forall hfn).frequently
  refine ⟨hi, hfc, ?_⟩
  intro t ht
  have hp := uniform_integrals (F := fun n t x => g n t x * φ x)
    (G := fun t x => θ t x * φ x)
    (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2).norm
    (fun n t ht => hφ.integrable_pair (hc' n t ht))
    (fun t ht => hφ.integrable_pair (hc t ht).1) (by
      intro δ hd _
      filter_upwards [hg δ hd] with n hn
      intro s hs x
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).le.trans (hn s hs x)) (norm_nonneg _))
  have h0 : 0 ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  exact tendsto_nhds_unique ((hp.tendsto_at ht).congr'
    (Eventually.of_forall fun n => (h n φ hφ).2.2 t ht))
    ((hp.tendsto_at h0).add (uniform_time_integral hfn hfc hf ht))

end LogEuler.Plane.Rough
