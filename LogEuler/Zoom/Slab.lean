/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Core
public import LogEuler.Stability.Compare
import LogEuler.Tail.Displacement
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Uniform convergence of the constitutive law along a compactly
supported smooth Euler solution on a fixed closed slab. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom
open Picard.Tail

variable {m : ℝ → ℝ} {f : Field} {T R C : ℝ} {θ : History} {u : ℝ → Point → Point}

/-- A common finite support radius on the entire closed Euler slab. We
bound the speed from the uniform fourth spatial weight of the scalar. -/
theorem euler_box {f T θ u} (h : Closed (doublePower 0) f T θ u) (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ t x = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.exists_bound_of_continuousOn continuousOn_id
  have h₀ (x : Point) (hx : R < ‖x‖) : f x = 0 := by
    by_contra hn
    exact hx.not_ge (hR x (subset_tsupport f hn))
  obtain ⟨K, M, hM, hk, hr⟩ := euler_kernel
  obtain ⟨A, ha⟩ := h.2.2.2.2.1 4 0
  have hU : 0 ≤ |A| * M := mul_nonneg (abs_nonneg _) (zero_le_one.trans hM)
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) (x : Point) : ‖u s x‖ ≤ |A| * M := by
    have hb (z : Point) : |θ s z| ≤ |A| * weightR 1 z := by
      change |θ s z| ≤ |A| * weight z
      rw [weight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        (ha s hs z).trans (le_abs_self A)
    exact (velocity_from_weight h hk hr hs le_rfl (abs_nonneg A) hb x).2.trans_eq (mul_one _)
  refine ⟨max 1 (R + |A| * M * T), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro t ht x hx
  apply h.vanish_of_speed h₀ hu ht x
  exact lt_of_le_of_lt (by linarith [mul_le_mul_of_nonneg_left ht.2 hU])
    ((le_max_right _ _).trans_lt hx)

/-- A common radius gives uniform continuity of the scalar in the global
supremum norm. The spatial differential already has a uniform modulus by
the Schwartz bounds. -/
private theorem scalar_modulus (h : Closed (doublePower 0) f T θ u)
    (hz : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ t x = 0) {a : ℝ} (ha : 0 < a) :
    ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, dist t s < δ →
      (∀ z, |(θ t - θ s) z| ≤ a) ∧ (∀ z, ‖fderiv ℝ (θ t - θ s) z‖ ≤ a) := by
  have hc := (isCompact_Icc.prod (isCompact_closedBall (0 : Point) R)).uniformContinuousOn_of_continuous
    (h.2.2.1.continuousOn.mono (prod_mono (Subset.refl _) (subset_univ _)))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hc a ha
  obtain ⟨γ, hγ, hg⟩ := h.uniform_spatial_derivative ha
  refine ⟨min δ γ, lt_min hδ hγ, fun t ht s hs hts => ⟨fun z => ?_, fun z => ?_⟩⟩
  · rw [Pi.sub_apply]
    rcases le_or_gt ‖z‖ R with hR | hR
    · have hmem := mem_closedBall_zero_iff.mpr hR
      rw [← Real.dist_eq]
      apply le_of_lt
      apply hd (t,z) ⟨ht, hmem⟩ (s,z) ⟨hs, hmem⟩
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using (lt_min_iff.mp hts).1
    · rw [hz t ht z hR, hz s hs z hR, sub_self, abs_zero]
      exact ha.le
  · rw [fderiv_sub ((h.rapid_at ht).1.differentiable (by simp) z)
      ((h.rapid_at hs).1.differentiable (by simp) z), ← dist_eq_norm]
    exact (hg t ht s hs (lt_min_iff.mp hts).2 z).le

/-- The bound for the normalized symbols passes to the Euler limit.
Existence of each approximating velocity is essential here. -/
theorem euler_speed_one (hb : ∀ L : ℝ, 0 < L → SymbolBound (normalized m L))
    (hs : ∀ᶠ L : ℝ in atTop, SpeedOneAt (normalized m L) R C)
    (ht : ∀ {f : Field} {u : Point → Point}, Rapid f → Velocity (doublePower 0) f u →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ v, Velocity (normalized m L) f v →
        ∀ x, ‖v x - u x‖ ≤ ε ∧ ‖fderiv ℝ v x - fderiv ℝ u x‖ ≤ ε) :
    SpeedOneAt (doublePower 0) R C := by
  intro f u hu hf hz a ha h₀ h₁ x
  have he (ε : ℝ) (hε : 0 < ε) :
      ‖u x‖ ≤ C * a + ε ∧ ‖fderiv ℝ u x‖ ≤ C * a + ε := by
    obtain ⟨L, hL, hl, he⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and (hs.and (ht hf hu ε hε))).exists
    obtain ⟨v, hv, _⟩ := hf.moments.existsUnique_velocity_of_bound (hb L hL) hf.integrable
    have hn := hl hv hf hz a ha h₀ h₁ x
    have hd := he v hv x
    exact ⟨(norm_le_norm_add_norm_sub _ _).trans (add_le_add hn.1 hd.1),
      (norm_le_norm_add_norm_sub _ _).trans (add_le_add hn.2 hd.2)⟩
  exact ⟨le_of_forall_pos_le_add fun ε hε => (he ε hε).1,
    le_of_forall_pos_le_add fun ε hε => (he ε hε).2⟩

theorem speed_diff (hb : SymbolBound m) (hs : SpeedOneAt m R C)
    {g : Field} {v w : Point → Point} (hf : Rapid f) (hg : Rapid g)
    (hv : Velocity m f v) (hw : Velocity m g w)
    (hz : ∀ x, R < ‖x‖ → (f - g) x = 0)
    {a : ℝ} (ha : 0 < a)
    (hd : (∀ z, |(f - g) z| ≤ a) ∧ (∀ z, ‖fderiv ℝ (f - g) z‖ ≤ a)) (x : Point) :
    ‖v x - w x‖ ≤ C * a ∧ ‖fderiv ℝ v x - fderiv ℝ w x‖ ≤ C * a := by
  have h := hs (hv.sub hw) (hf.sub hg) hz a ha hd.1 hd.2 x
  rw [Pi.sub_apply, fderiv_sub ((hv.smooth_of_bound hb hf.moments).differentiable (by simp) x)
    ((hw.smooth_of_bound hb hg.moments).differentiable (by simp) x)] at h
  exact h

private theorem bridge {E : Type*} [NormedAddCommGroup E] {x y z w : E}
    {a ε : ℝ} (he : C * a = ε / 3) (hxy : ‖x - y‖ ≤ C * a)
    (hyz : ‖y - z‖ ≤ ε / 3) (hwz : ‖w - z‖ ≤ C * a) : ‖x - w‖ ≤ ε := by
  rw [← dist_eq_norm] at hxy hyz hwz ⊢
  linarith [dist_triangle x y w, dist_triangle y z w, dist_comm z w]

/-- Cover the compact time interval with finitely many scalar tests. The
same velocity bound works at the centers and at all nearby times. -/
theorem test_slab {m : ℝ → ℝ} (hb : ∀ L : ℝ, 0 < L → SymbolBound (normalized m L))
    (hs : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      SpeedOneAt (normalized m L) R C)
    (ht : ∀ {f : Field} {u : Point → Point}, Rapid f → Velocity (doublePower 0) f u →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ v, Velocity (normalized m L) f v →
        ∀ x, ‖v x - u x‖ ≤ ε ∧ ‖fderiv ℝ v x - fderiv ℝ u x‖ ≤ ε) :
    TestSlab m := by
  intro f T θ u hf h ε hε
  obtain ⟨R, hR, hz⟩ := euler_box h hf
  obtain ⟨C, hC, hs⟩ := hs R hR
  have hE : SpeedOneAt (doublePower 0) R C := euler_speed_one hb hs ht
  let a := ε / 3 / C
  have ha : 0 < a := by unfold a; positivity
  have he : C * a = ε / 3 := mul_div_cancel₀ _ hC.ne'
  obtain ⟨δ, hδ, hd⟩ := scalar_modulus h hz ha
  obtain ⟨F, hFt, hF, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).totallyBounded δ hδ
  have htests : ∀ᶠ L : ℝ in atTop, ∀ s ∈ F,
      ∀ w, Velocity (normalized m L) (θ s) w → ∀ x,
        ‖w x - u s x‖ ≤ ε / 3 ∧ ‖fderiv ℝ w x - fderiv ℝ (u s) x‖ ≤ ε / 3 := by
    apply (eventually_all_finite hF).mpr
    intro s hsf
    have hst := hFt hsf
    exact ht (h.rapid_at hst) (h.2.2.2.2.2 s hst).2.1 _ (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hs, htests] with L hL hspeed htest
  intro t hti v hv x
  obtain ⟨s, hsf, hts⟩ := mem_iUnion₂.mp (hcov hti)
  have hsi := hFt hsf
  have hdiff := hd t hti s hsi (Metric.mem_ball.mp hts)
  have hzero (y : Point) (hy : R < ‖y‖) : (θ t - θ s) y = 0 := by
    rw [Pi.sub_apply, hz t hti y hy, hz s hsi y hy, sub_self]
  have hrt := h.rapid_at hti
  have hrs := h.rapid_at hsi
  obtain ⟨w, hw, _⟩ := hrs.moments.existsUnique_velocity_of_bound (hb L hL) hrs.integrable
  have h₁ := speed_diff (hb L hL) hspeed hrt hrs hv hw hzero ha hdiff x
  have h₂ := htest s hsf w hw x
  have h₃ := speed_diff (SymbolBound.doublePower_bound le_rfl) hE hrt hrs
    (h.2.2.2.2.2 t hti).2.1 (h.2.2.2.2.2 s hsi).2.1 hzero ha hdiff x
  exact ⟨bridge he h₁.1 h₂.1 h₃.1, bridge he h₁.2 h₂.2 h₃.2⟩

end LogEuler.Plane.Zoom
