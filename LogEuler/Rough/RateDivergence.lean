/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! One-sided velocity quotients at the terminal trace. The neighborhood may
depend on the finite truncation under consideration. No interchange of the
order of spatial and truncation limits is needed. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {T C : ℝ} {u : Wind} {v : ℕ → VectorField} {q : ℕ → ℝ}

/-- Passing an arbitrary fixed lower barrier before shrinking the spatial scale. -/
theorem reverse_divergence (T : ℝ) (hq : Tendsto q atTop atTop)
    (h : ∀ n, ∃ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 (q n)) ∧
      ∀ᶠ y in 𝓝[>] 0, r y ≤ (u 0 (0,y)).2 / y) :
    Tendsto (fun y : ℝ => ((fun t => -u (T-t)) T (0,y)).2 / y) (𝓝[>] 0) atBot := by
  apply tendsto_atBot.mpr
  intro b
  obtain ⟨n,hn⟩ := (hq.eventually (eventually_gt_atTop (-b))).exists
  obtain ⟨r,hr,hle⟩ := h n
  filter_upwards [hr.eventually_const_lt hn, hle] with y hy hy'
  simp only [sub_self, Pi.neg_apply, Prod.snd_neg, neg_div]
  linarith

theorem axis_quotient {w : VectorField} (hz : (w 0).2 = 0)
    (hd : DifferentiableAt ℝ w 0) :
    Tendsto (fun y : ℝ => (w (0,y)).2 / y) (𝓝[>] 0)
      (𝓝 ((fderiv ℝ w 0 (0,1)).2)) := by
  have ha : HasDerivAt (fun y : ℝ => ((0,y) : Point)) (0,1) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id _)
  have he : HasDerivAt (fun y : ℝ => w (0,y)) (fderiv ℝ w 0 (0,1)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt 0 ha
  have hz' : (w (0,0)).2 = 0 := hz
  simpa only [zero_add, Prod.smul_snd, Prod.snd_sub, hz', sub_zero, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using he.tendsto_slope_zero_right.snd_nhds

/-- Each truncation may lose a fixed additive amount in its axial quotient
when compared to the later truncations. Pointwise convergence suffices. -/
theorem reverse_divergence_of_truncations (T : ℝ) (hq : Tendsto q atTop atTop)
    (hz : ∀ n, (v n 0).2 = 0) (hd : ∀ n, DifferentiableAt ℝ (v n) 0)
    (he : ∀ n, (fderiv ℝ (v n) 0 (0,1)).2 = q n)
    (hmono : ∀ n, ∀ᶠ y in 𝓝[>] 0, ∀ᶠ k in atTop,
      (v n (0,y)).2 / y ≤ (v k (0,y)).2 / y + C)
    (hv : ∀ x, Tendsto (fun k => v k x) atTop (𝓝 (u 0 x))) :
    Tendsto (fun y : ℝ => ((fun t => -u (T-t)) T (0,y)).2 / y) (𝓝[>] 0) atBot := by
  have hq' : Tendsto (fun n => q n - C) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hq.eventually (eventually_ge_atTop (b+C))] with n hn
    exact le_sub_iff_add_le.mpr hn
  apply reverse_divergence T hq'
  intro n
  have h := axis_quotient (hz n) (hd n)
  rw [he n] at h
  refine ⟨_,h.sub_const C,?_⟩
  filter_upwards [hmono n] with y hy
  exact sub_le_iff_le_add.mpr
    (ge_of_tendsto (((hv (0,y)).snd_nhds.div_const y).add_const C) hy)

/-- Unbounded axial quotients rule out even a one-point local Lipschitz bound. -/
theorem no_lipschitz_at_origin {w : VectorField} (hz : (w 0).2 = 0)
    (h : Tendsto (fun y : ℝ => (w (0,y)).2 / y) (𝓝[>] 0) atBot) :
    ¬ ∃ B : ℝ, ∀ᶠ x in 𝓝 (0 : Point), ‖w x - w 0‖ ≤ B * ‖x‖ := by
  rintro ⟨B,hB⟩
  have he : Tendsto (fun y : ℝ => ((0,y) : Point)) (𝓝[>] 0) (𝓝 (0 : Point)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  obtain ⟨y,hy,hy',hy''⟩ := ((he.eventually hB).and
    ((h.eventually (eventually_lt_atBot (-B))).and self_mem_nhdsWithin)).exists
  have hp : 0 < y := hy''
  have hc := (norm_snd_le _).trans hy
  have hn : ‖((0,y) : Point)‖ = y := by simp [Prod.norm_def, abs_of_pos hp, hp.le]
  rw [Prod.snd_sub, hz, sub_zero, Real.norm_eq_abs, hn] at hc
  linarith [(abs_le.mp hc).1, (div_lt_iff₀ hp).mp hy']

end LogEuler.Plane.Rough
