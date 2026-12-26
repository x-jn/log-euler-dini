/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Core
public import LogEuler.Stability.Speed
public import LogEuler.Zoom.DilationFourier
public import LogEuler.Zoom.DilationCalculus

/-! Uniform derivative control at time zero when adding a small, rapidly
rescaled Euler profile. All velocities are attached to the stated Fourier law. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

private theorem vel_zero {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}
    (h : Closed (doublePower 0) f T θ u) : Velocity (doublePower 0) f (u 0) := by
  simpa only [h.2.1] using (h.2.2.2.2.2 0 ⟨le_rfl, h.1.le⟩).2.1

private theorem vel_unique {m : ℝ → ℝ} {f : Field} {u v : Point → Point}
    (hu : Velocity m f u) (hv : Velocity m f v) : u = v :=
  funext fun x => (hu.2.2 x).2.trans (hv.2.2 x).2.symm

private theorem smooth_vel {f : Field} {v : Point → Point} (hf : Rapid f)
    (hv : Velocity (doublePower 0) f v) : ContDiff ℝ ∞ v :=
  hv.smooth_of_bound (SymbolBound.doublePower_bound (le_refl _)) hf.moments

private theorem bound_vel {f : Field} {v : Point → Point} (hf : Rapid f)
    (hv : Velocity (doublePower 0) f v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, ‖fderiv ℝ v x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hv.bounded_derivatives (SymbolBound.doublePower_bound (le_refl _))
    hf.moments 1
  refine ⟨max 1 C, le_max_left _ _, fun x => ?_⟩
  rw [← norm_iteratedFDeriv_one]
  exact (hC x).trans (le_max_right _ _)

private theorem derivative_insert {f F : Field} {u U v : Point → Point} {c L : ℝ}
    (hf : Rapid f) (hF : Rapid F)
    (hu : Velocity (doublePower 0) f u) (hU : Velocity (doublePower 0) F U)
    (hv : Velocity (doublePower 0) (addShell f F c L) v)
    (hL : 0 < L) (x : Point) :
    fderiv ℝ v x = fderiv ℝ u x + c • fderiv ℝ U (L • x) := by
  have hm (r : ℝ) : doublePower 0 r = (1:ℝ) * doublePower 0 (L*r) := by
    simp [doublePower]
  have hs := Zoom.velocity_rescale hL hm hU
  have hs' := hu.sub (hs.const_smul (-c))
  have hf' : f - (-c) • (fun z => (1:ℝ) • F (L • z)) = addShell f F c L := by
    funext z
    simp [addShell]
  rw [hf'] at hs'
  have he : v = u + c • Zoom.reduceV L U := by
    simpa only [neg_smul, sub_neg_eq_add] using vel_unique hv hs'
  have du := ((smooth_vel hf hu).differentiable (by simp)) x
  have dU := (smooth_vel hF hU).differentiable (by simp)
  have ds : DifferentiableAt ℝ (Zoom.reduceV L U) x :=
    ((dU _).comp x (differentiableAt_id.const_smul L)).const_smul L⁻¹
  rw [he, (du.hasFDerivAt.add (ds.hasFDerivAt.const_smul c)).fderiv,
    Zoom.deriv_reduceV hL dU]

private theorem diag_norm {v : Point → Point}
    (hd : ∀ x, fderiv ℝ v 0 x = driftLin (rate v) x) :
    ‖fderiv ℝ v 0‖ ≤ |rate v| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) ?_
  intro x
  rw [hd, driftLin, Prod.norm_def]
  simp only [Real.norm_eq_abs, abs_mul, abs_neg]
  simpa only [Real.norm_eq_abs] using
    max_le (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg (rate v)))
      (mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg (rate v)))

private theorem dilated_bound {u U : Point → Point} {ε σ c C : ℝ}
    (hu : ContDiff ℝ ∞ u) (hσ : ∀ x, ‖fderiv ℝ u x‖ ≤ σ)
    (hd : ‖fderiv ℝ u 0‖ ≤ ε/4) (he : 0 < ε) (hse : σ < ε)
    (hc : 0 < c) (hcC : c*C ≤ ε/4) (hC : ∀ x, ‖fderiv ℝ U x‖ ≤ C)
    (hdec : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧ ∀ x,
      R ≤ ‖x‖ → ‖fderiv ℝ U x‖ ≤ δ) :
    ∀ᶠ L : ℝ in atTop, ∃ τ : ℝ, τ < ε ∧
      ∀ x : Point, ‖fderiv ℝ u x + c • fderiv ℝ U (L • x)‖ ≤ τ := by
  have hn : ∀ᶠ x in 𝓝 (0 : Point), ‖fderiv ℝ u x‖ < ε/2 :=
    (hu.continuous_fderiv (by simp)).norm.continuousAt.eventually
      (gt_mem_nhds (show ‖fderiv ℝ u 0‖ < ε/2 by linarith))
  obtain ⟨r,hr,hclose⟩ := Metric.eventually_nhds_iff.mp hn
  obtain ⟨R,hR,hfar⟩ := hdec ((ε-σ)/2/c) (by have := sub_pos.mpr hse; positivity)
  filter_upwards [eventually_ge_atTop (R/r)] with L hL
  have hL' : 0 < L := lt_of_lt_of_le (by positivity) hL
  refine ⟨max (3*ε/4) (σ + (ε-σ)/2), max_lt (by linarith) (by linarith), fun x => ?_⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  rcases lt_or_ge ‖x‖ r with hx | hx
  · have hux := hclose (show dist x 0 < r by simpa using hx)
    have hcx := (mul_le_mul_of_nonneg_left (hC (L • x)) hc.le).trans hcC
    apply le_trans _ (le_max_left _ _)
    linarith
  · have hx' : R ≤ ‖L • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hL'.le]
      exact ((div_le_iff₀ hr).mp hL).trans (mul_le_mul_of_nonneg_left hx hL'.le)
    have hc' := (le_div_iff₀ hc).mp (hfar _ hx')
    apply le_trans _ (le_max_right _ _)
    linarith [hσ x]

private theorem scale_shell {G : Field} (hG : Shell G) (c : ℝ) : Shell (c • G) := by
  obtain ⟨hg,ho,hK,r,hr,hz⟩ := hG
  refine ⟨hg.const_smul c, ?_, ?_, r, hr, ?_⟩
  · intro x y
    simp only [Pi.smul_apply, (ho x y).1, (ho x y).2, smul_neg, and_self]
  · exact hK.mono (fun x hx he => hx (by simp [he]))
  · intro x hx
    simp [hz x hx]

theorem seed_from {G : Field} (hG : Shell G) (hp : 0 < moment G)
    (hK : ∀ {v}, Velocity (doublePower 0) G v → rate v = moment G)
    (ε : ℝ) (he : 0 < ε) : ∃ f θ u, Shell f ∧ Closed (doublePower 0) f 1 θ u ∧
      (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧ 0 < rate (u 0) := by
  obtain ⟨U,hU,_⟩ := hG.1.moments.existsUnique_velocity_of_bound
    (SymbolBound.doublePower_bound (le_refl 0)) hG.1.integrable
  obtain ⟨C,hC,hb⟩ := bound_vel hG.1 hU
  have hC' := zero_lt_one.trans_le hC
  let c := ε/C
  have hc : 0 < c := div_pos he hC'
  have hg := scale_shell hG c
  obtain ⟨θ,u,h⟩ := global_euler (c • G) hg.1
  have hv := h 1 zero_lt_one
  have heq := vel_unique (vel_zero hv) (hU.const_smul c)
  have hd (x : Point) : fderiv ℝ (u 0) x = c • fderiv ℝ U x := by
    rw [heq, fderiv_const_smul ((smooth_vel hG.1 hU).differentiable (by simp) x)]
  refine ⟨c • G,θ,u,hg,hv,fun x => ?_,?_⟩
  · rw [hd, norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (hb x) hc.le).trans_eq (div_mul_cancel₀ ε hC'.ne')
  · have hu : 0 < rate U := (hK hU).symm ▸ hp
    have he' : rate (u 0) = c * rate U := by
      unfold rate
      rw [hd]
      change -(c * (fderiv ℝ U 0 (1,0)).1) = _
      rw [mul_neg]
    rw [he']
    exact mul_pos hc hu

/-- Inner scales see the small derivative of the reference field at zero.
The new contribution is arbitrarily small far from zero, so one still has
strict room under the common bound after every finite insertion. -/
theorem init_step_of {F : Field} (hF : Shell F) (h0 : moment F = 0)
    (hK : ∀ {U}, Velocity (doublePower 0) F U → rate U = moment F)
    (hdec : ∀ {U}, Velocity (doublePower 0) F U → ∀ δ : ℝ, 0 < δ →
      ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → ‖fderiv ℝ U x‖ ≤ δ)
    (hdiag : ∀ {f T θ u}, OddOdd f → Closed (doublePower 0) f T θ u →
      ∀ x : Point, fderiv ℝ (u 0) 0 x = driftLin (rate (u 0)) x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {f T θ u σ c},
      Shell f → Closed (doublePower 0) f T θ u →
      (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ σ) → σ < ε → |rate (u 0)| ≤ ε/4 →
      0 < c → c ≤ c₀ → ∀ᶠ L : ℝ in atTop, ∀ {η v},
      Closed (doublePower 0) (addShell f F c L) T η v →
      (∃ τ : ℝ, τ < ε ∧ ∀ x, ‖fderiv ℝ (v 0) x‖ ≤ τ) ∧ rate (v 0) = rate (u 0) := by
  obtain ⟨U,hU,_⟩ := hF.1.moments.existsUnique_velocity_of_bound
    (SymbolBound.doublePower_bound (le_refl 0)) hF.1.integrable
  obtain ⟨C,hC,hb⟩ := bound_vel hF.1 hU
  have hC' := zero_lt_one.trans_le hC
  refine ⟨ε/4/C, by positivity, ?_⟩
  intro f T θ u σ c hf h hσ hse hrate hc hc₀
  have hu := vel_zero h
  have hsmall := (diag_norm (hdiag hf.2.1 h)).trans hrate
  have hevent := dilated_bound (smooth_vel hf.1 hu) hσ hsmall he hse hc
    ((le_div_iff₀ hC').mp hc₀) hb (hdec hU)
  filter_upwards [eventually_gt_atTop (0:ℝ), hevent] with L hL hmax
  intro η v hv
  have hd := derivative_insert hf.1 hF.1 hu hU (vel_zero hv) hL
  obtain ⟨τ,hτ,hbτ⟩ := hmax
  refine ⟨⟨τ, hτ, fun x => by rw [hd]; exact hbτ x⟩, ?_⟩
  have hzero : (fderiv ℝ U 0 (1,0)).1 = 0 := by
    have hz : -(fderiv ℝ U 0 (1,0)).1 = 0 := (hK hU).trans h0
    linarith
  unfold rate
  rw [hd, smul_zero]
  change -((fderiv ℝ (u 0) 0 (1,0)).1 + c * (fderiv ℝ U 0 (1,0)).1) = _
  rw [hzero, mul_zero, add_zero]

end LogEuler.Plane.Pulse
