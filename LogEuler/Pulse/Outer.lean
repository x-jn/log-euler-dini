/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.OuterBox
public import LogEuler.Pulse.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The exterior comparison uses an exponentially weighted difference
with a linear subtraction in time. The input from the inner region is
its area times its amplitude. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse.Exterior

variable {f F : Field} {T B R Q M L c A G D C b t : ℝ} {θ η : History}
  {u v : ℝ → Point → Point}

variable {g : Field} {k a : ℝ}

private def barrier (θ η : History) (k a s : ℝ) (x : Point) : ℝ :=
  exp (-k * s) * |θ s x - η s x| - a * s

private theorem contact (hθ : Closed (doublePower 0) f T θ u)
    (hη : Closed (doublePower 0) g T η v) (ha : 0 ≤ a)
    (h0 : ∀ x, 3 * R ≤ L * ‖x‖ → θ 0 x = η 0 x)
    (hsplit : ∀ s ∈ Icc 0 T, Split (θ s - η s) M R L b)
    (ht : t ∈ Icc 0 T) {x : Point} (hx : 3 * R ≤ L * ‖x‖)
    (hp : 0 < barrier θ η k a t x) :
    ∃ s ∈ Icc 0 T, ∃ y : Point, 0 < s ∧ 3 * R < L * ‖y‖ ∧ 0 < |θ s y - η s y| ∧
      (∀ z : Point, 3 * R ≤ L * ‖z‖ → |θ s z - η s z| ≤ |θ s y - η s y|) ∧
      IsMaxOn (fun r => barrier θ η k a r y) (Icc 0 T) s := by
  let E := Metric.closedBall (0 : Point) M ∩ {z : Point | 3 * R ≤ L * ‖z‖}
  have hE : IsCompact E := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_norm))
  have hpos (r : ℝ) (hr : r ∈ Icc 0 T) (z : Point) (hz : 0 < barrier θ η k a r z) :
      0 < |θ r z - η r z| :=
    pos_of_mul_pos_right ((mul_nonneg ha hr.1).trans_lt (sub_pos.mp hz)) (exp_pos _).le
  have hxM : ‖x‖ ≤ M := by
    by_contra! hgt
    exact (abs_pos.mp (hpos _ ht _ hp)) ((hsplit t ht).1 x hgt)
  let W := fun q : ℝ × Point => barrier θ η k a q.1 q.2
  have hc : ContinuousOn W (Icc 0 T ×ˢ (univ : Set Point)) :=
    ((continuousOn_const.mul continuous_fst.continuousOn).rexp.mul
      (hθ.2.2.1.continuousOn.sub hη.2.2.1.continuousOn).abs).sub
      (continuousOn_const.mul continuous_fst.continuousOn)
  have htx : (t,x) ∈ Icc 0 T ×ˢ E := ⟨ht, mem_closedBall_zero_iff.mpr hxM, hx⟩
  obtain ⟨⟨s,y⟩, hsy, hm⟩ := (isCompact_Icc.prod hE).exists_isMaxOn
    ⟨_, htx⟩ (hc.mono (prod_mono (Subset.refl _) (subset_univ _)))
  have hpos' := hpos s hsy.1 y (hp.trans_le (hm htx))
  have hne := abs_pos.mp hpos'
  refine ⟨s, hsy.1, y, ?_, ?_, hpos', ?_, fun r hr => hm (a := (r,y)) ⟨hr, hsy.2⟩⟩
  · refine hsy.1.1.lt_of_ne ?_
    intro he
    change (0 : ℝ) = s at he
    apply hne
    rw [← he, h0 y hsy.2.2, sub_self]
  · exact lt_of_le_of_ne hsy.2.2 (fun he => hne ((hsplit s hsy.1).2.2 y he.symm))
  · intro z hz
    rcases le_or_gt ‖z‖ M with hmz | hmz
    · have h := hm (a := (s,z)) ⟨hsy.1, mem_closedBall_zero_iff.mpr hmz, hz⟩
      have h' : exp (-k * s) * |θ s z - η s z| ≤ exp (-k * s) * |θ s y - η s y| := by
        change exp (-k * s) * |θ s z - η s z| - a*s ≤
          exp (-k * s) * |θ s y - η s y| - a*s at h
        linarith only [h]
      exact le_of_mul_le_mul_left h' (exp_pos _)
    · have he : θ s z - η s z = 0 := (hsplit s hsy.1).1 z hmz
      rw [he, abs_zero]
      exact hpos'.le

/-- A maximum at a positive time, including the final endpoint, has
a nonnegative left derivative. -/
private theorem past_max {w : ℝ → ℝ} {d : ℝ} (ht : t ∈ Icc 0 T) (hp : 0 < t)
    (hm : IsMaxOn w (Icc 0 T) t) (hd : HasDerivWithinAt w d (Icc 0 T) t) : 0 ≤ d := by
  have hc := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_Icc (𝕜 := ℝ) 0 T).segment_subset ht (show (0 : ℝ) ∈ Icc 0 T from
      ⟨le_rfl, ht.1.trans ht.2⟩))
  have hn : (0 - t) * d ≤ 0 :=
    hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hc
  exact (mul_nonpos_iff.mp hn).resolve_left (fun h => (sub_neg.mpr hp).not_ge h.1) |>.2

/-- Spatial and temporal first-order conditions at a maximum of the
exponentially weighted absolute difference. A single choice of sign works
for both tests, without differentiating the absolute value. -/
private theorem max_slope (hθ : Closed (doublePower 0) f T θ u)
    (hη : Closed (doublePower 0) g T η v)
    (ht : t ∈ Icc 0 T) (hp : 0 < t) (hk : 0 ≤ k) (ha : 0 ≤ a)
    {x : Point} (hstrict : 3 * R < L * ‖x‖)
    (hspace : ∀ z, 3 * R ≤ L * ‖z‖ → |θ t z - η t z| ≤ |θ t x - η t x|)
    (htime : IsMaxOn (fun r => barrier θ η k a r x) (Icc 0 T) t) :
    k * |θ t x - η t x| + a ≤ ‖fderiv ℝ (θ t) x‖ * ‖u t x - v t x‖ := by
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * (θ t x - η t x) = |θ t x - η t x| := by
    rcases le_total 0 (θ t x - η t x) with ha | ha
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg ha]⟩
    · exact ⟨-1, by simp, by rw [neg_one_mul, abs_of_nonpos ha]⟩
  have hs (a : ℝ) : σ * a ≤ |a| := by
    apply (le_abs_self _).trans
    rw [abs_mul, hσ, one_mul]
  have hcont : Continuous (fun z : Point => L * ‖z‖) := continuous_const.mul continuous_norm
  have hmem : {z : Point | 3 * R ≤ L * ‖z‖} ∈ 𝓝 x :=
    (hcont.continuousAt (x := x)) (Ici_mem_nhds hstrict)
  have hx : IsMaxOn (fun z => σ * (θ t z - η t z)) {z : Point | 3 * R ≤ L * ‖z‖} x := by
    intro z hz
    change σ * (θ t z - η t z) ≤ σ * (θ t x - η t x)
    rw [hσx]
    exact (hs _).trans (hspace z hz)
  obtain ⟨hc, _, hdt⟩ := hθ.2.2.2.2.2 t ht
  obtain ⟨hd, _, hds⟩ := hη.2.2.2.2.2 t ht
  have he := (hx.isLocalMax hmem).hasFDerivAt_eq_zero
    ((((hc.differentiable (by simp)) x).hasFDerivAt.fun_sub
      ((hd.differentiable (by simp)) x).hasFDerivAt).const_mul σ)
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hg : fderiv ℝ (θ t) x = fderiv ℝ (η t) x :=
    sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hσ0)
  have htmp : IsMaxOn (fun r => exp (-k * r) * (σ * (θ r x - η r x)) - a*r)
      (Icc 0 T) t := by
    intro r hr
    change exp (-k * r) * (σ * (θ r x - η r x)) - a*r ≤
      exp (-k * t) * (σ * (θ t x - η t x)) - a*t
    rw [hσx]
    exact (sub_le_sub (mul_le_mul_of_nonneg_left (hs _) (exp_pos _).le) le_rfl).trans
      (htime hr)
  let d := fderiv ℝ (θ t) x (v t x - u t x)
  have hD : HasDerivWithinAt (fun r => θ r x - η r x) d (Icc 0 T) t := by
    have h := (hdt x).fun_sub (hds x)
    rw [← hg, neg_sub_neg] at h
    simpa only [d, map_sub] using h
  have hw : HasDerivWithinAt (fun r => Real.exp (-k * r))
      (Real.exp (-k * t) * -k) (Icc 0 T) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-k)).exp.hasDerivWithinAt
  have hlin : HasDerivWithinAt (fun s => a * s) a (Icc 0 T) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt
  have hnonneg := past_max ht hp htmp ((hw.fun_mul (hD.const_mul σ)).fun_sub hlin)
  rw [hσx, mul_assoc, ← mul_add] at hnonneg
  have he := sub_nonneg.mp hnonneg
  have hle := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht.1)
  have hd₀ := nonneg_of_mul_nonneg_right (ha.trans he) (exp_pos _)
  have hstep : k * |θ t x - η t x| + a ≤ σ * d := by
    linarith only [he.trans (mul_le_of_le_one_left hd₀ hle)]
  apply hstep.trans
  apply (hs d).trans
  rw [norm_sub_rev, ← Real.norm_eq_abs]
  exact ContinuousLinearMap.le_opNorm _ _

/-- The exterior scalar error has zero initial value. A forcing bounded
by a constant plus a multiple of the current exterior supremum therefore
gives an extra factor of time. -/
theorem barrier_bound (hθ : Closed (doublePower 0) f T θ u)
    (hη : Closed (doublePower 0) g T η v) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (h0 : ∀ x, 3 * R ≤ L * ‖x‖ → θ 0 x = η 0 x)
    (hsplit : ∀ s ∈ Icc 0 T, Split (θ s - η s) M R L b)
    (hforce : ∀ s ∈ Icc 0 T, ∀ d : ℝ, 0 ≤ d →
      (∀ z, 3 * R ≤ L * ‖z‖ → |θ s z - η s z| ≤ d) →
      ∀ y, ‖fderiv ℝ (θ s) y‖ * ‖u s y - v s y‖ ≤ k * d + a)
    (ht : t ∈ Icc 0 T) (x : Point) (hx : 3 * R ≤ L * ‖x‖) :
    |θ t x - η t x| ≤ exp ((k + 1) * T) * a * t := by
  have hk' : 0 ≤ k + 1 := by positivity
  have hbar : barrier θ η (k+1) a t x ≤ 0 := by
    by_contra! hp
    obtain ⟨s, hs, y, hs0, hy, hpos, hsp, htm⟩ := contact hθ hη ha h0 hsplit ht hx hp
    have h := (max_slope hθ hη hs hs0 hk' ha hy hsp htm).trans
      (hforce s hs _ hpos.le hsp y)
    linarith
  have hbound := sub_nonpos.mp hbar
  rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _), ← mul_assoc] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk')) ha) ht.1)

/-- The derivative of the reference scalar vanishes at all points where
the separated kernel estimate is unavailable. -/
theorem gradient_zero (hf : Annulus f M) {x : Point} (hx : M * ‖x‖ < 1) :
    fderiv ℝ f x = 0 := by
  have hc : Continuous (fun z : Point => M * ‖z‖) := continuous_const.mul continuous_norm
  have he : f =ᶠ[𝓝 x] Function.const Point 0 := by
    filter_upwards [(hc.continuousAt (x := x)) (Iio_mem_nhds hx)] with z hz
    by_contra hn
    exact (show M * ‖z‖ < 1 from hz).not_ge (hf z hn).1
  rw [he.fderiv_eq, fderiv_const]
  rfl

theorem Split.bound (hs : Split (θ t - η t) M R L b) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hout : ∀ z, 3 * R ≤ L * ‖z‖ → |θ t z - η t z| ≤ a) :
    ∀ z, |(θ t - η t) z| ≤ a + b := by
  intro z
  rcases le_total (L * ‖z‖) (3 * R) with hz | hz
  · exact (hs.2.1 z hz).trans (le_add_of_nonneg_left ha)
  · exact (hout z hz).trans (le_add_of_nonneg_right hb)

end LogEuler.Plane.Pulse.Exterior

/-! Insertion of a small shell under a common velocity-gradient cap.
The leading inner error constant is chosen before the outer reference,
the strain cap, and the inserted amplitude. -/
namespace LogEuler.Plane.Pulse
open Exterior

/-- A boundary gap permits comparison directly on the exterior. A source
of fixed amplitude inside the small box contributes only its area to
this comparison. The pointwise velocity inside the box instead costs
one power of its radius. -/
theorem outer_quantitative (hK : KernelControl) (hT : Tangent) (htr : ShellTransport)
    {F : Field} {R : ℝ} (hF : Shell F) (hR : 1 ≤ R) (ha : Annulus F R) :
    ∃ D : ℝ, 0 < D ∧ ∀ {f T θ u B}, Shell f → Closed (doublePower 0) f T θ u →
    1 ≤ B → B*T ≤ 1 → Cap u T B → ∃ W : ℝ, 0 < W ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ L : ℝ in atTop,
    ∀ {η v}, Closed (doublePower 0) (addShell f F c L) T η v → Cap v T B →
      ∀ t ∈ Icc 0 T,
        (∀ x, 3 * R ≤ L * ‖x‖ → |η t x - θ t x| ≤ W * c / L^2 * t) ∧
        ∀ x, L * ‖x‖ ≤ 10 * R → ‖v t x - driftLin (rate (u t)) x‖ ≤ D * c / L := by
  obtain ⟨N, hN⟩ := hF.1.2 0 0
  let A := max 1 N
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hsup (z : Point) : |F z| ≤ A := by
    refine le_trans ?_ (le_max_right _ _)
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hN z
  obtain ⟨D, hD, hk⟩ := hK R hR
  have hD₀ := zero_lt_one.trans_le hD
  have hR₀ := zero_lt_one.trans_le hR
  refine ⟨D * A + 2, by positivity, ?_⟩
  intro f T θ u B hf hθ hB hBT hu
  obtain ⟨Q, hQ, hq⟩ := hf.annulus
  have hM : 1 ≤ 3 * Q := by linarith
  obtain ⟨C, hC, hctrl⟩ := hk (3 * Q) hM
  obtain ⟨G, hG, hg⟩ := hθ.gradient_bound
  have hC₀ := zero_lt_one.trans_le hC
  have hqθ (s : ℝ) (hs : s ∈ Icc 0 T) : Annulus (θ s) (3 * Q) :=
    (htr hf.2.1 hθ hB hBT hu hQ hq s hs).2
  let W := exp ((G * C + 1) * T) * (G * C * A)
  have hW : 0 < W := by unfold W; positivity
  refine ⟨W, hW, ?_⟩
  intro c hc
  obtain ⟨r, hr, hlin⟩ := hT hf hθ (c / (10 * R)) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (6 * (3 * Q) * R),
    eventually_ge_atTop (C * W * T),
    eventually_ge_atTop (10 * R / r)] with L hL hsep hLc hLr
  have hL₀ := zero_lt_one.trans_le hL
  intro η v hη hv
  have hstart := same_start hR ha hL₀ hθ hη
  have hsplit (s : ℝ) (hs : s ∈ Icc 0 T) :=
    Exterior.split hR ha hsup hQ hq hη (hf.addShell hF hL₀ c).2.1 hB hBT hv hc hsep hs
      (hqθ s hs)
  have hb := (mul_pos hc hA).le
  have hvel (s : ℝ) (hs : s ∈ Icc 0 T) (d : ℝ) (hd : 0 ≤ d)
      (hout : ∀ z, 3 * R ≤ L * ‖z‖ → |θ s z - η s z| ≤ d) :
      (∀ x, ‖u s x - v s x‖ ≤ C * d + D * (c * A) / L) ∧
      ∀ x, 1 ≤ 3 * Q * ‖x‖ → ‖u s x - v s x‖ ≤ C * (d + c * A / L^2) := by
    have hdiff := (hθ.rapid_at hs).sub (hη.rapid_at hs)
    have hvel := ((hθ.2.2.2.2.2 s hs).2.1).sub (hη.2.2.2.2.2 s hs).2.1
    exact hctrl hdiff hvel hd hb hsep (hsplit s hs).1 ((hsplit s hs).bound hb hd hout) hout
  have hforce (s : ℝ) (hs : s ∈ Icc 0 T) (d : ℝ) (hd : 0 ≤ d)
      (hout : ∀ z, 3 * R ≤ L * ‖z‖ → |θ s z - η s z| ≤ d) (y : Point) :
      ‖fderiv ℝ (θ s) y‖ * ‖u s y - v s y‖ ≤ G * C * d + G * C * (c * A / L^2) := by
    rcases le_or_gt 1 (3 * Q * ‖y‖) with hy | hy
    · exact (mul_le_mul (hg s hs y) ((hvel s hs d hd hout).2 y hy)
        (norm_nonneg _) hG.le).trans_eq (by ring)
    · rw [gradient_zero (hqθ s hs) hy, norm_zero, zero_mul]
      positivity
  intro t ht
  have hout (x : Point) (hx : 3 * R ≤ L * ‖x‖) :
      |θ t x - η t x| ≤ W * c / L^2 * t := by
    refine (barrier_bound hθ hη (mul_pos hG hC₀).le
      (show 0 ≤ G * C * (c * A / L^2) by positivity) hstart hsplit hforce ht x hx).trans_eq ?_
    unfold W
    ring
  constructor
  · intro x hx
    rw [abs_sub_comm]
    exact hout x hx
  intro x hx
  have hrx : ‖x‖ ≤ r :=
    le_of_mul_le_mul_left (hx.trans ((div_le_iff₀ hr).mp hLr)) hL₀
  have htan : ‖u t x - driftLin (rate (u t)) x‖ ≤ c / L := by
    refine (hlin t ht x hrx).trans ?_
    field_simp
    linarith only [hx, mul_le_mul_of_nonneg_left hx hc.le]
  have hcoarse : C * (W * c / L^2 * t) ≤ c / L := by
    field_simp
    have ht' := (mul_le_mul_of_nonneg_left ht.2 (mul_pos hC₀ hW).le).trans hLc
    linarith only [ht', mul_le_mul_of_nonneg_left ht' hc.le]
  have hvu : ‖v t x - u t x‖ ≤ c / L + D * (c * A) / L := by
    rw [norm_sub_rev]
    exact ((hvel t ht _ (mul_nonneg (by positivity) ht.1) hout).1 x).trans
      (add_le_add hcoarse le_rfl)
  calc
    _ = ‖(v t x - u t x) + (u t x - driftLin (rate (u t)) x)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := ((norm_add_le _ _).trans (add_le_add hvu htan)).trans_eq (by ring)

/-- Once the reference slab and the amplitude are fixed, any requested
exterior error coefficient is achieved by all large dilations. -/
theorem outer (hK : KernelControl) (hT : Tangent) (htr : ShellTransport)
    {F : Field} {R : ℝ} (hF : Shell F) (hR : 1 ≤ R) (ha : Annulus F R) :
    ∃ D : ℝ, 0 < D ∧ Insertion F R D := by
  obtain ⟨D, hD, h⟩ := outer_quantitative hK hT htr hF hR ha
  refine ⟨D, hD, ?_⟩
  intro f T θ u B c hf hθ hB hBT hu hc δ hδ
  obtain ⟨W, _, hw⟩ := h hf hθ hB hBT hu
  filter_upwards [hw c hc, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (W * c / δ)]
    with L hL hL₁ hLδ
  intro η v hη hv t ht
  obtain ⟨hout, hin⟩ := hL hη hv t ht
  refine ⟨fun x hx => (hout x hx).trans (mul_le_mul_of_nonneg_right ?_ ht.1), hin⟩
  have hL₀ := zero_lt_one.trans_le hL₁
  rw [div_le_iff₀ (by positivity)]
  have hpow : L ≤ L^2 := by nlinarith
  exact ((div_le_iff₀ hδ).mp hLδ).trans
    ((mul_le_mul_of_nonneg_right hpow hδ.le).trans_eq (mul_comm _ _))

end LogEuler.Plane.Pulse
