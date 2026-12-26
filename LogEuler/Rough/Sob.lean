/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm
public import LogEuler.All.Window
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# The Sobolev component of weighted Dini data

A pointwise limit of a Sobolev-Cauchy sequence of rapid fields determines all
three components of the Sobolev limit. We prove closedness at zero twice.
At each step we first contract directional differences by the integral of
the derivative, then pass to the derivative by Fatou's lemma. This uses the
actual planar translation action and does not require distributional
derivatives of the limiting field.

The mixed derivative also controls the uniform norm by integration over a
quadrant. Consequently the pointwise convergence in `ApproxSob` is uniform.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace LogEuler.Plane.Rough

variable {a b c : ℝ} {f g : Field} {u v : ℕ → Field}

/-- A bound also proves finiteness, even at the order-zero endpoint. -/
theorem SobBound.nonneg (hf : SobBound f b) : 0 ≤ b :=
  (integral_nonneg fun _ => norm_nonneg _).trans (hf 0 (by decide)).2

theorem SobBound.mono (hf : SobBound f b) (h : b ≤ c) : SobBound f c :=
  fun i hi => ⟨(hf i hi).1, (hf i hi).2.trans h⟩

theorem SobBound.neg (hf : SobBound f b) : SobBound (-f) b := by
  intro i hi
  rw [iteratedFDeriv_neg]
  exact ⟨(hf i hi).1.neg, by simpa only [Pi.neg_apply, norm_neg] using (hf i hi).2⟩

theorem SobBound.add (hf : SobBound f b) (hg : SobBound g c) (h : Rapid f) (h' : Rapid g) :
    SobBound (f+g) (b+c) := by
  intro i hi
  obtain ⟨fi, fb⟩ := hf i hi
  obtain ⟨gi, gb⟩ := hg i hi
  rw [iteratedFDeriv_add (h.1.of_le (by simp)) (h'.1.of_le (by simp))]
  refine ⟨fi.add gi, ?_⟩
  refine (integral_mono (fi.add gi).norm (fi.norm.add gi.norm) (fun x => norm_add_le _ _)).trans ?_
  simp only [Pi.add_apply, integral_add fi.norm gi.norm]
  exact add_le_add fb gb

theorem SobBound.sub (hf : SobBound f b) (hg : SobBound g c) (h : Rapid f) (h' : Rapid g) :
    SobBound (f-g) (b+c) := by
  intro i hi
  obtain ⟨fi, fb⟩ := hf i hi
  obtain ⟨gi, gb⟩ := hg i hi
  rw [iteratedFDeriv_sub (h.1.of_le (by simp)) (h'.1.of_le (by simp))]
  refine ⟨fi.sub gi, ?_⟩
  refine (integral_mono (fi.sub gi).norm (fi.norm.add gi.norm) (fun x => norm_sub_le _ _)).trans ?_
  simp only [Pi.add_apply, integral_add fi.norm gi.norm]
  exact add_le_add fb gb

theorem SobBound.zero : SobBound 0 0 := by
  intro i hi
  rw [iteratedFDeriv_zero]
  exact ⟨integrable_zero Point (ContinuousMultilinearMap ℝ (fun _ : Fin i => Point) ℝ) volume, by simp⟩

theorem SobBound.l1 (hf : SobBound f b) : Integrable f ∧ (∫ x, ‖f x‖) ≤ b := by
  obtain ⟨hi, hb⟩ := hf 0 (by decide)
  refine ⟨?_, by simpa only [norm_iteratedFDeriv_zero] using hb⟩
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Point) ℝ 0
  exact e.integrable_comp hi

theorem approxSob_const (h : Rapid f) : ApproxSob f (fun _ => f) := by
  refine ⟨fun _ => h, fun _ => tendsto_const_nhds, fun ε hε => ⟨0, fun _ _ _ _ => ?_⟩⟩
  rw [sub_self]
  exact SobBound.zero.mono hε.le

theorem InX.approx (hf : InX a f) : ∃ u, ApproxSob f u := by
  obtain ⟨_, _, _, u, hu, _⟩ := hf
  exact ⟨u, hu⟩

section Limits

variable {E : Type} [NormedAddCommGroup E] {I : Type} {l : Filter I}
  [l.NeBot] [l.IsCountablyGenerated]

/-- Fatou's lemma in norm form, with enough measurability to recover integrability. -/
theorem sobFatou {F : I → Point → E} {G : Point → E}
    (hi : ∀ n, Integrable (F n))
    (ht : ∀ x, Tendsto (fun n => F n x) l (𝓝 (G x)))
    (hb : ∀ᶠ n in l, (∫ x, ‖F n x‖) ≤ b) :
    Integrable G ∧ (∫ x, ‖G x‖) ≤ b := by
  have hb0 : 0 ≤ b := by
    obtain ⟨n, hn⟩ := hb.exists
    exact (integral_nonneg fun _ => norm_nonneg _).trans hn
  have hlim : (∫⁻ x, ‖G x‖ₑ) ≤ ENNReal.ofReal b := by
    calc
      _ = ∫⁻ x, liminf (fun n => ‖F n x‖ₑ) l :=
        lintegral_congr fun x => (ht x).eNorm.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖F n x‖ₑ) l :=
        lintegral_liminf_le' (fun n => (hi n).aestronglyMeasurable.eNorm)
      _ ≤ _ := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [hb] with n hn
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
        exact ENNReal.ofReal_le_ofReal hn
  have hm : AEStronglyMeasurable G :=
    aestronglyMeasurable_of_tendsto_ae l (fun n => (hi n).aestronglyMeasurable)
      (Eventually.of_forall ht)
  have hg : Integrable G := ⟨hm, hlim.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hg, (ENNReal.ofReal_le_ofReal_iff hb0).mp
    ((ofReal_integral_norm_eq_lintegral_eNorm hg).trans_le hlim)⟩

end Limits

theorem XBound.l1 (hf : XBound a f b) : Integrable f ∧ (∫ x, ‖f x‖) ≤ b := by
  obtain ⟨u, hu, hb⟩ := hf.2.2
  exact sobFatou (fun n => (hb n).l1.1) hu.2.1 (Eventually.of_forall fun n => (hb n).l1.2)

/-- Pointwise convergence is upgraded to convergence in the zeroth Sobolev component. -/
theorem ApproxSob.l1 (hu : ApproxSob f u) :
    Tendsto (fun n => ∫ x, ‖u n x - f x‖) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun n =>
    hr.trans_le (integral_nonneg fun x => norm_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hu.2.2 (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : Integrable (u n - f) ∧ (∫ x, ‖(u n - f) x‖) ≤ ε / 2 :=
    sobFatou (F := fun m => u n - u m)
      (fun m => (hu.1 n).integrable.sub (hu.1 m).integrable)
      (fun x => tendsto_const_nhds.sub (hu.2.1 x))
      ((eventually_ge_atTop N).mono fun m hm => (hN n hn m hm).l1.2)
  exact hn'.2.trans_lt (half_lt_self hε)

section Difference

local instance : Measure.IsAddRightInvariant (volume : Measure Point) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  infer_instance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Point → E}
  {d : Point} {t : ℝ}

private theorem segment_bound (h : ContDiff ℝ 1 F) (hd : ‖d‖ ≤ 1) (ht : 0 ≤ t) (x : Point) :
    ‖F (x + t • d) - F x‖ ≤ ∫ s in Ioc 0 t, ‖fderiv ℝ F (x + s • d)‖ := by
  let p : ℝ → Point := fun s => x + s • d
  have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have hd' (s : ℝ) : HasDerivAt (F ∘ p) (fderiv ℝ F (p s) d) s :=
    (h.differentiable_one (p s)).hasFDerivAt.comp_hasDerivAt s
      (by simpa only [one_smul] using ((hasDerivAt_id' s).smul_const d).const_add x)
  have hB : Continuous (fun s => ‖fderiv ℝ F (p s)‖) :=
    ((h.continuous_fderiv one_ne_zero).comp hp).norm
  have he := norm_sub_le_integral_of_norm_deriv_le_of_le ht
    (h.continuous.comp hp).continuousOn (fun s _ => (hd' s).differentiableAt.differentiableWithinAt)
    (B := fun s => ‖fderiv ℝ F (p s)‖)
    (Eventually.of_forall fun s _ => by
      rw [(hd' s).deriv]
      exact ((fderiv ℝ F (p s)).le_opNorm_of_le hd).trans (mul_one _).le)
    (hB.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ht] at he
  simpa only [Function.comp_apply, p, zero_smul, add_zero] using he

private theorem translate_bound (h : ContDiff ℝ 1 F) (hi : Integrable F)
    (hD : Integrable (fderiv ℝ F)) (hd : ‖d‖ ≤ 1) (ht : 0 ≤ t) :
    (∫ x, ‖F (x + t • d) - F x‖) ≤ t * ∫ x, ‖fderiv ℝ F x‖ := by
  let K (x : Point) (s : ℝ) := ‖fderiv ℝ F (x + s • d)‖
  have he (s : ℝ) : (∫ x, K x s) = ∫ x, ‖fderiv ℝ F x‖ :=
    integral_add_right_eq_self (fun x => ‖fderiv ℝ F x‖) (s • d)
  have hk : Integrable (Function.uncurry K) (volume.prod (volume.restrict (Ioc 0 t))) := by
    have hc : Continuous (Function.uncurry K) :=
      ((h.continuous_fderiv one_ne_zero).comp
        (continuous_fst.add (continuous_snd.smul continuous_const))).norm
    refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun s => (hD.comp_add_right (s • d)).norm, ?_⟩
    simp only [Function.uncurry_apply_pair, show ∀ x s, ‖K x s‖ = K x s from
      fun _ _ => norm_norm _, he]
    exact integrableOn_const (by simp)
  refine (integral_mono ((hi.comp_add_right (t • d)).sub hi).norm hk.integral_prod_left
    (segment_bound h hd ht)).trans ?_
  simp only [Function.uncurry_apply_pair, integral_integral_swap hk, he, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left ht, smul_eq_mul, le_refl]

private theorem translate_compare {G : Point → E} (h : ContDiff ℝ 1 F) (k : ContDiff ℝ 1 G)
    (hi : Integrable F) (ki : Integrable G)
    (hD : Integrable (fderiv ℝ F)) (kD : Integrable (fderiv ℝ G))
    (hb : (∫ x, ‖fderiv ℝ F x - fderiv ℝ G x‖) ≤ b)
    (hd : ‖d‖ ≤ 1) (ht : 0 ≤ t) :
    (∫ x, ‖F (x + t • d) - F x‖) ≤ t * b + ((∫ x, ‖G x‖) + ∫ x, ‖G x‖) := by
  have he : fderiv ℝ (F-G) = fderiv ℝ F - fderiv ℝ G :=
    funext fun x => fderiv_sub (h.differentiable_one x) (k.differentiable_one x)
  have hD' : Integrable (fderiv ℝ (F-G)) := he.symm ▸ hD.sub kD
  have hi' := hi.sub ki
  have h₁ := ((hi'.comp_add_right (t • d)).sub hi').norm
  have h₂ := (ki.comp_add_right (t • d)).norm
  refine (integral_mono ((hi.comp_add_right (t • d)).sub hi).norm (h₁.add (h₂.add ki.norm))
    (fun x => ?_)).trans ?_
  · simp only [Pi.add_apply, Pi.sub_apply]
    rw [show F (x + t • d) - F x =
        ((F (x + t • d) - G (x + t • d)) - (F x - G x)) +
        (G (x + t • d) - G x) by abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
  · rw [integral_add' h₁ (h₂.add ki.norm), integral_add' h₂ ki.norm,
      integral_add_right_eq_self (fun x => ‖G x‖) (t • d)]
    have h₃ := translate_bound (F := F-G) (h.sub k) hi' hD' hd ht
    rw [he] at h₃
    exact add_le_add (h₃.trans (mul_le_mul_of_nonneg_left hb ht)) le_rfl

/-- If the base fields vanish in L¹, a tail bound on the derivatives in L¹
bounds every directional derivative of the same tail. -/
private theorem direction_bound {U : ℕ → Point → E} {n N : ℕ}
    (h : ∀ m, ContDiff ℝ 1 (U m)) (hi : ∀ m, Integrable (U m))
    (hD : ∀ m, Integrable (fderiv ℝ (U m)))
    (hz : Tendsto (fun m => ∫ x, ‖U m x‖) atTop (𝓝 0))
    (hb : ∀ m ≥ N, (∫ x, ‖fderiv ℝ (U n) x - fderiv ℝ (U m) x‖) ≤ b)
    (hd : ‖d‖ ≤ 1) :
    Integrable (fun x => fderiv ℝ (U n) x d) ∧ (∫ x, ‖fderiv ℝ (U n) x d‖) ≤ b := by
  let D (t : ℝ) (x : Point) := t⁻¹ • (U n (x + t • d) - U n x)
  refine sobFatou (F := D) (l := 𝓝[>] 0)
    (fun t => (((hi n).comp_add_right (t • d)).sub (hi n)).smul (t⁻¹))
    (fun x => ((h n).differentiable_one x).hasFDerivAt.hasLineDerivAt d
      |>.tendsto_slope_zero_right) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hlim := tendsto_const_nhds (x := t*b) |>.add (hz.add hz)
  rw [add_zero, add_zero] at hlim
  have hm : (∫ x, ‖U n (x + t • d) - U n x‖) ≤ t * b := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact translate_compare (h n) (h m) (hi n) (hi m) (hD n) (hD m) (hb m hm) hd ht.le
  simp only [D, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, integral_const_mul]
  exact (inv_mul_le_iff₀ ht).mpr hm

private theorem opNorm_coord (A : Point →L[ℝ] E) :
    ‖A‖ ≤ ‖A (1,0)‖ + ‖A (0,1)‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro x
  have he : A x = x.1 • A (1,0) + x.2 • A (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [he, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg _)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _)

/-- Closedness at zero of the classical derivative in L¹. In particular
there are no nonzero derivative components hidden by pointwise convergence. -/
theorem tendsto_fderiv_zero {U : ℕ → Point → E}
    (h : ∀ n, ContDiff ℝ 1 (U n)) (hi : ∀ n, Integrable (U n))
    (hD : ∀ n, Integrable (fderiv ℝ (U n)))
    (hz : Tendsto (fun n => ∫ x, ‖U n x‖) atTop (𝓝 0))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      (∫ x, ‖fderiv ℝ (U n) x - fderiv ℝ (U m) x‖) ≤ ε) :
    Tendsto (fun n => ∫ x, ‖fderiv ℝ (U n) x‖) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun n =>
    hr.trans_le (integral_nonneg fun x => norm_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 3) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨i₁, b₁⟩ := direction_bound h hi hD hz (hN n hn) (d := (1,0)) (by simp [Prod.norm_def])
  obtain ⟨i₂, b₂⟩ := direction_bound h hi hD hz (hN n hn) (d := (0,1)) (by simp [Prod.norm_def])
  refine (integral_mono (hD n).norm (i₁.norm.add i₂.norm) (fun x => opNorm_coord _)).trans_lt ?_
  simp only [Pi.add_apply, integral_add i₁.norm i₂.norm]
  exact (add_le_add b₁ b₂).trans_lt (by linarith)

end Difference

section Second

local instance : Measure.HasTemperateGrowth (volume : Measure Point) := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem rapid_integrable_first (h : Rapid f) : Integrable (fderiv ℝ f) :=
  (SchwartzMap.fderivCLM ℝ Point ℝ h.schwartz).integrable

private theorem integrable_schwartz_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : SchwartzMap Point E) : Integrable (fderiv ℝ (⇑F)) :=
  (SchwartzMap.fderivCLM ℝ Point E F).integrable

theorem sob_norm_two (f : Field) (x : Point) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ :=
  (norm_iteratedFDeriv_fderiv (n := 1)).symm.trans (norm_iteratedFDeriv_one (fderiv ℝ f))

theorem SobBound.first (hf : SobBound f b) : (∫ x, ‖fderiv ℝ f x‖) ≤ b := by
  simpa only [norm_iteratedFDeriv_one] using (hf 1 (by decide)).2

theorem SobBound.second (hf : SobBound f b) : (∫ x, ‖fderiv ℝ (fderiv ℝ f) x‖) ≤ b := by
  simpa only [sob_norm_two] using (hf 2 le_rfl).2

theorem sobBound_of_rapid (h : Rapid f)
    (h₀ : (∫ x, ‖f x‖) ≤ b)
    (h₁ : (∫ x, ‖fderiv ℝ f x‖) ≤ b)
    (h₂ : (∫ x, ‖fderiv ℝ (fderiv ℝ f) x‖) ≤ b) : SobBound f b := by
  intro i hi
  have hc : AEStronglyMeasurable (iteratedFDeriv ℝ i f) :=
    (h.1.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
  rw [← integrable_norm_iff hc]
  interval_cases i
  · simpa only [norm_iteratedFDeriv_zero] using And.intro h.integrable.norm h₀
  · simpa only [norm_iteratedFDeriv_one] using And.intro (rapid_integrable_first h).norm h₁
  · have he : ⇑(SchwartzMap.fderivCLM ℝ Point ℝ h.schwartz) = fderiv ℝ f := rfl
    simpa only [sob_norm_two, he] using
      And.intro (integrable_schwartz_D (SchwartzMap.fderivCLM ℝ Point ℝ h.schwartz)).norm h₂

private theorem rapid_fderiv_sub (h : Rapid f) (k : Rapid g) :
    fderiv ℝ (f - g) = fderiv ℝ f - fderiv ℝ g :=
  funext fun x => fderiv_sub (h.1.differentiable (by simp) x) (k.1.differentiable (by simp) x)

private theorem rapid_second_sub (h : Rapid f) (k : Rapid g) :
    fderiv ℝ (fderiv ℝ (f - g)) = fderiv ℝ (fderiv ℝ f) - fderiv ℝ (fderiv ℝ g) := by
  rw [rapid_fderiv_sub h k]
  exact funext fun x => fderiv_sub
    ((h.1.fderiv_right (m := 1) (by simp)).differentiable_one x)
    ((k.1.fderiv_right (m := 1) (by simp)).differentiable_one x)

end Second

theorem ApproxSob.zero_limit (hu : ApproxSob 0 u) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, SobBound (u n) ε := by
  have h₀ : Tendsto (fun n => ∫ x, ‖u n x‖) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero] using hu.l1
  have h₁ : Tendsto (fun n => ∫ x, ‖fderiv ℝ (u n) x‖) atTop (𝓝 0) := by
    refine tendsto_fderiv_zero (fun n => (hu.1 n).1.of_le (by simp))
      (fun n => (hu.1 n).integrable) (fun n => rapid_integrable_first (hu.1 n)) h₀ ?_
    intro δ hδ
    obtain ⟨N, hN⟩ := hu.2.2 δ hδ
    refine ⟨N, fun n hn m hm => ?_⟩
    simpa only [rapid_fderiv_sub (hu.1 n) (hu.1 m), Pi.sub_apply] using (hN n hn m hm).first
  have h₂ : Tendsto (fun n => ∫ x, ‖fderiv ℝ (fderiv ℝ (u n)) x‖) atTop (𝓝 0) := by
    refine tendsto_fderiv_zero (U := fun n => fderiv ℝ (u n))
      (fun n => (hu.1 n).1.fderiv_right (by simp))
      (fun n => rapid_integrable_first (hu.1 n))
      (fun n => integrable_schwartz_D (SchwartzMap.fderivCLM ℝ Point ℝ (hu.1 n).schwartz)) h₁ ?_
    intro δ hδ
    obtain ⟨N, hN⟩ := hu.2.2 δ hδ
    refine ⟨N, fun n hn m hm => ?_⟩
    simpa only [rapid_second_sub (hu.1 n) (hu.1 m), Pi.sub_apply] using (hN n hn m hm).second
  filter_upwards [h₀.eventually (gt_mem_nhds hε), h₁.eventually (gt_mem_nhds hε),
    h₂.eventually (gt_mem_nhds hε)] with n hn₀ hn₁ hn₂
  exact sobBound_of_rapid (hu.1 n) hn₀.le hn₁.le hn₂.le

theorem ApproxSob.sub (hu : ApproxSob f u) (hv : ApproxSob g v) :
    ApproxSob (f-g) (u-v) := by
  refine ⟨fun n => (hu.1 n).sub (hv.1 n), fun x => (hu.2.1 x).sub (hv.2.1 x), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hu.2.2 (ε/2) (half_pos hε)
  obtain ⟨M, hM⟩ := hv.2.2 (ε/2) (half_pos hε)
  refine ⟨max N M, fun n hn m hm => ?_⟩
  have h := (hN n (le_of_max_le_left hn) m (le_of_max_le_left hm)).sub
    (hM n (le_of_max_le_right hn) m (le_of_max_le_right hm))
    ((hu.1 n).sub (hu.1 m)) ((hv.1 n).sub (hv.1 m))
  rw [add_halves, show (u n - u m) - (v n - v m) = (u-v) n - (u-v) m from by
    simp only [Pi.sub_apply]; abel] at h
  exact h

/-- Sobolev approximation is intrinsic to the pointwise limit. The indices
of the two approximating sequences vary independently. -/
theorem ApproxSob.unique (hu : ApproxSob f u) (hv : ApproxSob f v) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, SobBound (u n - v m) ε := by
  have h := hu.sub hv
  rw [sub_self] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.zero_limit (ε/2) (half_pos hε))
  obtain ⟨M, hM⟩ := hv.2.2 (ε/2) (half_pos hε)
  refine ⟨max N M, fun n hn m hm => ?_⟩
  have h' := (hN n (le_of_max_le_left hn)).sub
    (hM m (le_of_max_le_right hm) n (le_of_max_le_right hn))
    (h.1 n) ((hv.1 m).sub (hv.1 n))
  rw [add_halves, show (u-v) n - (v m - v n) = u n - v m by
    simp only [Pi.sub_apply]; abel] at h'
  exact h'

theorem ApproxSob.tendsto_sob (hu : ApproxSob f u) (h : Rapid f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, SobBound (u n - f) ε := by
  obtain ⟨N, hN⟩ := hu.unique (approxSob_const h) ε hε
  exact (eventually_ge_atTop N).mono fun n hn => hN n hn N le_rfl

theorem XBound.toSob (hf : XBound a f b) (h : Rapid f) : SobBound f b := by
  obtain ⟨u, hu, hb⟩ := hf.2.2
  have ht (ε : ℝ) (hε : 0 < ε) : SobBound f (b+ε) := by
    obtain ⟨n, hn⟩ := (hu.tendsto_sob h ε hε).exists
    have h' := (hb n).sub hn (hu.1 n) ((hu.1 n).sub h)
    rwa [sub_sub_cancel] at h'
  intro i hi
  exact ⟨(ht 1 one_pos i hi).1, le_of_forall_pos_le_add fun ε hε => (ht ε hε i hi).2⟩

theorem xBound_iff_of_rapid (h : Rapid f) : XBound a f b ↔ ModBound a f b ∧ SobBound f b :=
  ⟨fun hf => ⟨hf.2.1, hf.toSob h⟩,
    fun hf => ⟨h.1.continuous, hf.1, _, approxSob_const h, fun _ => hf.2⟩⟩

private theorem rapid_origin : Rapid 0 := by
  refine ⟨contDiff_const, fun i j => ⟨0, fun x => ?_⟩⟩
  simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero, le_refl]

theorem ApproxSob.neg (hu : ApproxSob f u) : ApproxSob (-f) (-u) := by
  have h := (approxSob_const rapid_origin).sub hu
  change ApproxSob (0 - f) (0 - u) at h
  simpa only [zero_sub] using h

theorem ApproxSob.add (hu : ApproxSob f u) (hv : ApproxSob g v) :
    ApproxSob (f + g) (u + v) := by
  simpa only [sub_neg_eq_add] using hu.sub hv.neg

section Embedding

/-- The horizontal derivative and the mixed derivative used for the endpoint embedding. -/
private def hor (f : Field) (x : Point) := fderiv ℝ f x (1,0)

private def mixed (f : Field) (x : Point) := fderiv ℝ (fderiv ℝ f) x (0,1) (1,0)

private theorem mixed_le (f : Field) (x : Point) :
    ‖mixed f x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  unfold mixed
  exact ((ContinuousLinearMap.le_opNorm_of_le _
    (by simp [Prod.norm_def] : ‖((1,0) : Point)‖ ≤ 1)).trans (mul_one _).le).trans
    ((ContinuousLinearMap.le_opNorm_of_le _
      (by simp [Prod.norm_def] : ‖((0,1) : Point)‖ ≤ 1)).trans (mul_one _).le)

private theorem mixed_cont (h : Rapid f) : Continuous (mixed f) :=
  (((h.1.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).clm_apply continuous_const

private theorem hor_ftc (h : Rapid f) (q : ℝ) {l r : ℝ} (hl : l ≤ r) :
    (∫ s in Ioc l r, hor f (s,q)) = f (r,q) - f (l,q) := by
  have hc : Continuous (fun s => hor f (s,q)) :=
    ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_id.prodMk continuous_const)
  have hd (s : ℝ) : HasDerivAt (fun t => f (t,q)) (hor f (s,q)) s :=
    (h.1.differentiable (by simp) (s,q)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t,q)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s q))
  rw [← intervalIntegral.integral_of_le hl]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)

private theorem mixed_ftc (h : Rapid f) (s : ℝ) {l r : ℝ} (hl : l ≤ r) :
    (∫ q in Ioc l r, mixed f (s,q)) = hor f (s,r) - hor f (s,l) := by
  have hc : Continuous (fun q => mixed f (s,q)) :=
    (mixed_cont h).comp (continuous_const.prodMk continuous_id)
  have hd (q : ℝ) : HasDerivAt (fun t => hor f (s,t)) (mixed f (s,q)) q := by
    have hd' := ((h.1.fderiv_right (m := 1) (by simp)).differentiable_one
      (s,q)).hasFDerivAt.comp_hasDerivAt (f := fun t => (s,t)) q
      ((hasDerivAt_const q s).prodMk (hasDerivAt_id' q))
    exact hd'.clm_apply (hasDerivAt_const q ((1,0) : Point))
      |>.congr_deriv (by simp [mixed])
  rw [← intervalIntegral.integral_of_le hl]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q)
    (hc.intervalIntegrable _ _)

private theorem rectangle_le (h : Rapid f) (x : Point) {r : ℝ} (hx : x.1 ≤ r) (hy : x.2 ≤ r) :
    |(f (r,r) - f (x.1,r)) - (f (r,x.2) - f x)| ≤ ∫ z, ‖fderiv ℝ (fderiv ℝ f) z‖ := by
  have hi := integrable_schwartz_D (SchwartzMap.fderivCLM ℝ Point ℝ h.schwartz)
  have hm : Integrable (mixed f) :=
    hi.mono (mixed_cont h).aestronglyMeasurable (ae_of_all _ (mixed_le f))
  let S := Ioc x.1 r ×ˢ Ioc x.2 r
  have hs : IntegrableOn (mixed f) S (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact hm.integrableOn
  have hc (q : ℝ) : IntegrableOn (fun s => hor f (s,q)) (Ioc x.1 r) := by
    have hq : Continuous (fun s => hor f (s,q)) :=
      ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const)
    exact hq.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he := setIntegral_prod (mixed f) hs
  rw [← Measure.volume_eq_prod ℝ ℝ] at he
  simp_rw [fun s => mixed_ftc h s hy] at he
  rw [integral_sub (hc r) (hc x.2), hor_ftc h r hx, hor_ftc h x.2 hx] at he
  have hb := norm_integral_le_integral_norm (μ := volume.restrict S) (mixed f)
  rw [he, Real.norm_eq_abs] at hb
  exact hb.trans ((setIntegral_le_integral hm.norm (ae_of_all _ fun _ => norm_nonneg _)).trans
    (integral_mono hm.norm hi.norm (mixed_le f)))

private theorem radial_limit (h : Rapid f) (p : ℝ → Point)
    (hp : ∀ t, t ≤ ‖p t‖) : Tendsto (fun t => f (p t)) atTop (𝓝 0) := by
  have ht : Tendsto p atTop (cocompact Point) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono hp tendsto_id
  exact h.schwartz.tendsto_cocompact.comp ht

/-- The endpoint inequality follows from the mixed derivative on a quadrant.
No constant depending on the data enters the estimate. -/
theorem rapid_abs_le_second (h : Rapid f) (x : Point) :
    |f x| ≤ ∫ z, ‖fderiv ℝ (fderiv ℝ f) z‖ := by
  have h₀ := radial_limit h (fun r => (r,r)) (fun r =>
    (le_abs_self r).trans (norm_fst_le (r,r)))
  have h₁ := radial_limit h (fun r => (x.1,r)) (fun r =>
    (le_abs_self r).trans (norm_snd_le (x.1,r)))
  have h₂ := radial_limit h (fun r => (r,x.2)) (fun r =>
    (le_abs_self r).trans (norm_fst_le (r,x.2)))
  have ht := ((h₀.sub h₁).sub (h₂.sub (tendsto_const_nhds (x := f x)))).abs
  simp only [sub_zero, zero_sub, neg_neg] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop x.1, eventually_ge_atTop x.2] with r hx hy
  exact rectangle_le h x hx hy

theorem SobBound.abs (hf : SobBound f b) (h : Rapid f) (x : Point) : |f x| ≤ b :=
  (rapid_abs_le_second h x).trans hf.second

theorem ApproxSob.uniform (hu : ApproxSob f u) : TendstoUniformly u f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hu.2.2 (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn x
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto (((hu.2.1 x).sub tendsto_const_nhds).abs) ?_)
    (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hN m hm n hn).abs ((hu.1 m).sub (hu.1 n)) x

end Embedding

/-- A common bound persists, up to arbitrary slack, on every approximating family. -/
theorem XBound.approx_sob (hf : XBound a f b) (hu : ApproxSob f u)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, SobBound (u n) (b+ε) := by
  obtain ⟨v, hv, hvb⟩ := hf.2.2
  obtain ⟨N, hN⟩ := hv.unique hu ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := (hvb N).sub (hN N le_rfl n hn) (hv.1 N) ((hv.1 N).sub (hu.1 n))
  rwa [sub_sub_cancel] at h

theorem ApproxSob.continuous (hu : ApproxSob f u) : Continuous f :=
  hu.uniform.continuous (Eventually.frequently (Eventually.of_forall fun n => (hu.1 n).1.continuous))

theorem ApproxSob.integrable (hu : ApproxSob f u) : Integrable f := by
  obtain ⟨N, hN⟩ := hu.2.2 1 one_pos
  have hi : Integrable (u N - f) :=
    (sobFatou (F := fun m => u N - u m)
      (fun m => (hu.1 N).integrable.sub (hu.1 m).integrable)
      (fun x => tendsto_const_nhds.sub (hu.2.1 x))
      ((eventually_ge_atTop N).mono fun m hm => (hN N le_rfl m hm).l1.2)).1
  simpa only [sub_sub_cancel] using (hu.1 N).integrable.sub hi

theorem ApproxSob.decay (hu : ApproxSob f u) : Tendsto f (cocompact Point) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hu.uniform (ε/2) (half_pos hε)).exists
  filter_upwards [Metric.tendsto_nhds.mp (hu.1 n).schwartz.tendsto_cocompact (ε/2)
    (half_pos hε)] with x hx
  exact (dist_triangle _ (u n x) _).trans_lt
    ((add_lt_add (hn x) hx).trans_eq (add_halves ε))

theorem ApproxSob.shift (hu : ApproxSob f u) (N : ℕ) :
    ApproxSob f (fun n => u (n + N)) := by
  have ht : Tendsto (fun n => n + N) atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_add_right n N) tendsto_id
  refine ⟨fun n => hu.1 (n+N), fun x => (hu.2.1 x).comp ht, ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := hu.2.2 ε hε
  exact ⟨M, fun n hn m hm => hM _ (hn.trans (Nat.le_add_right n N))
    _ (hm.trans (Nat.le_add_right m N))⟩

/-- An eventual strict Sobolev budget can be tested on any one approximation. -/
theorem smallX_iff_approx (hu : ApproxSob f u) :
    SmallX a f b ↔ ∃ c < b, ModBound a f c ∧ ∀ᶠ n in atTop, SobBound (u n) c := by
  constructor
  · rintro ⟨c, hc, hf⟩
    have hε : 0 < (b-c)/2 := by linarith
    refine ⟨c + (b-c)/2, by linarith, ?_, hf.approx_sob hu _ hε⟩
    exact ⟨fun x => (hf.2.1.1 x).trans (le_add_of_nonneg_right hε.le), hf.2.1.2.1,
      hf.2.1.2.2.trans (le_add_of_nonneg_right hε.le)⟩
  · rintro ⟨c, hc, hm, hs⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hs
    exact ⟨c, hc, hu.continuous, hm, _, hu.shift N, fun n => hN _ (Nat.le_add_left _ _)⟩

section ExactBound

private theorem rapid_scalar (h : Rapid f) (r : ℝ) : Rapid (r • f) := by
  refine ⟨h.1.const_smul r, fun i j => ?_⟩
  obtain ⟨B, hB⟩ := h.2 i j
  refine ⟨‖r‖ * B, fun x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (h.1.contDiffAt.of_le (by simp)), norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

theorem SobBound.smul (hf : SobBound f b) (h : Rapid f) (r : ℝ) : SobBound (r • f) (|r| * b) := by
  intro i hi
  obtain ⟨fi, fb⟩ := hf i hi
  have he : iteratedFDeriv ℝ i (r • f) = r • iteratedFDeriv ℝ i f :=
    funext fun x => iteratedFDeriv_const_smul_apply (h.1.contDiffAt.of_le (by simp))
  rw [he]
  refine ⟨fi.smul r, ?_⟩
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul]
  exact mul_le_mul_of_nonneg_left fb (abs_nonneg _)

theorem ApproxSob.reindex (hu : ApproxSob f u) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ApproxSob f (u ∘ k) := by
  refine ⟨fun n => hu.1 (k n), fun x => (hu.2.1 x).comp hk, ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := hu.2.2 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hk.eventually (eventually_ge_atTop M))
  exact ⟨N, fun n hn m hm => hM _ (hN n hn) _ (hN m hm)⟩

theorem approxSob_zero_iff (h : ∀ n, Rapid (u n)) :
    ApproxSob 0 u ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, SobBound (u n) ε := by
  refine ⟨fun hu => hu.zero_limit, fun hc => ⟨h, ?_, ?_⟩⟩
  · intro x
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc (ε/2) (half_pos hε)] with n hn
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    exact (hn.abs (h n) x).trans_lt (half_lt_self hε)
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hc (ε/2) (half_pos hε))
    refine ⟨N, fun n hn m hm => ?_⟩
    simpa only [add_halves] using (hN n hn).sub (hN m hm) (h n) (h m)

/-- The non-strict bound can also be checked on an arbitrary approximation.
The converse rescales a diagonal subsequence, using positive denominators
even if the target bound is zero. -/
theorem xBound_iff_approx (hu : ApproxSob f u) :
    XBound a f b ↔ ModBound a f b ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, SobBound (u n) (b+ε) := by
  refine ⟨fun hf => ⟨hf.2.1, hf.approx_sob hu⟩, ?_⟩
  rintro ⟨hm, hc⟩
  have hb : 0 ≤ b := (abs_nonneg _).trans (hm.1 0)
  let δ (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ k ≥ n, SobBound (u k) (b+δ n) :=
    ((eventually_ge_atTop n).and (hc _ (hp n))).exists
  choose k hk hk' using hex
  let w := u ∘ k
  have hw : ApproxSob f w := hu.reindex (tendsto_atTop_mono hk tendsto_id)
  have hw' (n : ℕ) : SobBound (w n) (b+δ n) := hk' n
  let r (n : ℕ) := δ n / (b+δ n)
  let z (n : ℕ) := r n • w n
  have hr (n : ℕ) : 0 ≤ r n := div_nonneg (hp n).le (add_nonneg hb (hp n).le)
  have hd (n : ℕ) : 0 < b+δ n := add_pos_of_nonneg_of_pos hb (hp n)
  have he (n : ℕ) : r n * (b+δ n) = δ n := div_mul_cancel₀ _ (hd n).ne'
  have hz : ApproxSob 0 z := by
    apply (approxSob_zero_iff (fun n => rapid_scalar (hw.1 n) (r n))).mpr
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    refine ((hw' n).smul (hw.1 n) (r n)).mono ?_
    rw [abs_of_nonneg (hr n), he]
    exact hn.le
  refine ⟨hu.continuous, hm, w-z, by simpa only [sub_zero] using hw.sub hz, fun n => ?_⟩
  have hl : r n ≤ 1 := (div_le_one (hd n)).mpr (le_add_of_nonneg_left hb)
  have hs : (w-z) n = (1 - r n) • w n := by
    rw [sub_smul, one_smul]
    rfl
  rw [hs]
  refine ((hw' n).smul (hw.1 n) (1 - r n)).mono ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hl), sub_mul, one_mul, he, add_sub_cancel_right]

end ExactBound

theorem xBound_of_forall_pos_le_add (h : ∀ ε : ℝ, 0 < ε → XBound a f (b+ε)) :
    XBound a f b := by
  obtain ⟨u, hu, _⟩ := (h 1 one_pos).2.2
  apply (xBound_iff_approx hu).mpr
  refine ⟨⟨fun x => le_of_forall_pos_le_add fun ε hε => (h ε hε).2.1.1 x,
    (h 1 one_pos).2.1.2.1, le_of_forall_pos_le_add fun ε hε => (h ε hε).2.1.2.2⟩, ?_⟩
  intro ε hε
  simpa only [add_assoc, add_halves] using
    (h (ε/2) (half_pos hε)).approx_sob hu (ε/2) (half_pos hε)

end LogEuler.Plane.Rough
