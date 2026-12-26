/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.TransportLimit
import LogEuler.Differentiation
import LogEuler.Moments
import LogEuler.Slope
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth solutions of the exact Fourier law satisfy weak transport. Compactly supported
tests justify spatial integration by parts and absolute Fubini on every closed subslab. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {f : Field} {T t : ℝ} {θ : History} {u : Wind} {φ : Field}

private theorem direction_zero {q : Field} (hq : Test q) (v : Point) :
    Integrable (fun x => fderiv ℝ q x v) ∧ (∫ x, fderiv ℝ q x v) = 0 := by
  have hc : Continuous (fun x => fderiv ℝ q x v) :=
    (hq.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := hc.integrable_of_hasCompactSupport (hq.2.fderiv_apply ℝ v) (μ := volume)
  refine ⟨hi, ?_⟩
  let : Measure.IsAddHaarMeasure (volume : Measure Point) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Point => (1 : ℝ)) (g := q) (v := v) (μ := volume)
    (by simp) (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using
      (hq.1.continuous.integrable_of_hasCompactSupport hq.2 (μ := volume)))
    (fun _ _ => differentiableAt_const _) (fun x _ => hq.1.differentiable (by simp) x)
  simpa using eq

private theorem expand (D : Point →L[ℝ] ℝ) (v : Point) :
    D v = v.1 * D (1, 0) + v.2 * D (0, 1) := by
  calc
    D v = D (v.1 • (1, 0) + v.2 • (0, 1)) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private def rate (θ : History) (u : Wind) (φ : Field) (s : ℝ) (x : Point) : ℝ :=
  -(fderiv ℝ (θ s) x (u s x)) * φ x

private theorem spatial_identity (hm : SymbolBound m) (h : Closed m f T θ u)
    (hφ : Test φ) (ht : t ∈ Icc 0 T) :
    (∫ x, rate θ u φ t x) = ∫ x, flux θ u φ t x := by
  have hv := (h.2.2.2.2.2 t ht).2.1
  have hM := (h.rapid_at ht).moments
  have hg := (h.rapid_at ht).1
  have hu := hv.smooth_of_bound hm hM
  let A : Point → Point := (θ t * φ) • u t
  have ha : ContDiff ℝ ∞ A := (hg.mul hφ.1).smul hu
  have hk : HasCompactSupport A := (hφ.2.mul_left (f := θ t)).smul_right (f' := u t)
  have h₁ := direction_zero (q := fun x => (A x).1)
    ⟨ha.fst, hk.comp_left (g := Prod.fst) rfl⟩ (1, 0)
  have h₂ := direction_zero (q := fun x => (A x).2)
    ⟨ha.snd, hk.comp_left (g := Prod.snd) rfl⟩ (0, 1)
  have he (x : Point) :
      flux θ u φ t x - rate θ u φ t x =
        fderiv ℝ (fun y => (A y).1) x (1, 0) + fderiv ℝ (fun y => (A y).2) x (0, 1) := by
    have dh := (hg.differentiable (by simp) x).hasFDerivAt
    have dp := (hφ.1.differentiable (by simp) x).hasFDerivAt
    have du := (hu.differentiable (by simp) x).hasFDerivAt
    have da := (dh.mul dp).smul du
    have hdiv := add_eq_zero_iff_eq_neg.mp (hv.divergence_of_bound hm hM x)
    let W : Point → Point := fun v => (θ t x * φ x) • fderiv ℝ (u t) x v +
      (θ t x * fderiv ℝ φ x v + φ x * fderiv ℝ (θ t) x v) • u t x
    have eq₁ (v : Point) : fderiv ℝ (fun y => (A y).1) x v = (W v).1 :=
      DFunLike.congr_fun da.fst.fderiv v
    have eq₂ (v : Point) : fderiv ℝ (fun y => (A y).2) x v = (W v).2 :=
      DFunLike.congr_fun da.snd.fderiv v
    rw [eq₁, eq₂, flux, rate, expand (fderiv ℝ φ x) (u t x),
      expand (fderiv ℝ (θ t) x) (u t x)]
    simp only [W, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    rw [hdiv]
    ring
  have hi : Integrable (rate θ u φ t) :=
    (((hg.continuous_fderiv (by simp)).clm_apply hu.continuous).neg.mul
      hφ.1.continuous).integrable_of_hasCompactSupport (hφ.2.mul_left
        (f := fun x => -(fderiv ℝ (θ t) x (u t x))))
  apply (sub_eq_zero.mp ?_).symm
  rw [← integral_sub (hφ.integrable_flux hg.continuous hu.continuous) hi, funext he,
    integral_add h₁.1 h₂.1, h₁.2, h₂.2, add_zero]

private theorem on_test {F : History} {K : Set Point} (hK : IsCompact K)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hz : ∀ s ∈ Icc 0 T, ∀ x ∉ K, F s x = 0) :
    ContinuousOn (fun s => ∫ x, F s x) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hc.mono (prod_mono (Subset.refl _) (subset_univ K)))
  have hi : Integrable (K.indicator (fun _ => C)) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  refine continuousOn_of_dominated (F := F) ?_ ?_ hi ?_
  · intro s hs
    have hf : Continuous (F s) :=
      hc.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hs, mem_univ x⟩)
    exact hf.aestronglyMeasurable
  · intro s hs
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hC (s,x) ⟨hs,hx⟩
    · rw [indicator_of_notMem hx, hz s hs x hx, norm_zero]
  · filter_upwards with x
    exact hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, mem_univ x⟩)

private theorem time_identity {F G : History} {K : Set Point} (hK : IsCompact K)
    (ht : t ∈ Icc 0 T)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hd : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (he : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => F r x) (G s x) s)
    (hz : ∀ s, ∀ x ∉ K, F s x = 0)
    (hz' : ∀ s, ∀ x ∉ K, G s x = 0) :
    (∫ x, F t x) = (∫ x, F 0 x) + ∫ s in (0:ℝ)..t, ∫ x, G s x := by
  have hsub : (Icc 0 t ×ˢ K) ⊆ Icc 0 T ×ˢ (univ : Set Point) :=
    prod_mono (Icc_subset_Icc_right ht.2) (subset_univ K)
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict (Icc 0 t)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hd.mono hsub).integrableOn_compact (isCompact_Icc.prod hK)
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) : IntegrableOn (F s) K := by
    have hs' : ContinuousOn (F s) K :=
      (hc.mono hsub).comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hs, hx⟩)
    exact hs'.integrableOn_compact hK
  have hsub' (x : Point) (hx : x ∈ K) :
      (∫ s in Icc 0 t, G s x) = F t x - F 0 x := by
    have hF : ContinuousOn (fun s => F s x) (Icc 0 t) :=
      (hc.mono hsub).comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hx⟩)
    have hG : ContinuousOn (fun s => G s x) (Icc 0 t) :=
      (hd.mono hsub).comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hx⟩)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF
      (fun s hs => he s ⟨hs.1, hs.2.trans_le ht.2⟩ x) (hG.intervalIntegrable_of_Icc ht.1)
  have hg : (fun s => ∫ x in K, G s x) = (fun s => ∫ x, G s x) :=
    funext fun s => setIntegral_eq_integral_of_forall_compl_eq_zero (hz' s)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hz t),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (hz 0),
    add_comm, ← sub_eq_iff_eq_add, ← integral_sub (hf t ⟨ht.1, le_rfl⟩) (hf 0 ⟨le_rfl, ht.1⟩),
    ← setIntegral_congr_fun hK.measurableSet hsub', ← integral_integral_swap hi, hg,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]

/-- The exact symbol fixes the divergence-free velocity. Integrating the classical
equation against spatial tests therefore gives the weak transport identity. -/
theorem transport_of_closed (hm : SymbolBound m) (h : Closed m f T θ u) : Transport T θ u := by
  intro φ hφ
  have hc := h.2.2.1.continuousOn
  have hu := h.2.2.2.1.continuousOn
  have hp : ContinuousOn (fun p : ℝ × Point => φ p.2) (Icc 0 T ×ˢ univ) :=
    (hφ.1.continuous.comp continuous_snd).continuousOn
  have hd : ContinuousOn (Function.uncurry (flux θ u φ)) (Icc 0 T ×ˢ univ) :=
    hc.mul (((hφ.1.continuous_fderiv (by simp)).comp
      continuous_snd).continuousOn.clm_apply hu)
  refine ⟨?_, on_test (hφ.2.fderiv ℝ) hd ?_, ?_⟩
  · intro s hs
    have hv : Continuous (u s) :=
      hu.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨hs, mem_univ x⟩)
    exact hφ.integrable_flux (h.rapid_at hs).1.continuous hv
  · intro s _ x hx
    simp [flux, image_eq_zero_of_notMem_tsupport hx]
  · intro t ht
    have hg : ContinuousOn (Function.uncurry (rate θ u φ)) (Icc 0 T ×ˢ univ) :=
      (h.continuous_spatial_derivative.clm_apply hu).neg.mul hp
    have he : (∫ s in (0:ℝ)..t, ∫ x, rate θ u φ s x) =
        ∫ s in (0:ℝ)..t, ∫ x, flux θ u φ s x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact fun s hs => spatial_identity hm h hφ (Icc_subset_Icc_right ht.2 hs)
    rw [← he]
    refine time_identity (F := fun s x => θ s x * φ x) hφ.2 ht (hc.mul hp) hg ?_ ?_ ?_
    · intro s hs x
      have hq := (h.2.2.2.2.2 s (Ioo_subset_Icc_self hs)).2.2 x
      exact (hq.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).mul_const (φ x)
    · intro s x hx
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    · intro s x hx
      rw [rate, image_eq_zero_of_notMem_tsupport hx, mul_zero]

end LogEuler.Plane.Rough
