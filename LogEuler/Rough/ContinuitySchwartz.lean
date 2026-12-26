/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
public import LogEuler.Rough.EvolveMaterial
public import LogEuler.All.Window
public import LogEuler.Slope
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Continuity in the full Schwartz topology

Every mixed spatial differential of a smooth slab is continuous up to
the two time faces. One extra spatial weight makes the tails uniformly
small for each Schwartz seminorm. This also controls the original angular
Fourier transform in the same topology.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal FourierTransform SchwartzMap ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {f : Field} {T t : ℝ} {θ : History} {u : Wind}

private theorem spatial_jets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → Point → E} (hT : 0 < T)
    (h : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc 0 T ×ˢ univ)) (j : ℕ) :
    ContinuousOn (fun p : ℝ × Point => iteratedFDeriv ℝ j (A p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  induction j generalizing E with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ Point E).symm.continuous.comp_continuousOn
      h.continuousOn
  | succ n ih =>
    simp_rw [iteratedFDeriv_succ_eq_comp_right]
    exact (continuousMultilinearCurryRightEquiv' ℝ n Point E).symm.continuous.comp_continuousOn
      (ih (smooth_space hT h))

private theorem uniform_tail {E : Type} [NormedAddCommGroup E] {A : ℝ → Point → E}
    (hc : ContinuousOn (Function.uncurry A) (Icc 0 T ×ˢ univ))
    {C : ℝ} (htail : ∀ r ∈ Icc 0 T, ∀ x : Point, (1+‖x‖) * ‖A r x‖ ≤ C)
    (ht : t ∈ Icc 0 T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[Icc 0 T] t, ∀ x, ‖A r x - A t x‖ ≤ ε := by
  let R := C / (ε/2)
  have hu := (isCompact_Icc.prod (isCompact_closedBall (0 : Point) R)).uniformContinuousOn_of_continuous
    (hc.mono (prod_mono (Subset.refl _) (subset_univ _)))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds t hδ)] with r hr hr'
  intro x
  rcases le_or_gt ‖x‖ R with hx | hx
  · have hx' := mem_closedBall_zero_iff.mpr hx
    rw [← dist_eq_norm]
    refine (hsmall (r,x) ⟨hr,hx'⟩ (t,x) ⟨ht,hx'⟩ ?_).le
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using Metric.mem_ball.mp hr'
  · have hv (s : ℝ) (hs : s ∈ Icc 0 T) : ‖A s x‖ ≤ ε / 2 := by
      apply (mul_le_mul_iff_right₀ (show 0 < 1 + ‖x‖ by positivity)).mp
      exact (htail s hs x).trans
        (((div_lt_iff₀ (half_pos he)).mp hx).le.trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (half_pos he).le))
    exact (norm_sub_le _ _).trans ((add_le_add (hv r hr) (hv t ht)).trans_eq (add_halves ε))

/-- The zero extension is only used as a representative outside the slab.
Every estimate below is relative to its time interval. -/
private def slabDifference (h : Closed m f T θ u) (ht : t ∈ Icc 0 T)
    (r : ℝ) : 𝓢(Point, ℝ) :=
  if hr : r ∈ Icc 0 T then ((h.rapid_at hr).sub (h.rapid_at ht)).schwartz else 0

private theorem diff_zero (h : Closed m f T θ u) (ht : t ∈ Icc 0 T) :
    Tendsto (slabDifference h ht) (𝓝[Icc 0 T] t) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ Point ℝ).tendsto_nhds]
  rintro ⟨k,n⟩ ε he
  let A := fun r x => ‖x‖^k • iteratedFDeriv ℝ n (θ r) x
  have hc : ContinuousOn (Function.uncurry A) (Icc 0 T ×ˢ univ) :=
    (continuous_snd.norm.pow k).continuousOn.smul (spatial_jets h.1 h.2.2.1 n)
  obtain ⟨C,hC⟩ := h.2.2.2.2.1 (k+1) n
  have htail (r : ℝ) (hr : r ∈ Icc 0 T) (x : Point) :
      (1+‖x‖) * ‖A r x‖ ≤ C := by
    unfold A
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc]
    refine le_trans ?_ (hC r hr x)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (le_add_of_nonneg_left zero_le_one) _) (by positivity)) (norm_nonneg _)
  filter_upwards [eventually_mem_nhdsWithin,
    uniform_tail hc htail ht (half_pos he)] with r hr hr'
  rw [sub_zero,slabDifference,dite_eq_left hr]
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _
    (half_pos he).le ?_) (half_lt_self he)
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (θ r - θ t) x‖ ≤ ε / 2
  rw [iteratedFDeriv_sub_apply ((h.rapid_at hr).1.contDiffAt.of_le (by simp))
      ((h.rapid_at ht).1.contDiffAt.of_le (by simp))]
  have hz := hr' x
  unfold A at hz
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at hz
  exact hz

private theorem small_seminorms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → 𝓢(Point,E)} {l : Filter ℝ} (hF : Tendsto F l (𝓝 0))
    (k n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in l, ∀ i ≤ n, ∀ x : Point,
      (1+‖x‖)^k * ‖iteratedFDeriv ℝ i (F r) x‖ ≤ ε := by
  have hh := ((schwartz_withSeminorms ℝ Point E).tendsto_nhds' F 0).mp hF
    (Finset.Iic (k,n)) (ε / 2^k) (by positivity)
  filter_upwards [hh] with r hr
  rw [sub_zero,lt_div_iff₀ (by positivity),mul_comm] at hr
  intro i hi x
  exact (SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k,n)) le_rfl hi (F r) x).trans hr.le

/-- All bounded-order weighted spatial derivatives of a smooth solution
are continuous in time in the uniform topology. -/
theorem smooth_weighted_difference (h : Closed m f T θ u) (ht : t ∈ Icc 0 T)
    (k n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[Icc 0 T] t, ∀ i ≤ n, ∀ x : Point,
      (1+‖x‖)^k * ‖iteratedFDeriv ℝ i (θ r - θ t) x‖ ≤ ε := by
  filter_upwards [eventually_mem_nhdsWithin,
    small_seminorms (diff_zero h ht) k n he] with r hr hsmall
  rw [slabDifference,dite_eq_left hr] at hsmall
  exact hsmall

private def spectrumOp (F : 𝓢(Point,ℝ)) : 𝓢(Point,Point) :=
  let A := SchwartzMap.postcompCLM Complex.ofRealCLM F
  let B := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) A
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ frequencyScale (𝓕 B)).postcompCLM
    Complex.equivRealProdCLM.toContinuousLinearMap

private theorem spectrum_cont : Continuous spectrumOp := by
  let A : 𝓢(Point,ℝ) →L[ℝ] 𝓢(Point,ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM
  let B : 𝓢(Point,ℂ) →L[ℂ] 𝓢(WithLp 2 Point,ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)
  let C : 𝓢(WithLp 2 Point,ℂ) →L[ℂ] 𝓢(Point,ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ frequencyScale
  let D : 𝓢(Point,ℂ) →L[ℝ] 𝓢(Point,Point) :=
    SchwartzMap.postcompCLM Complex.equivRealProdCLM.toContinuousLinearMap
  exact D.continuous.comp (C.continuous.comp
    (FourierTransform.continuous_fourier.comp (B.continuous.comp A.continuous)))

/-- The exact transform with angular frequency enjoys the same family
of uniform weighted estimates, with no division at frequency zero. -/
theorem smooth_transform_difference (h : Closed m f T θ u) (ht : t ∈ Icc 0 T)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝[Icc 0 T] t, ∀ x : Point,
      (1+‖x‖)^k * ‖transform (θ r - θ t) x‖ ≤ ε := by
  have hf : Tendsto (spectrumOp ∘ slabDifference h ht) (𝓝[Icc 0 T] t) (𝓝 0) := by
    have hzero : spectrumOp 0 = 0 := by simp [spectrumOp]
    simpa only [hzero] using (spectrum_cont.tendsto 0).comp (diff_zero h ht)
  filter_upwards [eventually_mem_nhdsWithin,
    small_seminorms hf k 0 he] with r hr hsmall
  intro x
  have hx := hsmall 0 le_rfl x
  rw [norm_iteratedFDeriv_zero, Function.comp_apply, slabDifference,dite_eq_left hr] at hx
  rw [← (((h.rapid_at hr).sub (h.rapid_at ht)).spectrum_apply x)]
  exact hx

end LogEuler.Plane.Rough
