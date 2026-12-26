/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.InitialEnergy
public import LogEuler.Tail.Scalar
import LogEuler.Zoom.PlancherelPair
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Transport of the squared scalar gradient by a bilipschitz flow. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff
namespace LogEuler.Plane.Pulse

/-- For the maximum norm, planar volume equals the two-dimensional
Hausdorff measure. Only a one-sided measure bound is needed. -/
private theorem transport_integral {k : ℝ≥0} {F : Point → Point}
    (hl : LipschitzWith k F) (ha : AntilipschitzWith k F)
    {G : Point → ℝ} (hg : Continuous G) (h0 : ∀ x, 0 ≤ G x) (hi : Integrable G) :
    Integrable (fun x => G (F x)) ∧ (∫ x, G (F x)) ≤ (k:ℝ)^2 * ∫ x, G x := by
  have hμ : Measure.map F (volume : Measure Point) ≤ (k:ℝ≥0∞)^2 • volume := by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.map_apply hl.continuous.measurable hs, smul_apply, smul_eq_mul]
    simpa only [hausdorffMeasure_prod_real, ENNReal.rpow_two] using
      ha.hausdorffMeasure_preimage_le (by norm_num : (0:ℝ) ≤ 2) s
  have hj : Integrable G ((k:ℝ≥0∞)^2 • volume) := hi.smul_measure (by finiteness)
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hl.continuous.measurable.aemeasurable).mp
    (hj.mono_measure hμ), ?_⟩
  rw [← integral_map hl.continuous.measurable.aemeasurable hg.aestronglyMeasurable]
  refine (integral_mono_measure hμ (Eventually.of_forall h0) hj).trans_eq ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow, ENNReal.coe_toReal]

/-- Under a uniform velocity-gradient cap, the differential and the volume distortion
each cost at most the square of the flow's Lipschitz bound. This argument
works on the entire slab and does not require support or symmetry. -/
theorem propagation_bound {m : ℝ → ℝ} {f T θ u B}
    (h : Closed m f T θ u) (hb : 0 ≤ B) (hu : Cap u T B) {t : ℝ} (ht : t ∈ Icc 0 T) :
    initialEnergy (θ t) ≤ exp (B*t)^4 * initialEnergy f := by
  have hvel (s : ℝ) (hs : s ∈ Icc 0 T) (x y : Point) :
      ‖u s x - u s y‖ ≤ B * ‖x-y‖ := by
    have hd (z : Point) : DifferentiableAt ℝ (u s) z := by
      have hd' := ((h.2.2.2.1.differentiableOn (by simp)) (s,z) ⟨hs, mem_univ _⟩).hasFDerivWithinAt
      exact (hd'.comp_hasFDerivAt z (hasFDerivAt_prodMk_right (𝕜 := ℝ) s z)
        (Eventually.of_forall fun w => ⟨hs, mem_univ w⟩)).differentiableAt
    exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => hu s hs z) (mem_univ y) (mem_univ x)
  obtain ⟨Φ, hp, hgroup, hbi⟩ := h.bilipschitz_flow hb hvel
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, h.1.le⟩
  let F := fun x : Point => Φ t x 0
  let k : ℝ≥0 := ⟨exp (B*t), (exp_pos _).le⟩
  have hback (x y : Point) : ‖Φ t x 0 - Φ t y 0‖ ≤ (k:ℝ) * ‖x-y‖ := by
    have hh := hbi t ht 0 h0 x y
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at hh
    exact hh
  have hl : LipschitzWith k F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    exact hback x y
  have ha : AntilipschitzWith k F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    have hh := hbi 0 h0 t ht (Φ t x 0) (Φ t y 0)
    rw [hgroup t ht 0 h0 t ht x, hgroup t ht 0 h0 t ht y, (hp t ht x).2,
      (hp t ht y).2, sub_zero, abs_of_nonneg ht.1] at hh
    rw [dist_eq_norm,dist_eq_norm]
    exact hh
  have hf : Rapid f := h.2.1 ▸ h.rapid_at h0
  let G := fun x => ‖fderiv ℝ f x‖^2
  have hg : Continuous G := (hf.1.continuous_fderiv (by simp)).norm.pow 2
  obtain ⟨hi,hmass⟩ := transport_integral hl ha hg (fun _ => sq_nonneg _)
    (Zoom.gradient_norm_integrable hf)
  have hpt (x : Point) : ‖fderiv ℝ (θ t) x‖^2 ≤ (k:ℝ)^2 * G (F x) := by
    have hgrad := Picard.Tail.gradient_of_inverse h ht (hp t ht) k.coe_nonneg hback x
    exact (pow_le_pow_left₀ (norm_nonneg _) hgrad 2).trans_eq (by rw [mul_pow, mul_comm])
  calc
    initialEnergy (θ t) ≤ ∫ x, (k:ℝ)^2 * G (F x) :=
      integral_mono (Zoom.gradient_norm_integrable (h.rapid_at ht)) (hi.const_mul _) hpt
    _ = (k:ℝ)^2 * ∫ x, G (F x) := integral_const_mul _ _
    _ ≤ (k:ℝ)^2 * ((k:ℝ)^2 * initialEnergy f) :=
      mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
    _ = exp (B*t)^4 * initialEnergy f := by
      change (k:ℝ)^2 * ((k:ℝ)^2 * initialEnergy f) = (k:ℝ)^4 * initialEnergy f
      ring

/-- A uniform propagation constant for short capped solutions. -/
theorem propagation :
    ∃ K : ℝ, 0 < K ∧ ∀ {m : ℝ → ℝ} {f T θ u B}, SymbolBound m → Shell f →
      Closed m f T θ u → 1 ≤ B → B*T ≤ 1 → Cap u T B →
      ∀ t ∈ Icc 0 T, initialEnergy (θ t) ≤ K * initialEnergy f := by
  refine ⟨81, by norm_num, ?_⟩
  intro m f T θ u B _ _ h hb hT hu t ht
  have hb' := zero_le_one.trans hb
  have he : exp (B*t) ≤ 3 :=
    (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ht.2 hb').trans hT)).trans exp_one_lt_three.le
  refine (propagation_bound h hb' hu ht).trans
    (mul_le_mul_of_nonneg_right ?_ (initialEnergy_nonneg f))
  exact (pow_le_pow_left₀ (exp_pos _).le he 4).trans_eq (by norm_num)

end LogEuler.Plane.Pulse
