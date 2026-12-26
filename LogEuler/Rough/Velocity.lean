/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.VelocityWeight
public import LogEuler.Rough.VelocityTransform
public import LogEuler.Rough.Solution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The exact Fourier velocity for rough scalars

Two integrable derivatives of the smooth approximants give an integrable
majorant independent of the approximation and the evaluation point. Passing
to the limit preserves absolute convergence at every point of the plane.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a b c : ℝ} {f : Field} {g : ℕ → Field}
  {v : ℕ → VectorField} {u : VectorField}

namespace Fourier

theorem wave_tendsto (m : ℝ → ℝ) (hf : Integrable f) (hg : ∀ n, Integrable (g n))
    (hl : Tendsto (fun n => ∫ x, ‖g n x - f x‖) atTop (𝓝 0)) (x k : Point) :
    Tendsto (fun n => wave m (g n) x k) atTop (𝓝 (wave m f x k)) := by
  have ht := transform_tendsto hf hg hl k
  exact (((ht.fst_nhds.mul_const (sin (dot k x))).add
    (ht.snd_nhds.mul_const (cos (dot k x)))).neg).smul tendsto_const_nhds

private theorem phase_le (z : Point) (t : ℝ) :
    ‖-(z.1*sin t + z.2*cos t)‖ ≤ 2 * ‖z‖ := by
  rw [norm_neg,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_eq_abs (sin t)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)).trans (norm_fst_le z)
  · rw [norm_mul,Real.norm_eq_abs (cos t)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans (norm_snd_le z)

theorem wave_le (m : ℝ → ℝ) (hb : ∀ k, ‖transform f k‖ * (1+‖k‖^2) ≤ 2*b)
    (x k : Point) : ‖wave m f x k‖ ≤ 4*b * weight m k := by
  simp only [wave,norm_smul]
  have h := (le_div_iff₀ (by positivity : 0 < 1+‖k‖^2)).mpr (hb k)
  refine (mul_le_mul_of_nonneg_right ((phase_le _ _).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))) (norm_nonneg _)).trans_eq ?_
  unfold weight
  ring

theorem wave_continuous (m : ℝ → ℝ) (f : Field) (k : Point) :
    Continuous (fun x => wave m f x k) := by
  simp only [wave,dot]
  fun_prop

end Fourier

open LogEuler.Plane.Rough.Fourier

/-- A pointwise limit of velocities suffices. This stronger closedness
statement only needs integrability of the limiting scalar. -/
theorem velocity_limit_integrable
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hf : Integrable f) (hg : ∀ n, Rapid (g n)) (hs : ∀ n, SobBound (g n) c)
    (hl : Tendsto (fun n => ∫ x, ‖g n x - f x‖) atTop (𝓝 0))
    (hv : ∀ n, Velocity m (g n) (v n))
    (hu : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    Velocity m f u := by
  refine ⟨hf,phase_integrable hf,fun x => ?_⟩
  have ht := wave_tendsto m hf (fun n => (hg n).integrable) hl x
  have hmeas (n : ℕ) := ((hv n).2.2 x).1.aestronglyMeasurable
  have hi := (weight_integrable hm).const_mul (4*c)
  have hb (n : ℕ) := wave_le m ((hs n).transform_le (hg n)) x
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas
    (Eventually.of_forall ht)) ?_, ?_⟩
  · exact Eventually.of_forall fun k =>
      le_of_tendsto (ht k).norm (Eventually.of_forall fun n => hb n k)
  have hlim := tendsto_integral_of_dominated_convergence _ hmeas hi
    (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall ht)
  refine tendsto_nhds_unique (hu x) ((hlim.const_smul (((2*π)^2)⁻¹ : ℝ)).congr' ?_)
  exact Eventually.of_forall fun n => ((hv n).2.2 x).2.symm

theorem velocity_limit
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hf : XBound a f b) (hg : ∀ n, Rapid (g n)) (hs : ∀ n, SobBound (g n) c)
    (hl : Tendsto (fun n => ∫ x, ‖g n x - f x‖) atTop (𝓝 0))
    (hv : ∀ n, Velocity m (g n) (v n))
    (hu : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) :
    Velocity m f u :=
  velocity_limit_integrable hm hf.l1.1 hg hs hl hv hu

theorem XBound.wave_integrable (hf : XBound a f b)
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)) (x : Point) :
    Integrable (wave m f x) := by
  obtain ⟨g,hg,_⟩ := hf.2.2
  have hmeas (n : ℕ) : AEStronglyMeasurable (wave m (g n) x) volume := by
    obtain ⟨w,hw,_⟩ := (hg.1 n).moments.existsUnique_velocity_of_bound
      (symbol_bound hm) (hg.1 n).integrable
    exact (hw.2.2 x).1.aestronglyMeasurable
  have ht := wave_tendsto m hf.l1.1 (fun n => (hg.1 n).integrable) hg.l1 x
  exact ((weight_integrable hm).const_mul (4*b)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas (Eventually.of_forall ht))
    (Eventually.of_forall (wave_le m hf.transform_le x))

/-- A bounded continuous velocity, with a constant depending only on
the multiplier and independent of the weighted Dini exponent. -/
theorem velocity_bound
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} {f : Field}, XBound a f b →
      ∃ u, Velocity m f u ∧ Continuous u ∧ ZeroBound u (C*b) := by
  let D : ℝ := ((2*π)^2)⁻¹
  let I := ∫ k, weight m k
  have hD : 0 < D := by unfold D; positivity
  have hI : 0 ≤ I := integral_nonneg (weight_nonneg m)
  refine ⟨1 + D*(4*I), by positivity, ?_⟩
  intro a b f hf
  let u (x : Point) := D • ∫ k, wave m f x k
  have hi := hf.wave_integrable hm
  have hb : 0 ≤ b := (integral_nonneg fun x => norm_nonneg _).trans hf.l1.2
  have hw := (weight_integrable hm).const_mul (4*b)
  have hbound (x : Point) := Eventually.of_forall (f := ae volume) (wave_le m hf.transform_le x)
  refine ⟨u,⟨hf.l1.1,phase_integrable hf.l1.1,fun x => ⟨hi x,rfl⟩⟩,?_,?_⟩
  · exact (continuous_of_dominated (fun x => (hi x).aestronglyMeasurable) hbound hw
      (Eventually.of_forall (wave_continuous m f))).const_smul D
  intro x
  rw [show u x = D • ∫ k, wave m f x k from rfl,norm_smul,Real.norm_of_nonneg hD.le]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hw (hbound x)) hD.le).trans ?_
  rw [integral_const_mul]
  unfold I
  linarith only [hb]

theorem InX.velocity (hf : InX a f)
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)) :
    ∃ u, Velocity m f u ∧ Continuous u ∧ ∃ b, ZeroBound u b := by
  obtain ⟨C,_,hC⟩ := velocity_bound hm
  obtain ⟨b,hb⟩ := hf
  obtain ⟨u,hu,hc,hz⟩ := hC hb
  exact ⟨u,hu,hc,C*b,hz⟩

/-- The estimate holds for any representative satisfying the pointwise
Fourier identity. In particular, applying it to a difference gives
a velocity estimate in the uniform norm. -/
theorem velocity_bound_of
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} {f : Field} {u : VectorField},
      XBound a f b → Velocity m f u → Continuous u ∧ ZeroBound u (C*b) := by
  obtain ⟨C,hC,hb⟩ := velocity_bound hm
  refine ⟨C,hC,?_⟩
  intro a b f u hf hu
  obtain ⟨w,hw,hc,hz⟩ := hb hf
  have he : u = w := funext fun x => (hu.2.2 x).2.trans (hw.2.2 x).2.symm
  exact he.symm ▸ (show Continuous w ∧ ZeroBound w (C*b) from ⟨hc,hz⟩)

/-- Scalar continuity in the intersection topology yields continuity
of the corresponding velocity in the uniform norm on the entire plane. -/
theorem XCont.bcont {s : Set ℝ} {θ : History} {u : Wind} (h : XCont a s θ)
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hv : ∀ t ∈ s, Velocity m (θ t) (u t)) : BCont s u := by
  obtain ⟨C,hC,hb⟩ := velocity_bound_of hm
  constructor
  · intro t ht
    obtain ⟨b,hf⟩ := h.1 t ht
    obtain ⟨hc,hz⟩ := hb hf (hv t ht)
    exact ⟨hc,C*b,hz⟩
  intro t ht ε hε
  filter_upwards [self_mem_nhdsWithin, h.2 t ht (ε/C) (div_pos hε hC)] with r hrs hr
  have hz := (hb hr ((hv r hrs).sub (hv t ht))).2
  rwa [mul_div_cancel₀ _ hC.ne'] at hz

end LogEuler.Plane.Rough
