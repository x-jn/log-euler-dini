/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakApproxBand
public import LogEuler.Rough.WeakApproxDifference
public import LogEuler.Rough.WeakConvolution

/-!
# Spectral strain from a Lipschitz velocity on the plane

A centered difference of the velocity gives an integrable convolution
kernel with the same oscillation bound at every positive step. The two
test bands control the additional frequency in the limiting kernel.
No differentiability of the velocity or smooth approximation is required.
-/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough.Weak

open Physical

/-- The angular frequency normalization is exact for any symbol satisfying
the measurability and first-moment conditions on this particular datum. -/
theorem lip_strain_of_moment {m : ℝ → ℝ} {B : ℝ} {f : Field} {u : VectorField}
    (h : Velocity m f u) (hA : Measurable (mul (P m) (spec f)))
    (hw : Integrable (fun k => ‖k‖ * ‖mul (P m) (spec f) k‖))
    (hb : ∀ x y : Point, ‖u x-u y‖ ≤ B * ‖x-y‖) :
    Strain (mul (P m) (spec f)) ((2*π)^2 * B) := by
  have hB : 0 ≤ B := by
    simpa [Prod.norm_def] using (norm_nonneg _).trans (hb (1,0) 0)
  refine ⟨mul_nonneg (sq_nonneg _) hB,hA,stream_hermitian m f,hw,fun i j hi hj => ?_⟩
  let s : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have hl : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A := mul (P m) (spec f)
  refine ConvolutionBound.of_tendsto (b := fun n => centered i j A (s n))
    (fun n => convolution_bound (centered_measurable hA hi hj (s n))
      (centered_integrable hA hw hi hj (hs n))
      (centered_oscillation h hA hw hb hi hj (hs n)))
    (fun n => centered_measurable hA hi hj (s n)) (entry_measurable hA hi hj)
    (centered_limit hs hl i j A) hw (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun n k => (centered_bound hi hj (hs n) A k).1)

/-- For weighted Dini–Sobolev data the first moment follows from two
integrable derivatives, for both unmodified multiplier families. -/
theorem lip_strain {m : ℝ → ℝ} {p a B : ℝ} {f : Field} {u : VectorField}
    (hm : good m p) (hf : InX a f) (h : Velocity m f u)
    (hb : ∀ x y : Point, ‖u x-u y‖ ≤ B * ‖x-y‖) :
    Strain (mul (P m) (spec f)) ((2*π)^2 * B) := by
  obtain ⟨hA,_,hw⟩ := Physical.base hm hf.choose_spec
  exact lip_strain_of_moment h hA hw hb

end LogEuler.Plane.Rough.Weak
