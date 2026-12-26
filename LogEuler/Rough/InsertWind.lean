/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertTrial
import LogEuler.All.Window
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Reconstruction and superposition for a finite block of smooth fields. -/
@[expose] public section
noncomputable section
open scoped ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {f g : Field} {u v : VectorField} {N : ℕ}

theorem wind_eq (hv : Velocity m f v) : wind m f = v :=
  funext fun x => (hv.2.2 x).2.symm

/-- In particular the integral defining the reconstructed field is absolutely
convergent at every spatial point. -/
theorem wind_velocity (hm : Enhanced m) (hf : Rapid f) : Velocity m f (wind m f) := by
  obtain ⟨v, hv, _⟩ := hf.moments.existsUnique_velocity_of_bound hm.symb hf.integrable
  rw [wind_eq hv]
  exact hv

theorem wind_smooth (hm : Enhanced m) (hf : Rapid f) : ContDiff ℝ ∞ (wind m f) :=
  (wind_velocity hm hf).smooth_of_bound hm.symb hf.moments

theorem wind_sub (hm : Enhanced m) (hf : Rapid f) (hg : Rapid g) :
    wind m (f - g) = wind m f - wind m g :=
  wind_eq ((wind_velocity hm hf).sub (wind_velocity hm hg))

private theorem rapid_zero : Rapid 0 := by
  refine ⟨contDiff_const, fun _ _ => ⟨0, fun _ => ?_⟩⟩
  simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero, le_refl]

private theorem rapid_add (hf : Rapid f) (hg : Rapid g) : Rapid (f + g) := by
  simpa only [zero_sub, sub_neg_eq_add] using hf.sub (rapid_zero.sub hg)

theorem wind_add (hm : Enhanced m) (hf : Rapid f) (hg : Rapid g) :
    wind m (f + g) = wind m f + wind m g := by
  apply eq_add_of_sub_eq
  simpa only [add_sub_cancel_right] using (wind_sub hm (rapid_add hf hg) hg).symm

private theorem sum_aux (hm : Enhanced m) {g : ℕ → Field} (hg : ∀ j < N, Rapid (g j)) :
    Rapid (∑ j ∈ Finset.range N, g j) ∧
    wind m (∑ j ∈ Finset.range N, g j) = ∑ j ∈ Finset.range N, wind m (g j) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨rapid_zero, by simpa only [sub_self] using wind_sub hm rapid_zero rapid_zero⟩
  | succ N ih =>
    obtain ⟨hr, he⟩ := ih fun j hj => hg j (Nat.lt_succ_of_lt hj)
    have hn := hg N (Nat.lt_succ_self _)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ⟨rapid_add hr hn, by rw [wind_add hm hr hn, he]⟩

theorem wind_sum (hm : Enhanced m) {g : ℕ → Field} (hg : ∀ j < N, Rapid (g j)) :
    wind m (∑ j ∈ Finset.range N, g j) = ∑ j ∈ Finset.range N, wind m (g j) :=
  (sum_aux hm hg).2

theorem center_add (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    center (u + v) = center u + center v := by
  unfold center
  rw [fderiv_add (hu.differentiable (by simp) 0) (hv.differentiable (by simp) 0)]
  rfl

theorem center_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    center (u - v) = center u - center v := by
  unfold center
  rw [fderiv_sub (hu.differentiable (by simp) 0) (hv.differentiable (by simp) 0)]
  rfl

theorem center_sum {v : ℕ → VectorField} (hv : ∀ j < N, ContDiff ℝ ∞ (v j)) :
    center (∑ j ∈ Finset.range N, v j) = ∑ j ∈ Finset.range N, center (v j) := by
  unfold center
  rw [fderiv_sum (fun j hj => (hv j (Finset.mem_range.mp hj)).differentiable (by simp) 0)]
  let e := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.apply ℝ Point ((0,1) : Point))
  exact map_sum e (fun j => fderiv ℝ (v j) 0) (Finset.range N)

end LogEuler.Plane.Rough.Insert
