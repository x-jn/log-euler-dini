/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Evolve
public import LogEuler.Rough.Parse
public import LogEuler.Rough.ComposeBasic
public import LogEuler.Rough.Sob
public import LogEuler.Rough.EnvelopeIntegral

/-! The contraction of the scalar gradient and the velocity Hessian.
Here the entire contraction is kept together when comparing two flows. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Saddle

variable {m n : ℝ → ℝ} {f g : Field} {T t L M δ : ℝ} {θ η : History}
  {u v : Wind} {Φ Ψ : Flow} {X Y : ℝ → Point}

/-- Package a twice curried differential as a bilinear map without
changing its operator norm. -/
def bilinearForm : (Point →L[ℝ] Point →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Point [×2]→L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ Point (Point →L[ℝ] ℝ)).symm.trans
    (continuousMultilinearCurryRightEquiv' ℝ 1 Point ℝ).symm

/-- The forcing in the Hessian equation, without its minus sign. -/
def forcing (θ : History) (u : Wind) (s : ℝ) (x : Point) :
    Point [×2]→L[ℝ] ℝ :=
  bilinearForm ((ContinuousLinearMap.compL ℝ Point Point ℝ (fderiv ℝ (θ s) x)).comp
    (fderiv ℝ (fderiv ℝ (u s)) x))

theorem forcing_apply (θ : History) (u : Wind) (s : ℝ) (x a b : Point) :
    forcing θ u s x ![a,b] = fderiv ℝ (θ s) x (fderiv ℝ (fderiv ℝ (u s)) x a b) := rfl

theorem forcing_continuous (h : Closed m f T θ u) :
    ContinuousOn (Function.uncurry (forcing θ u)) (Icc 0 T ×ˢ univ) := by
  have hG := (smooth_space h.1 h.2.2.1).continuousOn
  have hJ := (smooth_space h.1 (smooth_space h.1 h.2.2.2.1)).continuousOn
  let L := ContinuousLinearMap.compL ℝ Point Point ℝ
  have hs := (L.continuous.comp_continuousOn hG).clm_comp hJ
  exact bilinearForm.continuous.comp_continuousOn (by exact hs)

theorem forcing_le (θ : History) (u : Wind) (s : ℝ) (x : Point) :
    ‖forcing θ u s x‖ ≤ ‖fderiv ℝ (θ s) x‖ * ‖iteratedFDeriv ℝ 2 (u s) x‖ := by
  let G := fderiv ℝ (θ s) x
  let L := ContinuousLinearMap.compL ℝ Point Point ℝ
  have hg : ‖L G‖ ≤ ‖G‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun _ => G.opNorm_comp_le _)
  rw [forcing, LinearIsometryEquiv.norm_map, norm_hess]
  exact ((L G).opNorm_comp_le (fderiv ℝ (fderiv ℝ (u s)) x)).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))

/-- Integrability is established separately, before using the L¹ Cauchy
criterion for this quantity. -/
theorem forcing_integrable (hm : SymbolBound m) (h : Closed m f T θ u)
    (ht : t ∈ Icc 0 T) : Integrable (forcing θ u t) := by
  have hr := h.rapid_at ht
  have hi := Zoom.gradient_norm_integrable hr
  have hj := (hess_energy_explicit hm hr (h.2.2.2.2.2 t ht).2.1).1
  have hc : Continuous (forcing θ u t) :=
    (forcing_continuous h).comp_continuous (f := fun x => (t,x))
      (by fun_prop) (fun _ => ⟨ht,mem_univ _⟩)
  refine (hi.add hj).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  refine (forcing_le θ u t x).trans ?_
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (‖fderiv ℝ (θ t) x‖ - ‖iteratedFDeriv ℝ 2 (u t) x‖),
    sq_nonneg ‖fderiv ℝ (θ t) x‖, sq_nonneg ‖iteratedFDeriv ℝ 2 (u t) x‖]

/-- The value of a spatial derivative composed with the forward map.
No differentiation of the map with respect to the initial label occurs. -/
def pullJet (i : ℕ) (θ : History) (Φ : Flow) (s : ℝ) (x : Point) :=
  iteratedFDeriv ℝ i (θ s) (Φ 0 x s)

def pullForce (θ : History) (u : Wind) (Φ : Flow) (s : ℝ) (x : Point) :=
  forcing θ u s (Φ 0 x s)

theorem pullForce_integrable (hm : SymbolBound m) (h : Closed m f T θ u)
    (hΦ : Tracks u T Φ) (ha : Area Φ T) (ht : t ∈ Icc 0 T) :
    Integrable (pullForce θ u Φ t) := by
  have hp := Dipole.pull_meas hΦ ha ⟨le_rfl,h.1.le⟩ ht
  have hi := forcing_integrable hm h ht
  exact (hp.integrable_comp hi.aestronglyMeasurable).mpr hi

theorem pullJet_integrable (h : Closed m f T θ u) (hΦ : Tracks u T Φ)
    (ha : Area Φ T) (ht : t ∈ Icc 0 T) (hs : SobBound (θ t) M) {i : ℕ} (hi : i ≤ 2) :
    Integrable (pullJet i θ Φ t) ∧ (∫ x, ‖pullJet i θ Φ t x‖) ≤ M := by
  have hp := Dipole.pull_meas hΦ ha ⟨le_rfl,h.1.le⟩ ht
  refine ⟨(hp.integrable_comp (hs i hi).1.aestronglyMeasurable).mpr (hs i hi).1, ?_⟩
  exact (Dipole.pull_int hΦ ha ⟨le_rfl,h.1.le⟩ ht
    (fun x => ‖iteratedFDeriv ℝ i (θ t) x‖)).trans_le (hs i hi).2

end LogEuler.Plane.Rough
