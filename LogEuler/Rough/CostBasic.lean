/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.DEnergy
public import LogEuler.Rough.Parse
public import LogEuler.Rough.Lip
public import LogEuler.Rough.Sob
public import LogEuler.Rough.ModBasic
import Mathlib.MeasureTheory.Function.L2Space

/-! Physical derivative bounds and absolute integrability of the mixed term. -/
@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace LogEuler.Plane.Rough

/-- Each squared derivative and the mixed term are separately integrable. -/
def Cost (f : Field) (u : Point → Point) (B : ℝ) : Prop :=
  (Integrable (fun x => ‖fderiv ℝ f x‖^2) ∧ (∫ x, ‖fderiv ℝ f x‖^2) ≤ B) ∧
  (Integrable (fun x => ‖fderiv ℝ (fderiv ℝ u) x‖^2) ∧
    (∫ x, ‖fderiv ℝ (fderiv ℝ u) x‖^2) ≤ B) ∧
  (Integrable (fun x => ‖fderiv ℝ f x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖) ∧
    (∫ x, ‖fderiv ℝ f x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖) ≤ B)

/-- The two mixed summands dominate differences of bilinear products
of the scalar gradient and the velocity Hessian of operator norm at most one. -/
def costError (f g : Field) (u v : Point → Point) : Field := fun x =>
  ‖fderiv ℝ f x - fderiv ℝ g x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ +
    ‖fderiv ℝ g x‖ * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖

def CostError (f g : Field) (u v : Point → Point) (B : ℝ) : Prop :=
  Integrable (costError f g u v) ∧ (∫ x, costError f g u v x) ≤ B

variable {f g : Field} {u v : Point → Point} {b A B C : ℝ}

theorem Cost.mono (h : Cost f u B) (hBC : B ≤ C) : Cost f u C :=
  ⟨⟨h.1.1, h.1.2.trans hBC⟩, ⟨h.2.1.1, h.2.1.2.trans hBC⟩,
    ⟨h.2.2.1, h.2.2.2.trans hBC⟩⟩

theorem CostError.mono (h : CostError f g u v B) (hBC : B ≤ C) : CostError f g u v C :=
  ⟨h.1, h.2.trans hBC⟩

/-- The two coordinate derivatives suffice in the maximum norm, with factor two. -/
theorem gradient_cost (hf : Rapid f) (hb : ∀ x, |f x| ≤ b) (ha : SobBound f A) :
    Integrable (fun x => ‖fderiv ℝ f x‖^2) ∧ (∫ x, ‖fderiv ℝ f x‖^2) ≤ 2*b*A := by
  obtain ⟨_, hi, he⟩ := Zoom.gradient_plancherel hf
  have h := sob_energy_diag hf hb ha
  rw [he, mul_assoc _ b A] at h
  have h' := le_of_mul_le_mul_left h (by positivity : 0 < (2*π)^2)
  have hg := Zoom.gradient_norm_integrable hf
  refine ⟨hg, (integral_mono hg (hi.const_mul 2)
    (fun x => Zoom.opNorm_sq_le_twice_coord_sq (fderiv ℝ f x))).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h' (by norm_num)

/-- The Fourier estimate in the physical norm used in the transport equation. -/
theorem hessian_cost {m : ℝ → ℝ} (hm : SymbolBound m) (hf : Rapid f)
    (hv : Velocity m f u) (hE : Zoom.gradEnergy m f ≤ B) :
    Integrable (fun x => ‖fderiv ℝ (fderiv ℝ u) x‖^2) ∧
    (∫ x, ‖fderiv ℝ (fderiv ℝ u) x‖^2) ≤ 32 * ((2*π)^2)⁻¹ * B := by
  have h := hess_energy_explicit hm hf hv
  have he : (fun x => ‖fderiv ℝ (fderiv ℝ u) x‖^2) =
      (fun x => ‖iteratedFDeriv ℝ 2 u x‖^2) := by
    funext x
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [he]
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hE (by positivity))⟩

/-- Recovering the nonnegative factor from its integrable square also
supplies all the measurability needed in Cauchy-Schwarz. -/
private theorem lp_of_square {F : Field} (hF : ∀ x, 0 ≤ F x)
    (hi : Integrable (fun x => F x ^ 2)) : MemLp F 2 := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have he : (fun x => √(F x ^ 2)) = F :=
    funext fun x => Real.sqrt_sq (hF x)
  rw [he] at hm
  exact (memLp_two_iff_integrable_sq hm).2 hi

theorem mixed_cost {F G : Field} (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (hf : Integrable (fun x => F x ^ 2) ∧ (∫ x, F x ^ 2) ≤ B)
    (hg : Integrable (fun x => G x ^ 2) ∧ (∫ x, G x ^ 2) ≤ C) :
    Integrable (fun x => F x * G x) ∧ (∫ x, F x * G x) ≤ √B * √C := by
  have h₁ := lp_of_square hF hf.1
  have h₂ := lp_of_square hG hg.1
  refine ⟨h₁.integrable_mul h₂, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := F) (g := G) (μ := volume) (ae_of_all _ hF) (ae_of_all _ hG)
    (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul (sqrt_le_sqrt hf.2) (sqrt_le_sqrt hg.2)
    (sqrt_nonneg _) (sqrt_nonneg _))

theorem cost_of_squares
    (hf : Integrable (fun x => ‖fderiv ℝ f x‖^2) ∧ (∫ x, ‖fderiv ℝ f x‖^2) ≤ B)
    (hu : Integrable (fun x => ‖fderiv ℝ (fderiv ℝ u) x‖^2) ∧
      (∫ x, ‖fderiv ℝ (fderiv ℝ u) x‖^2) ≤ B) : Cost f u B := by
  have hb : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans hf.2
  have h := mixed_cost (F := fun x => ‖fderiv ℝ f x‖)
    (G := fun x => ‖fderiv ℝ (fderiv ℝ u) x‖)
    (fun x => norm_nonneg (fderiv ℝ f x)) (fun x => norm_nonneg (fderiv ℝ (fderiv ℝ u) x)) hf hu
  rw [Real.mul_self_sqrt hb] at h
  exact ⟨hf, hu, h⟩

end LogEuler.Plane.Rough
