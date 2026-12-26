/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.CostBasic

/-! Quantitative physical estimates for one smooth datum and for a pair of data. -/
@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {f g : Field} {u v : Point → Point} {p b A B C K ε : ℝ}

theorem cost_of_energy (hm : SymbolBound m) (hK : 0 ≤ K)
    (hf : Rapid f) (hv : Velocity m f u) (hb : ModBound 0 f b) (ha : SobBound f A)
    (he : Zoom.gradEnergy m f ≤ K*b*A) :
    Cost f u ((2 + 32 * ((2*π)^2)⁻¹ * K)*b*A) := by
  have hg := gradient_cost hf hb.1 ha
  have hh := hessian_cost hm hf hv he
  have hb' := hb.nonneg
  have ha' := ha.nonneg
  refine cost_of_squares ⟨hg.1, hg.2.trans ?_⟩ ⟨hh.1, hh.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb') ha'
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hb') ha'

/-- The basic physical cost has no restriction on the nonnegative outer exponent. -/
theorem double_cost_all (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {u : Point → Point} {b A : ℝ},
      Rapid f → Velocity (doublePower p) f u → ModBound 0 f b → SobBound f A →
      Cost f u (C*b*A) := by
  obtain ⟨K, hK, he⟩ := dini_energy_all hp
  exact ⟨2 + 32 * ((2*π)^2)⁻¹ * K, by positivity, fun hf hv hb ha =>
    cost_of_energy (SymbolBound.doublePower_bound hp) hK.le hf hv hb ha (he hf hb ha)⟩

theorem double_cost (hp : 0 ≤ p) (_hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {u : Point → Point} {b A : ℝ},
      Rapid f → Velocity (doublePower p) f u → ModBound 0 f b → SobBound f A →
      Cost f u (C*b*A) := double_cost_all hp

/-- The same energy argument applies to the square root of the single logarithm. -/
theorem log_cost (hp : 0 ≤ p) (hu : p ≤ 1/2) (hf : Rapid f)
    (hv : Velocity (logPower p) f u) (hb : ModBound 0 f b) (ha : SobBound f A) :
    Cost f u (802*b*A) := by
  have h := cost_of_energy (SymbolBound.logPower_bound hp) (K := 25 * (2*π)^2)
    (by positivity) hf hv hb ha (dini_energy_log hp hu hf hb ha)
  have he : 2 + 32 * ((2*π)^2)⁻¹ * (25 * (2*π)^2) = 802 := by
    have hπ := pi_pos
    field_simp
    ring
  rwa [he] at h

/-- For the Lipschitz conclusion the stronger, weighted modulus is used.
The energy still pays only the unweighted Dini budget. -/
theorem double_cost_lip (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {u : Point → Point} {b A : ℝ},
      Rapid f → Velocity (doublePower p) f u → ModBound p f b → SobBound f A →
      Cost f u (C*b*A) ∧ ∀ x, ‖u x‖ ≤ C*(b+A) ∧ ‖fderiv ℝ u x‖ ≤ C*(b+A) := by
  obtain ⟨K, hK, he⟩ := double_cost hp hu
  obtain ⟨L, _, hl⟩ := double_lip hp hu
  refine ⟨max K L, hK.trans_le (le_max_left _ _), ?_⟩
  intro f u b A hf hv hb ha
  have hn := hb.nonneg
  have hA := ha.nonneg
  refine ⟨(he hf hv (hb.of_le_exp hp) ha).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hn) hA), ?_⟩
  have hi : (∫ x, |f x|) ≤ b+A := by
    simpa only [Real.norm_eq_abs] using ha.l1.2.trans (le_add_of_nonneg_left hn)
  have hle := mul_le_mul_of_nonneg_right (le_max_right K L) (add_nonneg hn hA)
  intro x
  have h := hl hf hv (hb.mono (le_add_of_nonneg_right hA)) hi x
  exact ⟨h.1.trans hle, h.2.trans hle⟩

theorem gradient_sub (hf : Rapid f) (hg : Rapid g) (x : Point) :
    fderiv ℝ (f-g) x = fderiv ℝ f x - fderiv ℝ g x :=
  fderiv_sub (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x)

theorem hessian_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Point) :
    fderiv ℝ (fderiv ℝ (u-v)) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x := by
  have he : fderiv ℝ (u-v) = fderiv ℝ u - fderiv ℝ v :=
    funext fun y => fderiv_sub (hu.differentiable (by simp) y) (hv.differentiable (by simp) y)
  rw [he]
  exact fderiv_sub ((hu.fderiv_right (m := 1) (by simp)).differentiable_one x)
    ((hv.fderiv_right (m := 1) (by simp)).differentiable_one x)

/-- A quantitative difference bound involving the two mixed products
separately. It also covers parameters for which the difference vanishes. -/
theorem cost_error (hf : Rapid f) (hg : Rapid g) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (h₁ : Cost f u B) (h₂ : Cost g v B)
    (hd : Cost (f-g) (u-v) C) : CostError f g u v (2 * √C * √B) := by
  have hL := mixed_cost
    (F := fun x => ‖fderiv ℝ (f-g) x‖) (G := fun x => ‖fderiv ℝ (fderiv ℝ u) x‖)
    (fun x => norm_nonneg (fderiv ℝ (f-g) x))
    (fun x => norm_nonneg (fderiv ℝ (fderiv ℝ u) x)) hd.1 h₁.2.1
  have hR := mixed_cost
    (F := fun x => ‖fderiv ℝ g x‖) (G := fun x => ‖fderiv ℝ (fderiv ℝ (u-v)) x‖)
    (fun x => norm_nonneg (fderiv ℝ g x))
    (fun x => norm_nonneg (fderiv ℝ (fderiv ℝ (u-v)) x)) h₂.1 hd.2.1
  simp only [gradient_sub hf hg] at hL
  simp only [hessian_sub hu hv] at hR
  refine ⟨hL.1.add hR.1, ?_⟩
  unfold costError
  rw [integral_add hL.1 hR.1]
  exact (add_le_add hL.2 hR.2).trans_eq (by ring)

/-- The natural scalar product of the two norms is also stable in L¹. -/
theorem CostError.product (h : CostError f g u v K)
    (h₁ : Cost f u B) (h₂ : Cost g v C) :
    Integrable (fun x => |‖fderiv ℝ f x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ -
      ‖fderiv ℝ g x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖|) ∧
    (∫ x, |‖fderiv ℝ f x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ -
      ‖fderiv ℝ g x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖|) ≤ K := by
  have hi := (h₁.2.2.1.sub h₂.2.2.1).abs
  refine ⟨hi, (integral_mono hi h.1 ?_).trans h.2⟩
  intro x
  simp only [Pi.sub_apply, costError]
  rw [show ‖fderiv ℝ f x‖ * ‖fderiv ℝ (fderiv ℝ u) x‖ -
      ‖fderiv ℝ g x‖ * ‖fderiv ℝ (fderiv ℝ v) x‖ =
    (‖fderiv ℝ f x‖ - ‖fderiv ℝ g x‖) * ‖fderiv ℝ (fderiv ℝ u) x‖ +
    ‖fderiv ℝ g x‖ * (‖fderiv ℝ (fderiv ℝ u) x‖ - ‖fderiv ℝ (fderiv ℝ v) x‖) by ring]
  refine (abs_add_le _ _).trans ?_
  have hn := norm_nonneg (fderiv ℝ (fderiv ℝ u) x)
  have hg := norm_nonneg (fderiv ℝ g x)
  rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hg]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (fderiv ℝ f x) (fderiv ℝ g x)) hn)
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le
      (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ v) x)) hg)


/-- A bound on the difference controls the actual differences of derivatives. -/
theorem Cost.diff_squares (hd : Cost (f-g) (u-v) B) (hf : Rapid f) (hg : Rapid g)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    (Integrable (fun x => ‖fderiv ℝ f x - fderiv ℝ g x‖^2) ∧
      (∫ x, ‖fderiv ℝ f x - fderiv ℝ g x‖^2) ≤ B) ∧
    (Integrable (fun x => ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖^2) ∧
      (∫ x, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖^2) ≤ B) := by
  simpa only [gradient_sub hf hg, hessian_sub hu hv] using And.intro hd.1 hd.2.1

/-- For the two derivative differences alone the individual unweighted
Dini budgets do not enter the estimate. -/
theorem double_cost_diff (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : Field} {u v : Point → Point} {A ε : ℝ},
      Rapid f → Rapid g → Velocity (doublePower p) f u → Velocity (doublePower p) g v →
      SobBound f A → SobBound g A → ModBound 0 (f-g) ε →
      Cost (f-g) (u-v) (C*ε*A) := by
  obtain ⟨K, hK, he⟩ := double_cost_all hp
  refine ⟨2*K, by positivity, ?_⟩
  intro f g u v A ε hf hg hu hv hA hA' hd
  exact (he (hf.sub hg) (hu.sub hv) hd (hA.sub hA' hf hg)).mono (le_of_eq (by ring))

private theorem product_rate (hK : 0 ≤ K) (hb : 0 ≤ b) (ha : 0 ≤ A) (he : 0 ≤ ε) :
    2 * √(K*ε^2*(A+A)) * √(K*b*A) ≤ 2*K*(1+b)*ε*A := by
  have ha' : 0 ≤ K*(A+A) := by positivity
  have hb' : 0 ≤ K*b*A := by positivity
  have h : 2 * √(K*(A+A)) * √(K*b*A) ≤ 2*K*(1+b)*A := by
    have h₀ := sq_nonneg (√(K*(A+A)) - √(K*b*A))
    rw [sub_sq, Real.sq_sqrt ha', Real.sq_sqrt hb'] at h₀
    linarith only [h₀, hb']
  rw [show K*ε^2*(A+A) = K*(A+A)*ε^2 by ring, Real.sqrt_mul ha', Real.sqrt_sq he]
  linarith only [mul_le_mul_of_nonneg_right h he]

theorem double_cost_sub_all (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : Field} {u v : Point → Point} {b A ε : ℝ},
      Rapid f → Rapid g → Velocity (doublePower p) f u → Velocity (doublePower p) g v →
      ModBound 0 f b → ModBound 0 g b → SobBound f A → SobBound g A →
      0 ≤ ε → ModBound 0 (f-g) (ε^2) →
      Cost (f-g) (u-v) (C*ε^2*A) ∧ CostError f g u v (C*(1+b)*ε*A) := by
  obtain ⟨K, hK, he⟩ := double_cost_all hp
  refine ⟨2*K, by positivity, ?_⟩
  intro f g u v b A ε hf hg hu hv hb hb' hA hA' hε hd
  have h₁ := he hf hu hb hA
  have h₂ := he hg hv hb' hA'
  have h₃ := he (hf.sub hg) (hu.sub hv) hd (hA.sub hA' hf hg)
  have hm := SymbolBound.doublePower_bound hp
  refine ⟨h₃.mono (le_of_eq (by ring)), ?_⟩
  exact (cost_error hf hg (hu.smooth_of_bound hm hf.moments)
    (hv.smooth_of_bound hm hg.moments) h₁ h₂ h₃).mono
      (product_rate hK.le hb.nonneg hA.nonneg hε)

/-- If the Dini error is at most ε², both derivative differences have
quadratic energy at most O(ε²) and the mixed error has L¹ cost O(ε). -/
theorem double_cost_sub (hp : 0 ≤ p) (_hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : Field} {u v : Point → Point} {b A ε : ℝ},
      Rapid f → Rapid g → Velocity (doublePower p) f u → Velocity (doublePower p) g v →
      ModBound 0 f b → ModBound 0 g b → SobBound f A → SobBound g A →
      0 ≤ ε → ModBound 0 (f-g) (ε^2) →
      Cost (f-g) (u-v) (C*ε^2*A) ∧ CostError f g u v (C*(1+b)*ε*A) :=
  double_cost_sub_all hp

end LogEuler.Plane.Rough
