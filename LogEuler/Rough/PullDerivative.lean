/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PullCauchy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-! Evaluating the velocity gradient on nearby trajectories. Only a
single fixed smooth solution needs a space-uniform modulus, obtained
by applying the velocity bound to directional derivatives. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Saddle

variable {m n : ℝ → ℝ} {f g : Field} {T t L M δ : ℝ} {θ η : History}
  {u v : Wind} {Φ Ψ : Flow} {X Y : ℝ → Point}

open Real

variable {p : ℝ}

private theorem mod_of_lip (hp : p ≤ 1) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : Field, (∀ x, |F x| ≤ L) →
      (∀ x y, |F x - F y| ≤ M * ‖x-y‖) → ModBound p F B := by
  have hs₁ := (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2:ℝ)⁻¹ < 1)).mul_left (exp 1)
  have hs₂ := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2:ℝ)⁻¹‖ < 1)
  let A := fun j : ℕ => M * ((exp 1 + j) * ((2:ℝ)^j)⁻¹)
  have hs : Summable A := by
    simpa only [A,pow_one,inv_pow,add_mul] using (hs₁.add hs₂).mul_left M
  refine ⟨max L (∑' j, A j), hL.trans (le_max_left _ _), ?_⟩
  intro F hB hF
  have hle (j : ℕ) : parts p F j ≤ A j := by
    have hw : wt p j ≤ exp 1 + j :=
      ((rpow_le_rpow_of_exponent_le (log_weight_ge_one (Nat.cast_nonneg j)) hp).trans_eq
        (rpow_one _)).trans ((log_le_sub_one_of_pos (by positivity)).trans
          (sub_le_self _ zero_le_one))
    have ho : Zoom.osc F j ≤ M * ((2:ℝ)^j)⁻¹ :=
      Zoom.osc_le (fun x y hxy => (hF x y).trans (mul_le_mul_of_nonneg_left hxy hM))
    exact (mul_le_mul hw ho (Zoom.osc_nonneg _ _) (by positivity)).trans_eq (by unfold A; ring)
  have hs' := Summable.of_nonneg_of_le (parts_nonneg p F) hle hs
  exact ⟨fun x => (hB x).trans (le_max_left _ _),hs',
    (hs'.tsum_le_tsum hle hs).trans (le_max_right _ _)⟩

/-- The constant in this estimate may depend on the particular smooth
approximant, through the bound on its scalar Hessian. -/
theorem slab_du_lip (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : Closed (doublePower p) f T θ u) (hs : ∀ t ∈ Icc 0 T, SobBound (θ t) M) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc 0 T, ∀ x y,
      ‖fderiv ℝ (u t) x - fderiv ℝ (u t) y‖ ≤ K * ‖x-y‖ := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.1.le⟩
  have hM := (hs 0 h₀).nonneg
  obtain ⟨G,hG,hg⟩ := h.gradient_bound
  obtain ⟨H,hh⟩ := h.2.2.2.2.1 0 2
  have hH : 0 ≤ H := (show 0 ≤ (1+‖(0:Point)‖)^0*
    ‖iteratedFDeriv ℝ 2 (θ 0) 0‖ by positivity).trans (hh 0 h₀ 0)
  obtain ⟨B,hB,hcap⟩ := mod_of_lip hu hG.le hH
  obtain ⟨C,hC,hvel⟩ := double_lip hp hu
  let K := C*(B+M+1)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro t ht x y
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro d hd
  let F := fun z => fderiv ℝ (θ t) z d
  let V := fun z => fderiv ℝ (u t) z d
  have hr := h.rapid_at ht
  have hm := SymbolBound.doublePower_bound hp
  have hf : Rapid F := Zoom.rapid_direction hr d
  have hv : Velocity (doublePower p) F V :=
    Zoom.velocity_direction (h.2.2.2.2.2 t ht).2.1 hr hm d
  have hnorm (z : Point) : |F z| ≤ ‖fderiv ℝ (θ t) z‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (θ t) z).le_opNorm d).trans_eq (by rw [hd,mul_one])
  have hderiv (z : Point) : ‖fderiv ℝ (fderiv ℝ (θ t)) z‖ ≤ H := by
    simpa only [pow_zero,one_mul,norm_hess] using hh t ht z
  have hdiff (z w : Point) : |F z - F w| ≤ H * ‖z-w‖ := by
    have hl := (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun r _ => (hr.1.fderiv_right (m := 1) (by simp)).differentiable_one r)
      (fun r _ => hderiv r) (mem_univ w) (mem_univ z)
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (θ t) z - fderiv ℝ (θ t) w).le_opNorm d).trans ?_
    rwa [hd,mul_one]
  have hmod := hcap F (fun z => (hnorm z).trans (hg t ht z)) hdiff
  have hmass : (∫ z, |F z|) ≤ M :=
    (integral_mono hf.integrable.abs (rapid_integrable_first hr).norm hnorm).trans (hs t ht).first
  have hDV (z : Point) : ‖fderiv ℝ V z‖ ≤ K :=
    (hvel hf hv (hmod.mono (show B ≤ B+M+1 by linarith only [hM]))
      (hmass.trans (by linarith only [hB])) z).2
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hv.smooth_of_bound hm hf.moments).differentiable (by simp) z)
    (fun z _ => hDV z) (mem_univ y) (mem_univ x)

/-- Freeze the gradient at one sufficiently late index to compare it
at different particle positions. This avoids a common Hessian bound on
the approximating velocities. -/
theorem double_alongDu_cauchy {F : ℕ → Field} {Θ : ℕ → History}
    {U : ℕ → Wind} {Ξ : ℕ → Flow}
    (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : ∀ n, Closed (doublePower p) (F n) T (Θ n) (U n))
    (hx : UniMapCauchy (Icc 0 T) (fun n s x => Ξ n 0 x s))
    (hs : ∀ n, ∀ s ∈ Icc 0 T, SobBound (Θ n s) M)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (U n t) x - fderiv ℝ (U j t) x‖ ≤ ε) :
    AlongDuCauchy T U Ξ := by
  intro ε hε
  obtain ⟨N,hN⟩ := hd (ε/3) (by positivity)
  obtain ⟨K,hK,hb⟩ := slab_du_lip hp hu (h N) (hs N)
  obtain ⟨P,hP⟩ := hx ((ε/3)/K) (by positivity)
  refine ⟨max N P, ?_⟩
  intro n hn j hj s ht x
  obtain ⟨hnN,hnP⟩ := max_le_iff.mp hn
  obtain ⟨hjN,hjP⟩ := max_le_iff.mp hj
  let A := fderiv ℝ (U N s) (Ξ n 0 x s)
  let B := fderiv ℝ (U N s) (Ξ j 0 x s)
  have hmid : ‖A-B‖ ≤ ε/3 :=
    (hb s ht _ _).trans ((le_div_iff₀' hK).mp (hP n hnP j hjP s ht x))
  refine (norm_sub_le_norm_sub_add_norm_sub _ A _).trans (add_le_add
    (hN n hnN N le_rfl s ht _) ((norm_sub_le_norm_sub_add_norm_sub A B _).trans
      (add_le_add hmid (hN N le_rfl j hjN s ht _))) |>.trans_eq ?_)
  ring

end LogEuler.Plane.Rough
