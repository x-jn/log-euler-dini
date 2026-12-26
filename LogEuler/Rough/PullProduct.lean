/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PullCauchy
public import LogEuler.Rough.Cost
public import LogEuler.Rough.Compose

/-! Passing to the product first, before composing with the forward maps.
The forcing tail uses one weight on the scalar gradient and an L² bound
on the velocity Hessian. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Saddle

variable {m n : ℝ → ℝ} {f g : Field} {T t L M δ : ℝ} {θ η : History}
  {u v : Wind} {Φ Ψ : Flow} {X Y : ℝ → Point}

variable {p a b C : ℝ}

private theorem contract_le (G : Point →L[ℝ] ℝ) (J : Point →L[ℝ] Point →L[ℝ] Point) :
    ‖(ContinuousLinearMap.compL ℝ Point Point ℝ G).comp J‖ ≤ ‖G‖ * ‖J‖ := by
  let L := ContinuousLinearMap.compL ℝ Point Point ℝ
  have hg : ‖L G‖ ≤ ‖G‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun _ => G.opNorm_comp_le _)
  exact ((L G).opNorm_comp_le J).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg J))

private theorem contract_diff (G G' : Point →L[ℝ] ℝ)
    (J J' : Point →L[ℝ] Point →L[ℝ] Point) :
    ‖(ContinuousLinearMap.compL ℝ Point Point ℝ G).comp J -
      (ContinuousLinearMap.compL ℝ Point Point ℝ G').comp J'‖ ≤
      ‖G-G'‖ * ‖J‖ + ‖G'‖ * ‖J-J'‖ := by
  let L := ContinuousLinearMap.compL ℝ Point Point ℝ
  have he : (L G).comp J - (L G').comp J' =
      (L (G-G')).comp J + (L G').comp (J-J') := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    simp [L]
  change ‖(L G).comp J - (L G').comp J'‖ ≤ _
  rw [he]
  exact (norm_add_le ((L (G-G')).comp J) ((L G').comp (J-J'))).trans
    (add_le_add (contract_le _ _) (contract_le _ _))

theorem forcing_diff_le (θ η : History) (u v : Wind) (t : ℝ) (x : Point) :
    ‖forcing θ u t x - forcing η v t x‖ ≤ costError (θ t) (η t) (u t) (v t) x := by
  rw [forcing, forcing, bilinearForm_norm_diff]
  exact contract_diff _ _ _ _

private theorem tail_product {r g j : ℝ} (hr : 0 < r) (hg : 0 ≤ g) (h : g ≤ r^2) :
    g * j ≤ r * (g + j^2) := by
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [sq_nonneg (r*j - g), mul_le_mul_of_nonneg_left h hg,
    mul_nonneg (sq_nonneg r) (add_nonneg hg (sq_nonneg j))]

private theorem grad_tail (h : Closed m f T θ u) {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T, ∀ x : Point, R < ‖x‖ →
      ‖fderiv ℝ (θ t) x‖ ≤ r^2 := by
  obtain ⟨K,hK⟩ := h.2.2.2.2.1 1 1
  refine ⟨max 1 (K/r^2), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro s hs x hx
  have h₁ := hK s hs x
  rw [pow_one, norm_iteratedFDeriv_one] at h₁
  have h₂ := (div_lt_iff₀ (sq_pos_of_pos hr)).mp
    (lt_of_le_of_lt (le_max_right _ _) hx)
  exact le_of_mul_le_mul_left
    (h₁.trans (h₂.le.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg r)))) (by positivity)

/-- A uniform L² bound on the velocity Hessian is enough to transfer
the tail of the scalar gradient to the product. The radius here is for
one fixed smooth solution and need not be uniform in a sequence. -/
theorem forcing_tight (hm : SymbolBound m) (h : Closed m f T θ u)
    (hs : ∀ s ∈ Icc 0 T, SobBound (θ s) M)
    (hc : ∀ s ∈ Icc 0 T, Cost (θ s) (u s) C) :
    TightL1On (Icc 0 T) (forcing θ u) := by
  have hM := (hs 0 ⟨le_rfl,h.1.le⟩).nonneg
  have hC : 0 ≤ C := (integral_nonneg (fun _ => sq_nonneg _)).trans
    (hc 0 ⟨le_rfl,h.1.le⟩).1.2
  intro ε hε
  let r := ε/(M+C+1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨R,hR,hg⟩ := grad_tail h hr
  refine ⟨R,hR,?_⟩
  intro s hh
  let G := fun x => ‖fderiv ℝ (θ s) x‖
  let J := fun x => ‖fderiv ℝ (fderiv ℝ (u s)) x‖
  have hG : Integrable G := (rapid_integrable_first (h.rapid_at hh)).norm
  have hJ : Integrable (fun x => J x ^ 2) := (hc s hh).2.1.1
  have hi : Integrable (fun x => r*(G x + J x^2)) := (hG.add hJ).const_mul r
  have hf := (forcing_integrable hm h hh).norm
  refine (setIntegral_mono_on hf.integrableOn hi.integrableOn
    (measurableSet_lt measurable_const continuous_norm.measurable) ?_).trans ?_
  · intro x hx
    have he := forcing_le θ u s x
    rw [norm_hess] at he
    exact he.trans (tail_product hr (norm_nonneg _) (hg s hh x hx))
  refine (setIntegral_le_integral hi (Eventually.of_forall fun x =>
    mul_nonneg hr.le (add_nonneg (norm_nonneg _) (sq_nonneg _)))).trans ?_
  rw [integral_const_mul, integral_add hG hJ]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hs s hh).first
    (hc s hh).2.1.2) hr.le).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le).trans_eq
    (div_mul_cancel₀ _ (by positivity : M+C+1 ≠ 0))

section Sequence

variable {F : ℕ → Field} {Θ : ℕ → History} {U : ℕ → Wind} {Ξ : ℕ → Flow}

/-- The L¹ convergence of the two mixed error terms in physical
coordinates implies convergence of the contracted forcing. -/
theorem forcing_cauchy (hm : SymbolBound m)
    (h : ∀ n, Closed m (F n) T (Θ n) (U n))
    (he : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      CostError (Θ n t) (Θ j t) (U n t) (U j t) ε) :
    UniL1Cauchy (Icc 0 T) (fun n => forcing (Θ n) (U n)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := he ε hε
  refine ⟨N, fun n hn j hj s hs => ?_⟩
  have h₁ := forcing_integrable hm (h n) hs
  have h₂ := forcing_integrable hm (h j) hs
  have hc := hN n hn j hj s hs
  exact (integral_mono (h₁.sub' h₂).norm hc.1 (forcing_diff_le _ _ _ _ s)).trans hc.2

theorem pullForce_cauchy (hm : SymbolBound m)
    (h : ∀ n, Closed m (F n) T (Θ n) (U n)) (hΞ : ∀ n, Tracks (U n) T (Ξ n))
    (hx : UniMapCauchy (Icc 0 T) (fun n s x => Ξ n 0 x s))
    (hs : ∀ n, ∀ s ∈ Icc 0 T, SobBound (Θ n s) M)
    (hc : ∀ n, ∀ s ∈ Icc 0 T, Cost (Θ n s) (U n s) C)
    (he : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      CostError (Θ n t) (Θ j t) (U n t) (U j t) ε) :
    UniL1Cauchy (Icc 0 T) (fun n => pullForce (Θ n) (U n) (Ξ n)) := by
  have ha (n : ℕ) := area_of_symbol hm (h n) (hΞ n)
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,(h 0).1.le⟩
  exact (forcing_cauchy hm h he).comp_preserving
    (fun n _ ht => forcing_integrable hm (h n) ht)
    (fun n => LocalUniformOn.of_continuousOn isCompact_Icc (forcing_continuous (h n)))
    (fun n => forcing_tight hm (h n) (hs n) (hc n))
    (fun n _ ht => Dipole.pull_meas (hΞ n) (ha n) hz ht) hx

/-- The comparison of products requires only the unweighted Dini
difference, even when the symbol has a positive double-log exponent. -/
theorem double_pullForce_cauchy (hp : 0 ≤ p)
    (h : ∀ n, Closed (doublePower p) (F n) T (Θ n) (U n)) (hΞ : ∀ n, Tracks (U n) T (Ξ n))
    (hx : UniMapCauchy (Icc 0 T) (fun n s x => Ξ n 0 x s))
    (hs : ∀ n, ∀ s ∈ Icc 0 T, SobBound (Θ n s) M)
    (hb : ∀ n, ∀ s ∈ Icc 0 T, ModBound 0 (Θ n s) b)
    (he : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      ModBound 0 (Θ n t-Θ j t) ε) :
    UniL1Cauchy (Icc 0 T) (fun n => pullForce (Θ n) (U n) (Ξ n)) := by
  obtain ⟨C,_,hC⟩ := double_cost_all hp
  have hc (n : ℕ) (s : ℝ) (ht : s ∈ Icc 0 T) : Cost (Θ n s) (U n s) (C*b*M) :=
    hC ((h n).rapid_at ht) ((h n).2.2.2.2.2 s ht).2.1 (hb n s ht) (hs n s ht)
  refine pullForce_cauchy (SymbolBound.doublePower_bound hp) h hΞ hx hs hc ?_
  obtain ⟨D,hD,hd⟩ := double_cost_sub_all hp
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,(h 0).1.le⟩
  have hM := (hs 0 0 hz).nonneg
  have hb' := (hb 0 0 hz).nonneg
  intro ε hε
  let d := ε / (D*(1+b)*M+1)
  have hd' : 0 < d := by unfold d; positivity
  obtain ⟨N,hN⟩ := he (d^2) (by positivity)
  refine ⟨N, fun n hn j hj s ht => ?_⟩
  have hdiff := (hd ((h n).rapid_at ht) ((h j).rapid_at ht)
    ((h n).2.2.2.2.2 s ht).2.1 ((h j).2.2.2.2.2 s ht).2.1
    (hb n s ht) (hb j s ht) (hs n s ht) (hs j s ht) hd'.le (hN n hn j hj s ht)).2
  refine hdiff.mono ?_
  calc
    _ = d*(D*(1+b)*M) := by ring
    _ ≤ d*(D*(1+b)*M+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd'.le
    _ = ε := div_mul_cancel₀ _ (by positivity : D*(1+b)*M+1 ≠ 0)

end Sequence

end LogEuler.Plane.Rough
