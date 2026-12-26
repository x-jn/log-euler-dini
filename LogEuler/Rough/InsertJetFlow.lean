/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore
public import LogEuler.Rough.InsertMaterial
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A compact maximum argument propagates simultaneous scaled bounds for
all spatial derivatives up to a fixed order. Only the velocity and source
estimates on the compact support are needed. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {T S L a b B r d t : ℝ} {θ : History} {u : Wind} {K : Set Point}

private def envelope (a b r d s : ℝ) : ℝ := (a + b*s + d) * exp (r*s)

private theorem envelope_deriv (a b r d s : ℝ) :
    HasDerivAt (envelope a b r d) (b * exp (r*s) + r * envelope a b r d s) s := by
  have h₁ := (((hasDerivAt_id' s).const_mul b).const_add a).add_const d
  have h₂ := ((hasDerivAt_id' s).const_mul r).exp
  unfold envelope
  convert h₁.mul h₂ using 1
  ring

/-- The initial gap persists along each trajectory. Project the vector
onto a norming functional at the final time, so that the comparison
requires no differentiability of the norm. -/
private theorem gap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℝ → E} {M : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hc : ContinuousOn V (Icc 0 S)) (h₀ : ‖V 0‖ ≤ a*M)
    (hD : ∀ s ∈ Ioo 0 S, ∃ v : E, HasDerivAt V v s ∧
      ‖v‖ ≤ (b + r * envelope a b r d s) * M) (ht : t ∈ Icc 0 S) :
    ‖V t‖ + d*M ≤ envelope a b r d t * M := by
  obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (V t)
  have he' : l (V t) = ‖V t‖ := by simpa using he
  have hl' (v : E) : l v ≤ ‖v‖ :=
    (le_abs_self _).trans (by simpa using l.le_of_opNorm_le hl v)
  let W := fun s => l (V s) - envelope a b r d s * M
  have hW : ContinuousOn W (Icc 0 S) :=
    (l.continuous.comp_continuousOn hc).sub (by unfold envelope; fun_prop)
  have hW' (s : ℝ) (hs : s ∈ interior (Icc 0 S)) :
      DifferentiableAt ℝ W s ∧ deriv W s ≤ 0 := by
    rw [interior_Icc] at hs
    obtain ⟨v,hv,hbnd⟩ := hD s hs
    have h := (l.hasFDerivAt.comp_hasDerivAt (l := l) (l' := l) s hv).sub
      ((envelope_deriv a b r d s).mul_const M)
    refine ⟨h.differentiableAt, ?_⟩
    unfold W
    rw [show deriv (fun s => l (V s) - envelope a b r d s * M) s = _ from h.deriv]
    refine sub_nonpos.mpr ((hl' v).trans (hbnd.trans ?_))
    exact mul_le_mul_of_nonneg_right (add_le_add_left
      (le_mul_of_one_le_right hb (one_le_exp_iff.mpr (mul_nonneg hr hs.1.le))) _) hM
  have hmono := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) S) hW
    (fun s hs => (hW' s hs).1.differentiableWithinAt) (fun s hs => (hW' s hs).2)
  have h := hmono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [W, he', show envelope a b r d 0 = a+d by simp [envelope]] at h
  linarith [hl' (V 0)]

private theorem maximum {Z : Type} [TopologicalSpace Z] {Ω : Set Z}
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) (D : ℕ → Z → ℝ)
    (hc : ∀ i, ContinuousOn (D i) Ω) (k : ℕ) :
    ∃ i ≤ k, ∃ z ∈ Ω, ∀ j ≤ k, ∀ y ∈ Ω, D j y ≤ D i z := by
  choose z hz hm using (fun i => hΩ.exists_isMaxOn hne (hc i))
  obtain ⟨i,hi,hmax⟩ := (Finset.range (k+1)).exists_max_image
    (fun i => D i (z i)) (by simp)
  exact ⟨i, Finset.mem_range_succ_iff.mp hi, z i, hz i, fun j hj y hy =>
    (hm j hy).trans (hmax j (Finset.mem_range_succ_iff.mpr hj))⟩

private theorem vanish (hK : IsCompact K)
    (hz : ∀ s ∈ Icc 0 S, ∀ x ∉ K, θ s x = 0) (ht : t ∈ Icc 0 S)
    {x : Point} (hx : x ∉ K) (i : ℕ) : iteratedFDeriv ℝ i (θ t) x = 0 := by
  have he : θ t =ᶠ[𝓝 x] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hz t ht y hy
  simpa only [iteratedFDeriv_zero, Pi.zero_apply] using (he.iteratedFDeriv ℝ i).eq_of_nhds

/-- A path can leave the compact set. The spatial jet along that path
then vanishes on a time neighbourhood, giving derivative zero there. -/
private theorem path_gap {X : ℝ → Point} (i : ℕ)
    (hS : 0 < S) (hst : S ≤ T) (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hθ : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 T ×ˢ univ))
    (hX : Characteristic u T X) (hK : IsCompact K)
    (hz : ∀ s ∈ Icc 0 S, ∀ x ∉ K, θ s x = 0)
    (h₀ : ‖iteratedFDeriv ℝ i (θ 0) (X 0)‖ ≤ a * L^i)
    (hD : ∀ s ∈ Ioo 0 S, ∀ x ∈ K,
      ‖material (fun z => iteratedFDeriv ℝ i (θ z)) u s x‖ ≤
        (b + r * envelope a b r d s) * L^i) (ht : t ∈ Icc 0 S) :
    ‖iteratedFDeriv ℝ i (θ t) (X t)‖ + d*L^i ≤ envelope a b r d t * L^i := by
  have hj := smooth_iterated_space (hS.trans_le hst) hθ i
  refine gap (V := fun s => iteratedFDeriv ℝ i (θ s) (X s))
    (by positivity) hb hr ?_ h₀ ?_ ht
  · exact (hj.continuousOn.comp (continuousOn_id.prodMk hX.1)
      (fun s hs => ⟨hs,mem_univ _⟩)).mono (Icc_subset_Icc_right hst)
  intro s hs
  have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le hst⟩
  by_cases hx : X s ∈ K
  · exact ⟨_,material_path hj hX hs',hD s hs _ hx⟩
  refine ⟨0,(hasDerivAt_const s 0).congr_of_eventuallyEq ?_,?_⟩
  · have hc := hX.1.continuousAt (Icc_mem_nhds hs'.1 hs'.2)
    filter_upwards [Icc_mem_nhds hs.1 hs.2,
      hc (hK.isClosed.isOpen_compl.mem_nhds hx)] with y hy hy'
    exact vanish hK hz hy hy' i
  · rw [norm_zero]
    have := hs.1
    unfold envelope
    positivity

private theorem compact_gap {k : ℕ} {Φ : Saddle.Flow}
    (hS : 0 < S) (hst : S ≤ T) (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hθ : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 T ×ˢ univ))
    (hΦ : Saddle.Tracks u T Φ) (hK : IsCompact K)
    (hz : ∀ s ∈ Icc 0 S, ∀ x ∉ K, θ s x = 0)
    (h₀ : Jets k L a (θ 0))
    (hD : ∀ s ∈ Ioo 0 S, ∀ A : ℝ, 0 ≤ A → Jets k L A (θ s) →
      ∀ i ≤ k, ∀ x ∈ K, ‖material (fun z => iteratedFDeriv ℝ i (θ z)) u s x‖ ≤
        (b + r * A) * L^i) :
    ∀ t ∈ Icc 0 S, Jets k L ((a + b*t) * exp (r*t)) (θ t) := by
  let Ω := Icc 0 S ×ˢ insert (0 : Point) K
  let D := fun (i : ℕ) (z : ℝ × Point) =>
    ‖iteratedFDeriv ℝ i (θ z.1) z.2‖ / L^i / exp (r*z.1) - (a + b*z.1)
  have hc (i : ℕ) : ContinuousOn (D i) Ω := by
    have hj := (smooth_iterated_space (hS.trans_le hst) hθ i).continuousOn
    have hΩ : Ω ⊆ Icc 0 T ×ˢ (univ : Set Point) :=
      prod_mono (Icc_subset_Icc_right hst) (subset_univ _)
    exact (((hj.mono hΩ).norm.div_const _).div (by fun_prop)
      (fun z _ => (exp_pos _).ne')).sub (by fun_prop)
  have hΩ : IsCompact Ω := isCompact_Icc.prod (hK.insert 0)
  have hne : Ω.Nonempty := ⟨(0,0),left_mem_Icc.mpr hS.le,mem_insert _ _⟩
  obtain ⟨i,hi,⟨t,x⟩,⟨ht,_⟩,hmax⟩ := maximum hΩ hne D hc k
  let δ := D i (t,x)
  have majorize (d : ℝ) (hd : 0 ≤ d) (hδ : δ ≤ d) (s : ℝ) (hs : s ∈ Icc 0 S) :
      Jets k L (envelope a b r d s) (θ s) := by
    intro j hj y
    by_cases hy : y ∈ K
    · have h : D j (s,y) ≤ d := (hmax j hj (s,y) ⟨hs,mem_insert_of_mem _ hy⟩).trans hδ
      change ‖iteratedFDeriv ℝ j (θ s) y‖ / L^j / exp (r*s) - (a + b*s) ≤ d at h
      rw [sub_le_iff_le_add',div_le_iff₀ (exp_pos _),div_le_iff₀ (by positivity)] at h
      exact h
    · rw [vanish hK hz hs hy j,norm_zero]
      have := hs.1
      unfold envelope
      positivity
  suffices hδ : δ ≤ 0 by
    simpa only [envelope,add_zero] using majorize 0 le_rfl hδ
  by_contra! hδ
  have hR (s : ℝ) (hs : s ∈ Ioo 0 S) :
      ∀ y ∈ K, ‖material (fun z => iteratedFDeriv ℝ i (θ z)) u s y‖ ≤
        (b + r * envelope a b r δ s) * L^i := by
    have := hs.1
    exact hD s hs _ (by unfold envelope; positivity)
      (majorize δ hδ.le le_rfl s (Ioo_subset_Icc_self hs)) i hi
  obtain ⟨hX,hx⟩ := hΦ.1 t (Icc_subset_Icc_right hst ht) x
  have hh := path_gap i hS hst hL ha hb hr hδ.le hθ hX hK hz (h₀ i hi _) hR ht
  rw [hx] at hh
  have lt : D i (t,x) < δ := by
    change ‖iteratedFDeriv ℝ i (θ t) x‖ / L^i / exp (r*t) - (a + b*t) < δ
    rw [sub_lt_iff_lt_add',div_lt_iff₀ (exp_pos _),div_lt_iff₀ (by positivity)]
    exact (lt_add_of_pos_right _ (mul_pos hδ (pow_pos hL _))).trans_le hh
  exact (lt_irrefl δ) lt

/-- The commutator costs at most `2^k - 1` times the scaled strain.
The remaining copy of the strain comes from the source hypothesis.
The resulting constant is independent of the compact set and of the
length of the smooth slab. -/
theorem jet_flow_explicit (k : ℕ) {Φ : Saddle.Flow}
    (hS : 0 < S) (hst : S ≤ T)
    (hθ : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hΦ : Saddle.Tracks u T Φ) (hL : 0 < L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) (hK : IsCompact K)
    (hz : ∀ t ∈ Icc 0 S, ∀ x ∉ K, θ t x = 0)
    (h₀ : Jets k L a (θ 0))
    (hR : ∀ t ∈ Ioo 0 S, ∀ A : ℝ, 0 ≤ A → Jets k L A (θ t) → ∀ x ∈ K,
      (∀ i : ℕ, i ≤ k → 1 ≤ i → ‖iteratedFDeriv ℝ i (u t) x‖ ≤ B*L^(i-1)) ∧
      ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i (material θ u t) x‖ ≤ (b+B*A)*L^i) :
    ∀ t ∈ Icc 0 S, Jets k L ((a+b*t) * exp (2^k*B*t)) (θ t) := by
  refine compact_gap hS hst hL ha hb (by positivity) hθ hΦ hK hz h₀ ?_
  intro s hs A hA hjet i hi x hx
  obtain ⟨hU,hF⟩ := hR s hs A hA hjet x hx
  have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le hst⟩
  refine (material_bound_sharp i hθ hu hs' x hL hA hB
    (show 0 ≤ b+B*A by positivity)
    (fun j hj => hjet j (hj.trans hi) x)
    (fun j hj => hU j (hj.trans hi)) (fun j hj => hF j (hj.trans hi))).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL.le _)
  calc
    _ = b + 2^i * B * A := by ring
    _ ≤ b + 2^k * B * A := by
      have hpow : (2:ℝ)^i ≤ 2^k := pow_le_pow_right₀ (by norm_num) hi
      gcongr

/-- Simultaneous Gronwall comparison for the full family of spatial jets.
The source may use the current scaled bound of the family. -/
theorem jet_flow (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T S L a b B : ℝ} {θ : History} {u : Wind}
      {Φ : Saddle.Flow} {K : Set Point},
      0 < S → S ≤ T →
      ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 T ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ) →
      Saddle.Tracks u T Φ → 0 < L → 0 ≤ a → 0 ≤ b → 0 ≤ B → IsCompact K →
      (∀ t ∈ Icc 0 S, ∀ x ∉ K, θ t x = 0) → Jets k L a (θ 0) →
      (∀ t ∈ Ioo 0 S, ∀ A : ℝ, 0 ≤ A → Jets k L A (θ t) → ∀ x ∈ K,
        (∀ i : ℕ, i ≤ k → 1 ≤ i → ‖iteratedFDeriv ℝ i (u t) x‖ ≤ B*L^(i-1)) ∧
        ∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i (material θ u t) x‖ ≤ (b+B*A)*L^i) →
      ∀ t ∈ Icc 0 S, Jets k L ((a+b*t) * exp (C*B*t)) (θ t) :=
  ⟨2^k, by positivity, fun {_ _ _ _ _ _ _ _ _ _} => jet_flow_explicit k⟩

end LogEuler.Plane.Rough.Insert
