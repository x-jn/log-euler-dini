/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertJetFlow
import all LogEuler.Rough.InsertJetFlow

/-! Close a simultaneous jet estimate by the first contact on a compact slab. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert.Fixed

variable {m : ℝ → ℝ} {T U S t a C R D ρ A η ε δ : ℝ} {k l N : ℕ}
  {f F g : Field} {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {K : Set Point}

theorem jets_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Point → E} (hj : Jets k 1 A h) {i : ℕ} (hi : i ≤ k) (x : Point) :
    ‖iteratedFDeriv ℝ i h x‖ ≤ A := by simpa using hj i hi x

theorem jets_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Point → E} (hj : Jets k 1 A h) {j : ℕ} (hj' : j ≤ k) (hh : A ≤ C) :
    Jets j 1 C h := fun i hi x => by simpa using (jets_le hj (hi.trans hj') x).trans hh

private theorem first_contact (hU : 0 < U) (hsu : S ≤ U)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 U ×ˢ univ))
    (hK : IsCompact K) (hz : ∀ s ∈ Icc 0 S, ∀ x ∉ K, θ s x = 0)
    (hε : ε < 1)
    (h : ∀ t ∈ Icc 0 S, (∀ s ∈ Ioo 0 t, Jets k 1 1 (θ s)) → Jets k 1 ε (θ t)) :
    ∀ t ∈ Icc 0 S, Jets k 1 ε (θ t) := by
  let Ω := Icc 0 S ×ˢ K
  have hΩ : IsCompact Ω := isCompact_Icc.prod hK
  let : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  let bad := fun i : Fin (k+1) =>
    (fun z : Ω => z.val.1) '' {z : Ω | 1 ≤ ‖iteratedFDeriv ℝ i.val (θ z.val.1) z.val.2‖}
  have hc : IsCompact (⋃ i, bad i) := by
    refine isCompact_iUnion fun i => ?_
    have hj := (smooth_iterated_space hU hg i.val).continuousOn
    have hsub : Ω ⊆ Icc 0 U ×ˢ (univ : Set Point) :=
      prod_mono (Icc_subset_Icc_right hsu) (subset_univ _)
    exact (isClosed_le continuous_const (hj.mono hsub).domRestrict.norm).isCompact.image
      (continuous_subtypeVal.fst)
  have hn (s : ℝ) (hs : s ∈ Icc 0 S) (hh : s ∉ ⋃ i, bad i) : Jets k 1 1 (θ s) := by
    intro i hi x
    by_cases hx : x ∈ K
    · simp only [one_pow,one_mul]
      refine le_of_not_gt fun h' => hh (mem_iUnion.mpr ?_)
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟨(s,x),hs,hx⟩, h'.le, rfl⟩
    · simp [vanish hK hz hs hx i]
  have hempty : ¬ (⋃ i, bad i).Nonempty := by
    intro ne
    obtain ⟨s,hs,hm⟩ := hc.exists_isLeast ne
    obtain ⟨i,z,hz',rfl⟩ := mem_iUnion.mp hs
    have h' := h _ z.property.1 fun r hr => hn r
      ⟨hr.1.le,hr.2.le.trans z.property.1.2⟩ (fun hmem => hr.2.not_ge (hm hmem))
    exact hε.not_ge (le_trans hz' (jets_le h' (Nat.le_of_lt_succ i.isLt) z.val.2))
  intro t ht
  exact h t ht (fun s hs => hn s ⟨hs.1.le,hs.2.le.trans ht.2⟩ fun h' => hempty ⟨s,h'⟩)

/-- A bound for the velocity only while the error is at most one suffices.
The trial can be arbitrarily short, including a test of zero length. -/
theorem propagate (k : ℕ) (hT : 0 < T) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ {U S : ℝ} {θ : History} {v : Wind} {Φ : Saddle.Flow}
      {K : Set Point}, 0 < U → U ≤ T → S ≤ U →
      ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 U ×ˢ univ) →
      ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 U ×ˢ univ) →
      Saddle.Tracks v U Φ → IsCompact K → (∀ s ∈ Icc 0 S, ∀ x ∉ K, θ s x = 0) → θ 0 = 0 →
      (∀ s ∈ Ioo 0 S, Jets k 1 1 (θ s) → ∀ A : ℝ, 0 ≤ A → Jets k 1 A (θ s) →
        ∀ x ∈ K, (∀ i ≤ k, ‖iteratedFDeriv ℝ i (v s) x‖ ≤ C) ∧
        ∀ i ≤ k, ‖iteratedFDeriv ℝ i (material θ v s) x‖ ≤ C*δ+C*A) →
      ∀ s ∈ Icc 0 S, Jets k 1 ε (θ s) := by
  let e := min ε (1/2)
  have he : 0 < e := by unfold e; positivity
  let δ := min 1 (e / (C * T * exp (2^k*C*T)))
  have hd : δ ∈ Ioc (0:ℝ) 1 := ⟨by unfold δ; positivity,min_le_left _ _⟩
  refine ⟨δ,hd,?_⟩
  intro U S θ v Φ K hU hut hsu hg hv hΦ hK hz h₀ hR
  have hinit : Jets k 1 0 (θ 0) := by intro i hi x; simp [h₀]
  suffices h : ∀ s ∈ Icc 0 S, Jets k 1 e (θ s) from
    fun s hs => jets_mono (h s hs) le_rfl (min_le_left _ _)
  apply first_contact hU hsu hg hK hz (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  intro t ht hpre
  rcases ht.1.eq_or_lt with heq | ht'
  · rw [← heq]
    exact jets_mono hinit le_rfl he.le
  have hsmall : 0 + C*δ*t ≤ C*δ*T := by
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (ht.2.trans (hsu.trans hut)) (mul_nonneg hC.le hd.1.le)
  have hD : (0 + C*δ*t) * exp (2^k*C*t) ≤ e := by
    refine (mul_le_mul hsmall (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (ht.2.trans (hsu.trans hut)) (by positivity))) (exp_pos _).le (by have := hd.1; positivity)).trans ?_
    rw [show C*δ*T*exp (2^k*C*T) = δ * (C*T*exp (2^k*C*T)) by ring]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine jets_mono (jet_flow_explicit k ht' (ht.2.trans hsu) hg hv hΦ zero_lt_one
    le_rfl (mul_nonneg hC.le hd.1.le) hC.le hK
    (fun s hs => hz s (Icc_subset_Icc_right ht.2 hs)) hinit ?_ t (right_mem_Icc.mpr ht.1))
    le_rfl hD
  intro s hs A hA hj x hx
  obtain ⟨h₁,h₂⟩ := hR s ⟨hs.1,hs.2.trans_le ht.2⟩ (hpre s hs) A hA hj x hx
  exact ⟨fun i hi _ => by simpa using h₁ i hi, fun i hi => by simpa using h₂ i hi⟩

end LogEuler.Plane.Rough.Insert.Fixed
