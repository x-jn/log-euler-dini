/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PullPair
public import LogEuler.Rough.PullGrowth

/-! Spatial integration in particle labels and a quantitative comparison
of all orders entering the W²,¹ norm. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Saddle

variable {m n : ℝ → ℝ} {f g : Field} {T t L M δ : ℝ} {θ η : History}
  {u v : Wind} {Φ Ψ : Flow} {X Y : ℝ → Point}

open Real

private theorem gap_zero (h : Closed m f T θ u) (k : Closed n g T η v)
    (hΦ : Tracks u T Φ) (hΨ : Tracks v T Ψ)
    (hs : SobBound (f-g) δ) {i : ℕ} (hi : i ≤ 2) :
    Integrable (pullGap i θ η Φ Ψ 0) ∧ (∫ x, pullGap i θ η Φ Ψ 0 x) ≤ δ := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.1.le⟩
  have hf : ContDiff ℝ ∞ f := h.2.1 ▸ (h.2.2.2.2.2 0 h₀).1
  have hg : ContDiff ℝ ∞ g := k.2.1 ▸ (k.2.2.2.2.2 0 h₀).1
  have he : pullGap i θ η Φ Ψ 0 = fun x => ‖iteratedFDeriv ℝ i (f-g) x‖ := by
    funext x
    unfold pullGap pullJet
    rw [h.2.1,k.2.1,(hΦ.1 0 h₀ x).2,(hΨ.1 0 h₀ x).2,
      iteratedFDeriv_sub (hf.of_le (by simp)) (hg.of_le (by simp))]
    rfl
  rw [he]
  exact ⟨(hs i hi).1.norm,(hs i hi).2⟩

private theorem remainder_integral (hm : SymbolBound m) (hn : SymbolBound n)
    (h : Closed m f T θ u) (k : Closed n g T η v)
    (hΦ : Tracks u T Φ) (hΨ : Tracks v T Ψ) (hδ : 0 ≤ δ) (ht : t ∈ Icc 0 T)
    (hs : SobBound (η t) M)
    (he : (∫ x, ‖pullForce θ u Φ t x - pullForce η v Ψ t x‖) ≤ δ)
    {i : ℕ} (hi : i ≤ 2) :
    Integrable (pullRemainder i δ θ η u v Φ Ψ t) ∧
    (∫ x, pullRemainder i δ θ η u v Φ Ψ t x) ≤ 2*δ*M+δ := by
  have hA := area_of_symbol hm h hΦ
  have hB := area_of_symbol hn k hΨ
  have h₁ := pullForce_integrable hm h hΦ hA ht
  have h₂ := pullForce_integrable hn k hΨ hB ht
  have h₃ : Integrable (fun x => ‖pullForce θ u Φ t x - pullForce η v Ψ t x‖) :=
    (h₁.sub h₂).norm
  obtain ⟨hJ,hb⟩ := pullJet_integrable k hΨ hB ht hs hi
  have hR := hJ.norm.const_mul (2*δ)
  refine ⟨hR.add h₃, ?_⟩
  unfold pullRemainder
  rw [integral_add hR h₃, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) he

/-- A single threshold δ controls the three additive errors, namely
the initial Sobolev difference, the coefficient difference and the
difference of the transported contractions. The conclusion is uniform
in the observation time. -/
theorem pull_estimate (hm : SymbolBound m) (hn : SymbolBound n)
    (h : Closed m f T θ u) (k : Closed n g T η v)
    (hΦ : Tracks u T Φ) (hΨ : Tracks v T Ψ)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hl : ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (u s) x‖ ≤ L)
    (hs : ∀ s ∈ Icc 0 T, SobBound (η s) M)
    (h₀ : SobBound (f-g) δ)
    (hd : ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (u s) (Φ 0 x s) - fderiv ℝ (v s) (Ψ 0 x s)‖ ≤ δ)
    (he : ∀ s ∈ Icc 0 T, (∫ x, ‖pullForce θ u Φ s x - pullForce η v Ψ s x‖) ≤ δ)
    {i : ℕ} (hi : i ≤ 2) (ht : t ∈ Icc 0 T) :
    Integrable (pullGap i θ η Φ Ψ t) ∧
    (∫ x, pullGap i θ η Φ Ψ t x) ≤ exp (2*L*T) * (δ + T*(2*δ*M+δ)) := by
  refine label_gronwall ht (by positivity) (pullGap_continuous h k hΦ hΨ i)
    (fun _ _ => norm_nonneg _) (gap_zero h k hΦ hΨ h₀ hi)
    (pullRemainder_continuous h k hΦ hΨ i δ) (pullRemainder_nonneg hδ) ?_ ?_
  · intro s hh
    exact remainder_integral hm hn h k hΦ hΨ hδ hh (hs s hh) (he s hh) hi
  · intro s hh x
    exact pull_point h k hΦ hΨ hL hδ hl hd hi hh x

end LogEuler.Plane.Rough
