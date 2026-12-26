/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.FieldCauchyPull
public import LogEuler.Rough.PairFlow

/-! Uniform Cauchy estimates for smooth solutions from the initial data.
All flow and volume-preservation properties are derived on the given slab. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace LogEuler.Plane.Rough

variable {p a b T : ℝ} {f : ℕ → Field} {θ : ℕ → History}
  {u : ℕ → ℝ → Point → Point}

/-- A common Cauchy threshold works at every time and every spatial point.
The weighted Dini estimate retains exponent a even when p is smaller. -/
theorem field_cauchy (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hf : ∀ n, ModBound a (f n) b) (hl : ∀ n, (∫ x, |f n x|) ≤ b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ModBound a (f n-f m) ε ∧ (∫ x, |f n x-f m x|) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      ModBound a (θ n t-θ m t) ε ∧ (∫ x, |θ n t x-θ m t x|) ≤ ε ∧
      ∀ x, ‖u n t x-u m t x‖ ≤ ε ∧ ‖fderiv ℝ (u n t) x-fderiv ℝ (u m t) x‖ ≤ ε := by
  choose Φ hΦ hA using (fun n => double_tracks hp (hpa.trans ha) (h n))
  refine field_cauchy_of_inverse hp hpa ha h hf hl hc hΦ hA ?_
  intro ε hε
  obtain ⟨δ,hδ,hpair⟩ := pair_flow hp hpa ha b T hε
  obtain ⟨N,hN⟩ := hc δ hδ
  refine ⟨N,fun n hn m hm t ht x => ?_⟩
  obtain ⟨hd,hi⟩ := hN n hn m hm
  exact (hpair (h n) (h m) (hf n) (hf m) (hl n) (hl m)
    (hΦ n) (hA n) (hΦ m) (hA m) hd.1 hi t ht x).2

end LogEuler.Plane.Rough
