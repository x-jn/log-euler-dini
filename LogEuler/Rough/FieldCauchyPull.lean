/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.FieldCauchyCore
public import LogEuler.Rough.EnvelopeFlow
public import LogEuler.Rough.Compose
public import LogEuler.Rough.ComposeConst

/-! Stability under pullback by the true inverse flows.
The integral comparison uses volume preservation for each inverse map. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace LogEuler.Plane.Rough

variable {p a b T : ℝ} {f : ℕ → Field} {θ : ℕ → History}
  {u : ℕ → ℝ → Point → Point}

theorem field_cauchy_of_inverse {Φ : ℕ → Saddle.Flow} (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hf : ∀ n, ModBound a (f n) b) (hl : ∀ n, (∫ x, |f n x|) ≤ b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ModBound a (f n-f m) ε ∧ (∫ x, |f n x-f m x|) ≤ ε)
    (hΦ : ∀ n, Saddle.Tracks (u n) T (Φ n)) (hA : ∀ n, Saddle.Area (Φ n) T)
    (hx : UniMapCauchy (Icc 0 T) (fun n t x => Φ n t x 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      ModBound a (θ n t-θ m t) ε ∧ (∫ x, |θ n t x-θ m t x|) ≤ ε ∧
      ∀ x, ‖u n t x-u m t x‖ ≤ ε ∧ ‖fderiv ℝ (u n t) x-fderiv ℝ (u m t) x‖ ≤ ε := by
  let X := fun n t x => Φ n t x 0
  have h0 : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (h 0).1.le
  have hr (n : ℕ) : Rapid (f n) := (h n).2.1 ▸ (h n).rapid_at h0
  have he (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : θ n t = f n ∘ X n t := by
    funext x
    obtain ⟨hX,he⟩ := (hΦ n).1 t ht x
    simpa only [he,Function.comp_apply,X] using (h n).conserved hX ht
  have hm : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ModBound a (f n-f m) ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun n hn m hm => (hN n hn m hm).1⟩
  have htail := slab_mod_tails hp hpa ha h hf hl hm
  refine field_cauchy_of_mod_l1 hp hpa ha h
    (mod_cauchy_of_pull (hp.trans hpa) hf hm htail he hx) ?_
  have hinit : UniL1Cauchy (Icc 0 T) (fun n (_ : ℝ) => f n) := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun n hn m hm _ _ => ?_⟩
    simpa only [Real.norm_eq_abs] using (hN n hn m hm).2
  have hx' (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : MeasurePreserving (X n t) volume volume :=
    Dipole.pull_meas (hΦ n) (hA n) ht h0
  have hpull := hinit.comp_preserving (fun n _ _ => (hr n).integrable)
    (fun n => LocalUniformOn.const (hr n).1.continuous)
    (fun n => TightL1On.const (hr n).integrable) hx' hx
  intro ε hε
  obtain ⟨N,hN⟩ := hpull ε hε
  refine ⟨N,fun n hn m hm t ht => ?_⟩
  rw [he n t ht,he m t ht]
  simpa only [Real.norm_eq_abs] using hN n hn m hm t ht

end LogEuler.Plane.Rough
