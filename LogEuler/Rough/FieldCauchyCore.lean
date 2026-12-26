/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Budget
public import LogEuler.Rough.Sob
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! For a common time interval the propagated Dini tails are uniform
over both approximation number and observation time. Convergence of
the inverse maps then recovers the full weighted series in differences. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Rough

variable {p a b T : ℝ} {f : ℕ → Field} {θ : ℕ → History}
  {u : ℕ → ℝ → Point → Point}

/-- No loss of the initial weight exponent occurs in the transported tails. -/
theorem slab_mod_tails (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hf : ∀ n, ModBound a (f n) b) (hl : ∀ n, (∫ x, |f n x|) ≤ b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ModBound a (f n-f m) ε) :
    UniformModTails a (fun z : ℕ × Icc 0 T => θ z.1 z.2) := by
  obtain ⟨B,hB,hcap⟩ := double_budget hp hpa ha b T
  have ht := uniform_tails_of_cauchy (fun n => ⟨b,hf n⟩) hc
  apply ht.flow (hp.trans hpa) hB.le
  exact fun z => ⟨z.1,(hcap (h z.1) le_rfl (hf _) (hl _) z.2 z.2.property).2.2.2⟩

/-- Fix one data index after the initial Cauchy threshold. Only the
uniform continuity of that single field enters the positional tolerance. -/
theorem mod_cauchy_of_pull {X : ℕ → ℝ → Point → Point}
    (ha : 0 ≤ a) (hf : ∀ n, ModBound a (f n) b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ModBound a (f n-f m) ε)
    (htail : UniformModTails a (fun z : ℕ × Icc 0 T => θ z.1 z.2))
    (he : ∀ n, ∀ t ∈ Icc 0 T, θ n t = f n ∘ X n t)
    (hx : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      ∀ x, ‖X n t x-X m t x‖ ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      ModBound a (θ n t-θ m t) ε := by
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := htail.close ε hε
  obtain ⟨K,hK⟩ := hc (δ/3) (by positivity)
  obtain ⟨r,hr,huc⟩ := Metric.uniformContinuous_iff.mp ((hf K).uniformContinuous ha)
    (δ/3) (by positivity)
  obtain ⟨N,hN⟩ := hx (r/2) (by positivity)
  refine ⟨max K N,fun n hn m hm t ht => hclose (n,⟨t,ht⟩) (m,⟨t,ht⟩) (fun x => ?_)⟩
  change |θ n t x - θ m t x| ≤ δ
  rw [he n t ht,he m t ht,Function.comp_apply,Function.comp_apply]
  have hxy := hN n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm) t ht x
  have hd : dist (X n t x) (X m t x) < r := by
    rw [dist_eq_norm]
    exact hxy.trans_lt (half_lt_self hr)
  have hmid := huc hd
  rw [Real.dist_eq] at hmid
  have h₁ : |f n (X n t x) - f K (X n t x)| ≤ δ/3 :=
    (hK n ((le_max_left _ _).trans hn) K le_rfl).1 _
  have h₂ : |f K (X m t x) - f m (X m t x)| ≤ δ/3 :=
    (hK K le_rfl m ((le_max_left _ _).trans hm)).1 _
  exact (abs_sub_le _ (f K (X n t x)) _).trans ((add_le_add h₁
    ((abs_sub_le _ (f K (X m t x)) _).trans (add_le_add hmid.le h₂))).trans_eq (by ring))

/-- Linear control for differences of both velocity and derivative. -/
theorem double_diff_lip (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : Field} {u v : Point → Point} {b : ℝ},
      Rapid f → Rapid g → Velocity (doublePower p) f u → Velocity (doublePower p) g v →
      ModBound p (f-g) b → (∫ x, |f x-g x|) ≤ b →
      ∀ x, ‖u x-v x‖ ≤ C*b ∧ ‖fderiv ℝ u x-fderiv ℝ v x‖ ≤ C*b := by
  obtain ⟨C,hC,hvel⟩ := double_lip hp hu
  refine ⟨C,hC,?_⟩
  intro f g u v b hf hg hu hv hb hl x
  have h' := hvel (hf.sub hg) (hu.sub hv) hb hl x
  have hm := SymbolBound.doublePower_bound hp
  rw [fderiv_sub ((hu.smooth_of_bound hm hf.moments).differentiable (by simp) x)
    ((hv.smooth_of_bound hm hg.moments).differentiable (by simp) x)] at h'
  exact h'

/-- The scalar Cauchy bounds suffice for convergence in the bounded
spatial C¹ norm of velocity, with no time derivative required. -/
theorem field_cauchy_of_mod_l1 (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      ModBound a (θ n t-θ m t) ε)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      (∫ x, |θ n t x-θ m t x|) ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ Icc 0 T,
      ModBound a (θ n t-θ m t) ε ∧ (∫ x, |θ n t x-θ m t x|) ≤ ε ∧
      ∀ x, ‖u n t x-u m t x‖ ≤ ε ∧ ‖fderiv ℝ (u n t) x-fderiv ℝ (u m t) x‖ ≤ ε := by
  obtain ⟨C,hC,hvel⟩ := double_diff_lip hp (hpa.trans ha)
  intro ε hε
  let r := min ε (ε/C)
  have hr : 0 < r := by unfold r; positivity
  have h₁ : r ≤ ε := min_le_left _ _
  have h₂ : C*r ≤ ε := (le_div_iff₀' hC).mp (min_le_right _ _)
  obtain ⟨N,hN⟩ := hc r hr
  obtain ⟨K,hK⟩ := hl r hr
  refine ⟨max N K,fun n hn m hm t ht => ?_⟩
  have hmod := hN n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm) t ht
  have hl' := hK n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm) t ht
  refine ⟨hmod.mono h₁,hl'.trans h₁,fun x => ?_⟩
  have hv := hvel ((h n).rapid_at ht) ((h m).rapid_at ht)
    ((h n).2.2.2.2.2 t ht).2.1 ((h m).2.2.2.2.2 t ht).2.1 (hmod.of_le_exp hpa) hl' x
  exact ⟨hv.1.trans h₂,hv.2.trans h₂⟩

end LogEuler.Plane.Rough
