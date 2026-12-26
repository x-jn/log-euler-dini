/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Extension
public import LogEuler.Rough.GlobalLimit
public import LogEuler.Rough.Physical

/-! Persistence and continuity on the weighted Dini and Sobolev intersection. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

theorem double_coherent {p a : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1) :
    Coherent (doublePower p) a := by
  intro b T f θ u hT hs hb hc
  exact double_x_cauchy_auto hp hpa ha (fun n => (hs n).2 T hT) hb hc

theorem double_approximable {p a : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    {f : Field} (hf : InX a f) : ∃ θ u, Approximable (doublePower p) a f θ u := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨g,hg,hu,he⟩ := hb.density_ball
  choose θ u hgl hcl using fun n => double_global_smooth hp hpa ha (hg.1 n)
  have hs : ∀ n, Strong (doublePower p) (g n) (θ n) (u n) := fun n => ⟨hg.1 n,hcl n⟩
  have hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, XBound a (g n - g j) ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := he _ (half_pos hε)
    exact ⟨N,fun n hn j hj => by
      simpa only [add_halves] using (hN n hn).triangle (hN j hj).symm⟩
  obtain ⟨H,V,hv,hk⟩ := global_limit ⟨p,hp,Or.inr rfl⟩ hgl hg.2.1
    (fun _ hT => double_coherent hp hpa ha hT hs hu hc)
  refine ⟨H,V,hv,fun T hT ε hε => ?_⟩
  obtain ⟨N,hN⟩ := he ε hε
  obtain ⟨M,hM⟩ := hk T hT ε hε
  exact ⟨g (max N M),θ (max N M),u (max N M),hs _,hgl _,
    hN _ (le_max_left _ _),hM _ (le_max_right _ _)⟩

/-- Every datum in the intersection has a global solution. The map to scalar
and velocity histories is continuous at every datum on every finite slab. -/
theorem double_persists {p a : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1) :
    Persists (doublePower p) a :=
  Coherent.extend (m := doublePower p) (a := a) (double_coherent hp hpa ha)
    (fun _ => double_approximable hp hpa ha)

end LogEuler.Plane.Rough
