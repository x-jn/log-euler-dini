/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PullProduct
public import LogEuler.Rough.PullDerivative
public import LogEuler.Rough.Envelope
public import LogEuler.Rough.FieldCauchy

/-! Strong convergence of transported derivatives in particle labels for
smooth double-log solutions with Cauchy initial data. The conclusion
retains the supremum over the entire closed time interval. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Saddle

variable {p a b T : ℝ} {f : ℕ → Field} {θ : ℕ → History} {u : ℕ → Saddle.Wind}
  {Φ : ℕ → Saddle.Flow}

/-- A common forward-map comparison at all times and all labels. -/
theorem double_forward_cauchy (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hΦ : ∀ n, Tracks (u n) T (Φ n))
    (hf : ∀ n, ModBound a (f n) b) (hl : ∀ n, (∫ x, |f n x|) ≤ b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N,
      ModBound a (f n-f j) ε ∧ (∫ x, |f n x-f j x|) ≤ ε) :
    UniMapCauchy (Icc 0 T) (fun n s x => Φ n 0 x s) := by
  have ha' (n : ℕ) := area_of_symbol (SymbolBound.doublePower_bound hp) (h n) (hΦ n)
  intro ε hε
  obtain ⟨δ,hδ,hpair⟩ := pair_flow hp hpa ha b T hε
  obtain ⟨N,hN⟩ := hc δ hδ
  refine ⟨N,fun n hn j hj t ht x => ?_⟩
  obtain ⟨hd,hi⟩ := hN n hn j hj
  exact (hpair (h n) (h j) (hf n) (hf j) (hl n) (hl j)
    (hΦ n) (ha' n) (hΦ j) (ha' j) hd.1 hi t ht x).1

/-- With Cauchy initial data, the scalar, gradient and Hessian each
form an L¹ Cauchy family in their own forward coordinates, uniformly
on the common closed time interval. Includes the Euler endpoint. -/
theorem double_pull_cauchy (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hΦ : ∀ n, Tracks (u n) T (Φ n))
    (hf : ∀ n, ModBound a (f n) b) (hs : ∀ n, SobBound (f n) b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N,
      ModBound a (f n-f j) ε ∧ SobBound (f n-f j) ε) :
    ∀ i : ℕ, i ≤ 2 → UniL1Cauchy (Icc 0 T) (fun n => pullJet i (θ n) (Φ n)) := by
  have hl (n : ℕ) : (∫ x, |f n x|) ≤ b := by
    simpa only [Real.norm_eq_abs] using (hs n).l1.2
  have hc₀ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N,
      ModBound a (f n-f j) ε ∧ (∫ x, |f n x-f j x|) ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N, fun n hn j hj => ⟨(hN n hn j hj).1,?_⟩⟩
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hN n hn j hj).2.l1.2
  have hx := double_forward_cauchy hp hpa ha h hΦ hf hl hc₀
  have hg := field_cauchy hp hpa ha h hf hl hc₀
  obtain ⟨B,hB,hcap⟩ := double_budget hp hpa ha b T
  obtain ⟨M,_,henv⟩ := double_envelope hp hpa ha b T
  have hbound (n : ℕ) := hcap (h n) le_rfl (hf n) (hl n)
  have hsob (n : ℕ) := henv (h n) le_rfl (hf n) (hs n)
  refine pull_cauchy (SymbolBound.doublePower_bound hp) h hΦ hB.le
    (fun n t ht x => ((hbound n t ht).2.1 x).2) hsob ?_ ?_ ?_
  · intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N, fun n hn j hj => (hN n hn j hj).2⟩
  · refine double_alongDu_cauchy hp (hpa.trans ha) h hx hsob ?_
    intro ε hε
    obtain ⟨N,hN⟩ := hg ε hε
    exact ⟨N, fun n hn j hj t ht x => ((hN n hn j hj t ht).2.2 x).2⟩
  · refine double_pullForce_cauchy hp h hΦ hx hsob
      (fun n t ht => (hbound n t ht).1.of_le_exp (hp.trans hpa)) ?_
    intro ε hε
    obtain ⟨N,hN⟩ := hg ε hε
    exact ⟨N, fun n hn j hj t ht => (hN n hn j hj t ht).1.of_le_exp (hp.trans hpa)⟩

/-- Direct formulation in the completed initial-data norm. The
solutions in the sequence are smooth, so their initial differences
are rapid and the completed bound controls the actual derivatives. -/
theorem double_pull_cauchy_of_XBound (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (h : ∀ n, Closed (doublePower p) (f n) T (θ n) (u n))
    (hΦ : ∀ n, Tracks (u n) T (Φ n))
    (hf : ∀ n, XBound a (f n) b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, XBound a (f n-f j) ε) :
    ∀ i : ℕ, i ≤ 2 → UniL1Cauchy (Icc 0 T) (fun n => pullJet i (θ n) (Φ n)) := by
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,(h 0).1.le⟩
  have hr (n : ℕ) : Rapid (f n) := (h n).2.1 ▸ (h n).rapid_at hz
  refine double_pull_cauchy hp hpa ha h hΦ (fun n => (hf n).2.1)
    (fun n => (hf n).toSob (hr n)) ?_
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  exact ⟨N, fun n hn j hj => (xBound_iff_of_rapid ((hr n).sub (hr j))).mp (hN n hn j hj)⟩

end LogEuler.Plane.Rough
