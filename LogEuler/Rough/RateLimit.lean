/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Rate
public import LogEuler.Rough.Riccati

/-! Transfer of finite-level estimates to temporal endpoint rates. Spatial
derivatives need only converge at fixed positive times and fixed points. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Increments

variable {p : ℕ → ℝ → ℝ} {T C : ℝ} {u : Wind} {v : ℕ → Wind}

private theorem eval_tendsto {A : ℕ → Point →L[ℝ] Point} {D : Point →L[ℝ] Point}
    (h : Tendsto A atTop (𝓝 D)) (z : Point) :
    Tendsto (fun n => A n z) atTop (𝓝 (D z)) := by
  have hc : Continuous (fun F : Point →L[ℝ] Point => F z) :=
    continuous_id.clm_apply continuous_const
  exact (hc.tendsto D).comp h

/-- Taking the spatial derivative limit first on each positive time slice preserves the
sharp matrix coefficient and the global Euclidean upper bound. -/
theorem reverse_rate (h : Increments p T) (ht : 0 < T)
    (hd : ∀ s ∈ Ioc 0 T, ∀ x, Tendsto (fun n => fderiv ℝ (v n s) x) atTop
      (𝓝 (fderiv ℝ (u s) x)))
    (hc : ∀ s ∈ Ioc 0 T, ∀ᶠ n in atTop, fderiv ℝ (v n s) 0 (1,0) = (-p n s,0) ∧
      fderiv ℝ (v n s) 0 (0,1) = (0,p n s))
    (htr : ∀ s ∈ Ioc 0 T, ∀ x, ∀ᶠ n in atTop, (fderiv ℝ (v n s) x (1,0)).1 +
      (fderiv ℝ (v n s) x (0,1)).2 = 0)
    (hb : ∀ s ∈ Ioc 0 T, ∀ x, ∀ᶠ n in atTop, ‖fderiv ℝ (v n s) x‖ ≤ p n s + C) :
    Tendsto (fun t => (T-t) • fderiv ℝ (-u (T-t)) 0) (𝓝[<] T)
        (𝓝 ((1/2 : ℝ) • stretch)) ∧
    Tendsto (fun t => (T-t) * peakEuclid (-u (T-t))) (𝓝[<] T) (𝓝 (1/2 : ℝ)) := by
  have hq (s : ℝ) (hs : s ∈ Ioc 0 T) : Tendsto (fun n => p n s) atTop (𝓝 (peak p s)) :=
    (h.uniform ht hs.1).tendsto_at ⟨le_rfl,hs.2⟩
  refine Rough.reverse_rate (C := C) ht (h.half ht) ?_ ?_ ?_
  · intro s hs
    constructor
    · exact tendsto_nhds_unique (eval_tendsto (hd s hs 0) (1,0))
        (((hq s hs).neg.prodMk_nhds tendsto_const_nhds).congr'
          ((hc s hs).mono fun _ hn => hn.1.symm))
    · exact tendsto_nhds_unique (eval_tendsto (hd s hs 0) (0,1))
        ((tendsto_const_nhds.prodMk_nhds (hq s hs)).congr'
          ((hc s hs).mono fun _ hn => hn.2.symm))
  · intro s hs x
    have h₁ := (eval_tendsto (hd s hs x) (1,0)).fst_nhds
    have h₂ := (eval_tendsto (hd s hs x) (0,1)).snd_nhds
    exact tendsto_nhds_unique ((h₁.add h₂).congr' (htr s hs x)) tendsto_const_nhds
  · intro s hs x
    exact le_of_tendsto_of_tendsto (hd s hs x).norm ((hq s hs).add_const C) (hb s hs x)

/-- The endpoint quotient diverges even though only values, not spatial derivatives,
are assumed to converge at the endpoint. -/
theorem reverse_divergence (h : Increments p T) (ht : 0 < T)
    (hz : ∀ n, (v n 0 0).2 = 0) (hd : ∀ n, DifferentiableAt ℝ (v n 0) 0)
    (he : ∀ n, (fderiv ℝ (v n 0) 0 (0,1)).2 = p n 0)
    (hmono : ∀ n, ∀ᶠ y in 𝓝[>] 0, ∀ᶠ k in atTop,
      (v n 0 (0,y)).2 / y ≤ (v k 0 (0,y)).2 / y + C)
    (hv : ∀ x, Tendsto (fun k => v k 0 x) atTop (𝓝 (u 0 x))) :
    Tendsto (fun y : ℝ => ((fun t => -u (T-t)) T (0,y)).2 / y) (𝓝[>] 0) atBot ∧
    ¬ ∃ B : ℝ, ∀ᶠ x in 𝓝 (0 : Point),
      ‖(fun t => -u (T-t)) T x - (fun t => -u (T-t)) T 0‖ ≤ B * ‖x‖ := by
  have hq := reverse_divergence_of_truncations (v := fun n => v n 0) T (h.unbounded ht)
    hz hd he hmono hv
  refine ⟨hq, no_lipschitz_at_origin ?_ hq⟩
  have hh : (u 0 0).2 = 0 :=
    tendsto_nhds_unique ((hv 0).snd_nhds.congr' (Eventually.of_forall hz)) tendsto_const_nhds
  simp only [sub_self, Pi.neg_apply, Prod.snd_neg, hh, neg_zero]

end LogEuler.Plane.Rough.Increments
