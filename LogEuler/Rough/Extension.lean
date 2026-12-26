/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Completion
public import LogEuler.Rough.SmoothGlobal

/-! Closing the smooth solution map on the intersection space. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a b c T : ℝ} {f g : Field} {θ η : History} {u v : Wind}

def Near (a T : ℝ) (θ : History) (u : Wind) (η : History) (v : Wind) (b : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, XBound a (θ t - η t) b ∧ OneBound (u t - v t) b

theorem Near.symm (h : Near a T θ u η v b) : Near a T η v θ u b := by
  intro t ht
  refine ⟨(h t ht).1.symm, ?_⟩
  rw [← neg_sub]
  constructor
  · intro x
    rw [Pi.neg_apply, norm_neg]
    exact (h t ht).2.1 x
  · intro x
    rw [fderiv_neg, norm_neg]
    exact (h t ht).2.2 x

theorem Near.triangle {ξ : History} {w : Wind} (h : Near a T θ u η v b)
    (k : Near a T η v ξ w c) (hv : OneCont (Icc 0 T) u)
    (hw : OneCont (Icc 0 T) v) (hz : OneCont (Icc 0 T) w) :
    Near a T θ u ξ w (b+c) := by
  intro t ht
  refine ⟨(h t ht).1.triangle (k t ht).1, ?_⟩
  have h₁ := (hv.1 t ht).1.differentiable_one
  have h₂ := (hw.1 t ht).1.differentiable_one
  have h₃ := (hz.1 t ht).1.differentiable_one
  rw [← sub_add_sub_cancel (u t) (v t) (w t)]
  constructor
  · intro x
    rw [Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add ((h t ht).2.1 x) ((k t ht).2.1 x))
  · intro x
    rw [fderiv_add ((h₁ x).sub (h₂ x)) ((h₂ x).sub (h₃ x))]
    exact (norm_add_le _ _).trans (add_le_add ((h t ht).2.2 x) ((k t ht).2.2 x))

theorem Near.mono (h : Near a T θ u η v b) (hc : b ≤ c) : Near a T θ u η v c := by
  intro t ht
  exact ⟨(h t ht).1.mono hc, fun x => ((h t ht).2.1 x).trans hc,
    fun x => ((h t ht).2.2 x).trans hc⟩

def Strong (m : ℝ → ℝ) (f : Field) (θ : History) (u : Wind) : Prop :=
  Rapid f ∧ ∀ T : ℝ, 0 < T → Closed m f T θ u

def Coherent (m : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ {b T : ℝ} {f : ℕ → Field} {θ : ℕ → History} {u : ℕ → Wind},
    0 < T → (∀ n, Strong m (f n) (θ n) (u n)) →
    (∀ n, XBound a (f n) b) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, XBound a (f n - f j) ε) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, Near a T (θ n) (u n) (θ j) (u j) ε

private def interlace {α : Type*} (f g : ℕ → α) (n : ℕ) :=
  if n%2 = 0 then f (n/2) else g (n/2)

private theorem near_base {x : Field} (hx : XBound a x b) (h : Coherent m a)
    (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g θ u η v, Strong m f θ u → Strong m g η v →
      XBound a (f - x) δ → XBound a (g - x) δ → Near a T θ u η v ε := by
  by_contra! he
  have hh := fun n => he (Density.radius n) (Density.radius_pos n)
  choose F G Θ U Η V hF hG hi hj hk using hh
  let Y := interlace F G
  let H := interlace Θ Η
  let W := interlace U V
  have hs (n : ℕ) : Strong m (Y n) (H n) (W n) := by
    dsimp only [Y, H, W, interlace]
    split
    · exact hF _
    · exact hG _
  have hr (n : ℕ) : XBound a (Y n - x) (Density.radius (n/2)) := by
    dsimp only [Y, interlace]
    split
    · exact hi _
    · exact hj _
  have hb (n : ℕ) : XBound a (Y n) (1+b) := by
    have he : Density.radius (n/2) ≤ 1 := by
      unfold Density.radius
      exact div_le_self zero_le_one (by simp)
    simpa only [sub_add_cancel] using ((hr n).mono he).add hx
  have hc : ∀ d : ℝ, 0 < d → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, XBound a (Y n - Y j) d := by
    intro d hd
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Density.radius_small.eventually (gt_mem_nhds (half_pos hd)))
    refine ⟨2*N, fun n hn j hj' => ?_⟩
    have h₁ := (hr n).mono (le_of_lt (hN (n/2) (by omega)))
    have h₂ := (hr j).mono (le_of_lt (hN (j/2) (by omega)))
    simpa only [add_halves] using h₁.triangle h₂.symm
  obtain ⟨N,hN⟩ := h hT hs hb hc ε hε
  apply hk N
  have e := hN (2*N) (by omega) (2*N+1) (by omega)
  simpa only [H, W, interlace, show (2*N)%2 = 0 by omega, show (2*N+1)%2 ≠ 0 by omega,
    ite_true, ite_false, show (2*N)/2 = N by omega, show (2*N+1)/2 = N by omega] using e

/-- Global solutions approximable on each compact interval by smooth ones. -/
def Approximable (m : ℝ → ℝ) (a : ℝ) (f : Field) (θ : History) (u : Wind) : Prop :=
  Global m a f θ u ∧ ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
    ∃ g η v, Strong m g η v ∧ Global m a g η v ∧ XBound a (g-f) ε ∧ Near a T η v θ u ε

theorem Coherent.extend (h : Coherent m a)
    (hc : ∀ f, InX a f → ∃ θ u, Approximable m a f θ u) : Persists m a := by
  have ho : ∀ f, ∃ θ u, InX a f → Approximable m a f θ u := by
    intro f
    by_cases hx : InX a f
    · obtain ⟨θ,u,hu⟩ := hc f hx
      exact ⟨θ,u,fun _ => hu⟩
    exact ⟨0,0,fun hf => (hx hf).elim⟩
  choose H V hH using ho
  refine ⟨H,V,fun f hf => (hH f hf).1, ?_⟩
  intro f hf T hT ε hε
  have hf' := hH f hf
  obtain ⟨b,hb⟩ := hf
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hd⟩ := near_base hb h hT _ hε'
  refine ⟨δ/2, half_pos hδ, fun g hg hx => ?_⟩
  let d := min (ε/3) (δ/2)
  have hd0 := lt_min hε' (half_pos hδ)
  obtain ⟨F,Θ,U,hF,hU,hi,hj⟩ := hf'.2 T hT d hd0
  have hg' := hH g hg
  obtain ⟨G,Η,W,hG,hW,hk,hl⟩ := hg'.2 T hT d hd0
  have hd1 : d ≤ δ/2 := min_le_right _ _
  have hd2 : d ≤ ε/3 := min_le_left _ _
  have hm := hd G F Η W Θ U hG hF
    ((hk.triangle hx).mono (by linarith)) (hi.mono (by linarith))
  have hmw := hl.symm.triangle hm (hg'.1 T hT).2 (hW T hT).2 (hU T hT).2
  exact (hmw.triangle hj (hg'.1 T hT).2 (hU T hT).2 (hf'.1 T hT).2).mono (by linarith)

end LogEuler.Plane.Rough
