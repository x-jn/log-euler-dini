/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.CompletionBasic

/-! Completeness of the weighted space and its continuous histories. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {a b c : ℝ} {f g : Field} {u : ℕ → Field}

private theorem rapid_cauchy (a : ℝ) (hr : ∀ n, Rapid (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, XBound a (u n - u m) ε) :
    ∃ g, ApproxSob g u ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, XBound a (u n - g) ε := by
  have ht (x : Point) : ∃ l : ℝ, Tendsto (fun n => u n x) atTop (𝓝 l) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := hc (ε/2) (half_pos hε)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [Real.dist_eq]
    exact ((hN n hn m hm).2.1.1 x).trans_lt (half_lt_self hε)
  choose g hg using ht
  have hu : ApproxSob g u := by
    refine ⟨hr,hg,fun ε hε => ?_⟩
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun n hn m hm => (hN n hn m hm).toSob ((hr n).sub (hr m))⟩
  refine ⟨g,hu,hu.toXError ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  refine ⟨N, fun n hn => ?_⟩
  exact ModBound.of_tendsto (u := fun m => u n - u m)
    (fun x => tendsto_const_nhds.sub (hg x))
    ((eventually_ge_atTop N).mono fun m hm => (hN n hn m hm).2.1)

/-- Completeness in the exact intersection bound, with no restriction on
the exponent. Take one rapid representative within a shrinking error at each
index. The Cauchy property passes to this diagonal and then back to the data. -/
theorem cauchy_complete (a : ℝ) {f : ℕ → Field} (hi : ∀ n, InX a (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, XBound a (f n - f m) ε) :
    ∃ g, InX a g ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, XBound a (f n - g) ε := by
  have hex (n : ℕ) : ∃ u : Field, Rapid u ∧ XBound a (u - f n) (Density.radius n) := by
    obtain ⟨u,hu,he⟩ := (hi n).density_X
    obtain ⟨N,hN⟩ := he _ (Density.radius_pos n)
    exact ⟨u N,hu.1 N,hN N le_rfl⟩
  choose u hr hu using hex
  have hu' (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ n ≥ N, XBound a (u n - f n) δ :=
    eventually_atTop.1 ((Density.radius_small.eventually (gt_mem_nhds hδ)).mono
      fun n hn => (hu n).mono hn.le)
  have hcu (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, XBound a (u n - u m) ε := by
    have hδ : 0 < ε/3 := by positivity
    obtain ⟨N,hN⟩ := hc _ hδ
    obtain ⟨M,hM⟩ := hu' _ hδ
    refine ⟨max N M, fun n hn m hm => ?_⟩
    have h₁ := hN n (le_of_max_le_left hn) m (le_of_max_le_left hm)
    have h₂ := hM n (le_of_max_le_right hn)
    have h₃ := hM m (le_of_max_le_right hm)
    exact ((h₂.triangle h₁).triangle h₃.symm).mono (by linarith)
  obtain ⟨g, _, hg⟩ := rapid_cauchy a hr hcu
  have he (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, XBound a (f n - g) ε := by
    obtain ⟨N,hN⟩ := hg _ (half_pos hε)
    obtain ⟨M,hM⟩ := hu' _ (half_pos hε)
    refine ⟨max N M, fun n hn => ?_⟩
    exact ((hM n (le_of_max_le_right hn)).symm.triangle
      (hN n (le_of_max_le_left hn))).mono (add_halves ε).le
  obtain ⟨N,hN⟩ := he 1 one_pos
  obtain ⟨b,hb⟩ := hi N
  have hg' := hb.sub (hN N le_rfl)
  rw [sub_sub_cancel] at hg'
  exact ⟨g,⟨_,hg'⟩,he⟩

theorem XBound.of_convergence (hb : ∀ᶠ n in atTop, XBound a (u n) b)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, XBound a (u n - f) ε) :
    XBound a f b := by
  apply xBound_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn,hn'⟩ := (hb.and (hc ε hε)).exists
  simpa only [sub_sub_cancel] using hn.sub hn'

section Time

variable {s : Set ℝ} {θ : ℕ → History} {η : History}

theorem XCont.of_uniform (hi : ∀ n, XCont a s (θ n))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, XBound a (θ n t - η t) ε) :
    XCont a s η := by
  constructor
  · intro t ht
    obtain ⟨N,hN⟩ := hu 1 one_pos
    obtain ⟨b,hb⟩ := (hi N).1 t ht
    exact ⟨b+1, by simpa only [sub_sub_cancel] using hb.sub (hN N le_rfl t ht)⟩
  intro t ht ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨N,hN⟩ := hu _ hδ
  filter_upwards [self_mem_nhdsWithin, (hi N).2 t ht _ hδ] with r hr hrt
  exact (((hN N le_rfl r hr).symm.triangle hrt).triangle (hN N le_rfl t ht)).mono
    (by linarith)

/-- The same tail bound that works for the Cauchy family works against its
pointwise limit, uniformly over the whole time set. -/
theorem uniform_of_pointwise_X (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
    ∀ t ∈ s, XBound a (θ n t - θ m t) ε)
    (hp : ∀ t ∈ s, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, XBound a (θ n t - η t) ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, XBound a (θ n t - η t) ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  refine ⟨N,fun n hn t ht => ?_⟩
  refine XBound.of_convergence (u := fun m => θ n t - θ m t)
    ((eventually_ge_atTop N).mono fun m hm => hN n hn m hm t ht) ?_
  intro δ hδ
  filter_upwards [eventually_atTop.2 (hp t ht δ hδ)] with m hm
  rw [sub_sub_sub_cancel_left]
  exact hm.symm

theorem xCont_complete (a : ℝ) (s : Set ℝ) {θ : ℕ → History}
    (hi : ∀ n, XCont a s (θ n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ t ∈ s, XBound a (θ n t - θ m t) ε) :
    ∃ η, XCont a s η ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, XBound a (θ n t - η t) ε := by
  have hex (t : ℝ) : ∃ g, t ∈ s → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      XBound a (θ n t - g) ε := by
    by_cases ht : t ∈ s
    · have h (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
          XBound a (θ n t - θ m t) ε := by
        obtain ⟨N,hN⟩ := hc ε hε
        exact ⟨N,fun n hn m hm => hN n hn m hm t ht⟩
      obtain ⟨g,_,hg⟩ := cauchy_complete a (f := fun n => θ n t) (fun n => (hi n).1 t ht) h
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun h' => (ht h').elim⟩
  choose η hη using hex
  have hu := uniform_of_pointwise_X hc hη
  exact ⟨η,XCont.of_uniform hi hu,hu⟩

end Time

end LogEuler.Plane.Rough
