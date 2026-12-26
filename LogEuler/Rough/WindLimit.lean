/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Completeness of velocity histories on an arbitrary time set

The spatial functions and their derivatives converge uniformly over
the same set of times. Differentiation of the spatial limit identifies
the derivative even if only the velocity limit was specified beforehand.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace LogEuler.Plane.Rough

section Families

variable {E : Type*} [NormedAddCommGroup E] {s : Set ℝ}
  {F : ℕ → ℝ → Point → E} {v : ℝ → Point → E}

private def bounded_cont (s : Set ℝ) (u : ℝ → Point → E) : Prop :=
  (∀ t ∈ s, Continuous (u t) ∧ ∃ b : ℝ, ∀ x, ‖u t x‖ ≤ b) ∧
    ∀ t ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[s] t, ∀ x, ‖u r x-u t x‖ ≤ ε

private theorem pointwise_limit [CompleteSpace E] (s : Set ℝ)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, ∀ x,
      ‖F n t x-F m t x‖ ≤ ε) :
    ∃ v : ℝ → Point → E, ∀ t ∈ s, ∀ x, Tendsto (fun n => F n t x) atTop (𝓝 (v t x)) := by
  refine ⟨fun t x => limUnder atTop (fun n => F n t x),fun t ht x => ?_⟩
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε/2) (half_pos hε)
  refine ⟨N,fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  exact (hN n hn m hm t ht x).trans_lt (half_lt_self hε)

private theorem uniform_slice
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, ∀ x, ‖F n t x-v t x‖ ≤ ε)
    {t : ℝ} (ht : t ∈ s) : TendstoUniformly (fun n => F n t) (v t) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := hu (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn x
  rw [dist_comm,dist_eq_norm]
  exact (hN n hn t ht x).trans_lt (half_lt_self hε)

private theorem family_limit (h : ∀ n, bounded_cont s (F n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, ∀ x,
      ‖F n t x-F m t x‖ ≤ ε)
    (hv : ∀ t ∈ s, ∀ x, Tendsto (fun n => F n t x) atTop (𝓝 (v t x))) :
    bounded_cont s v ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, ∀ x, ‖F n t x-v t x‖ ≤ ε := by
  have hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, ∀ x, ‖F n t x-v t x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun n hn t ht x => ?_⟩
    refine le_of_tendsto (tendsto_const_nhds.sub (hv t ht x)).norm ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hN n hn m hm t ht x
  refine ⟨⟨fun t ht => ?_,fun t ht ε hε => ?_⟩,hu⟩
  · have hc' := (uniform_slice hu ht).continuous
      (Eventually.frequently (Eventually.of_forall fun n => ((h n).1 t ht).1))
    obtain ⟨N,hN⟩ := hu 1 one_pos
    obtain ⟨b,hb⟩ := ((h N).1 t ht).2
    exact ⟨hc',b+1,fun x => (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add (hb x) (hN N le_rfl t ht x))⟩
  obtain ⟨N,hN⟩ := hu (ε/3) (by positivity)
  filter_upwards [eventually_mem_nhdsWithin,(h N).2 t ht (ε/3) (by positivity)] with r hr hd x
  have hl : ‖v r x-F N r x‖ ≤ ε/3 := by rw [norm_sub_rev]; exact hN N le_rfl r hr x
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F N r x) _).trans ((add_le_add hl
    ((norm_sub_le_norm_sub_add_norm_sub _ (F N t x) _).trans
      (add_le_add (hd x) (hN N le_rfl t ht x)))).trans_eq (by ring))

end Families

theorem bCont_of_pointwise (s : Set ℝ) {u : ℕ → Wind} (h : ∀ n, BCont s (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, ∀ x,
      ‖u n t x-u m t x‖ ≤ ε)
    {v : Wind} (hv : ∀ t ∈ s, ∀ x, Tendsto (fun n => u n t x) atTop (𝓝 (v t x))) :
    BCont s v ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, ∀ x, ‖u n t x-v t x‖ ≤ ε :=
  family_limit (s := s) (F := u) h hc hv

theorem bCont_complete (s : Set ℝ) {u : ℕ → Wind} (h : ∀ n, BCont s (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, ∀ x,
      ‖u n t x-u m t x‖ ≤ ε) :
    ∃ v : Wind, BCont s v ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, ∀ x, ‖u n t x-v t x‖ ≤ ε := by
  obtain ⟨v,hv⟩ := pointwise_limit (F := u) s hc
  exact ⟨v,bCont_of_pointwise s h hc hv⟩

private theorem bounded_value {s : Set ℝ} {v : Wind} (h : OneCont s v) : BCont s v := by
  constructor
  · intro t ht
    obtain ⟨hd,b,hb⟩ := h.1 t ht
    exact ⟨hd.continuous,b,hb.1⟩
  · intro t ht ε hε
    exact (h.2 t ht ε hε).mono (fun _ hr => hr.1)

private theorem bounded_derivative {s : Set ℝ} {v : Wind} (h : OneCont s v) :
    bounded_cont s (fun t => fderiv ℝ (v t)) := by
  constructor
  · intro t ht
    obtain ⟨hd,b,hb⟩ := h.1 t ht
    exact ⟨hd.continuous_fderiv (by simp),b,hb.2⟩
  · intro t ht ε hε
    filter_upwards [eventually_mem_nhdsWithin,h.2 t ht ε hε] with r hr hb x
    have h' := hb.2 x
    rw [fderiv_sub ((h.1 r hr).1.differentiable_one x)
      ((h.1 t ht).1.differentiable_one x)] at h'
    exact h'

private theorem value_cauchy (s : Set ℝ) {u : ℕ → Wind}
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, ∀ x,
      ‖u n t x-u m t x‖ ≤ ε ∧ ‖fderiv ℝ (u n t) x-fderiv ℝ (u m t) x‖ ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, ∀ x,
      ‖u n t x-u m t x‖ ≤ ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  exact ⟨N,fun n hn m hm t ht x => (hN n hn m hm t ht x).1⟩

/-- The specified limit needs only pointwise convergence of the velocity.
Uniform convergence of derivatives identifies its full spatial derivative. -/
theorem oneCont_of_pointwise (s : Set ℝ) {u : ℕ → Wind} (h : ∀ n, OneCont s (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, ∀ x,
      ‖u n t x-u m t x‖ ≤ ε ∧ ‖fderiv ℝ (u n t) x-fderiv ℝ (u m t) x‖ ≤ ε)
    {v : Wind} (hv : ∀ t ∈ s, ∀ x, Tendsto (fun n => u n t x) atTop (𝓝 (v t x))) :
    OneCont s v ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, ∀ x,
        ‖u n t x-v t x‖ ≤ ε ∧ ‖fderiv ℝ (u n t) x-fderiv ℝ (v t) x‖ ≤ ε := by
  let D := fun n t => fderiv ℝ (u n t)
  have hc' : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, ∀ x,
      ‖D n t x - D m t x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun n hn m hm t ht x => (hN n hn m hm t ht x).2⟩
  obtain ⟨d,hd⟩ := pointwise_limit (F := D) s hc'
  obtain ⟨hv',hval⟩ := bCont_of_pointwise s (fun n => bounded_value (h n)) (value_cauchy s hc) hv
  obtain ⟨hd',hder⟩ := family_limit (F := D) (s := s)
    (fun n => bounded_derivative (h n)) hc' hd
  have he (t : ℝ) (ht : t ∈ s) (x : Point) : HasFDerivAt (v t) (d t x) x := by
    exact hasFDerivAt_of_tendstoUniformly (f := fun n => u n t) (uniform_slice hder ht)
      (fun n y => (((h n).1 t ht).1.differentiable_one y).hasFDerivAt) (hv t ht) x
  have hg (t : ℝ) (ht : t ∈ s) : fderiv ℝ (v t) = d t :=
    funext fun x => (he t ht x).fderiv
  refine ⟨⟨fun t ht => ?_,fun t ht ε hε => ?_⟩,fun ε hε => ?_⟩
  · obtain ⟨b,hb⟩ := (hv'.1 t ht).2
    obtain ⟨c,hc⟩ := (hd'.1 t ht).2
    refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨d t,(hd'.1 t ht).1,he t ht⟩,
      max b c,fun x => (hb x).trans (le_max_left _ _),fun x => ?_⟩
    rw [hg t ht]
    exact (hc x).trans (le_max_right _ _)
  · filter_upwards [eventually_mem_nhdsWithin,hv'.2 t ht ε hε,hd'.2 t ht ε hε] with r hr h₁ h₂
    refine ⟨h₁,fun x => ?_⟩
    rw [fderiv_sub (he r hr x).differentiableAt (he t ht x).differentiableAt,hg r hr,hg t ht]
    exact h₂ x
  · obtain ⟨N,hN⟩ := hval ε hε
    obtain ⟨M,hM⟩ := hder ε hε
    refine ⟨max N M,fun n hn t ht x => ⟨hN n (le_of_max_le_left hn) t ht x,?_⟩⟩
    rw [hg t ht]
    exact hM n (le_of_max_le_right hn) t ht x

theorem oneCont_complete (s : Set ℝ) {u : ℕ → Wind} (h : ∀ n, OneCont s (u n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, ∀ x,
      ‖u n t x-u m t x‖ ≤ ε ∧ ‖fderiv ℝ (u n t) x-fderiv ℝ (u m t) x‖ ≤ ε) :
    ∃ v : Wind, OneCont s v ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, ∀ x,
        ‖u n t x-v t x‖ ≤ ε ∧ ‖fderiv ℝ (u n t) x-fderiv ℝ (v t) x‖ ≤ ε := by
  obtain ⟨v,hv⟩ := pointwise_limit (F := u) s (value_cauchy s hc)
  exact ⟨v,oneCont_of_pointwise s h hc hv⟩

end LogEuler.Plane.Rough
