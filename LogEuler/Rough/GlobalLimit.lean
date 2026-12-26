/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Completion
public import LogEuler.Rough.WindLimit
public import LogEuler.Rough.TransportLimit
public import LogEuler.Rough.Velocity
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Limits of solutions on a slab and on all positive times

The starting solutions may already be rough. The difference estimate for
the exact Fourier operator supplies convergence of the velocities from
convergence of the scalars. Each finite interval identifies the same
spatial limits at every time it contains.
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough

variable {a T : ℝ} {m : ℝ → ℝ} {f : Field} {g : ℕ → Field}
  {θ : ℕ → History} {u : ℕ → Wind} {H : History} {V : Wind}

/-- The norm bound follows from compactness of the time set. Spatial
compactness is not assumed. -/
theorem XCont.compact_xbound {s : Set ℝ} (h : XCont a s H) (hs : IsCompact s) :
    ∃ b : ℝ, ∀ t ∈ s, XBound a (H t) b := by
  refine hs.induction_on (p := fun w => ∃ b : ℝ, ∀ t ∈ w, XBound a (H t) b)
    ⟨0,by simp⟩ ?_ ?_ ?_
  · rintro w z hw ⟨b,hb⟩
    exact ⟨b,fun t ht => hb t (hw ht)⟩
  · rintro w z ⟨b,hb⟩ ⟨c,hc⟩
    refine ⟨max b c,fun t ht => ?_⟩
    rcases ht with ht | ht
    · exact (hb t ht).mono (le_max_left _ _)
    · exact (hc t ht).mono (le_max_right _ _)
  · intro t ht
    obtain ⟨b,hb⟩ := h.1 t ht
    refine ⟨{r | XBound a (H r-H t) 1},h.2 t ht 1 one_pos,1+b,fun r hr => ?_⟩
    simpa only [sub_add_cancel] using (show XBound a (H r-H t) 1 from hr).add hb

/-- Only times where convergence is proved will be used. Fixing a single
formula for the limit makes it independent of the endpoint of the slab. -/
private def at_time {E : Type*} [NormedAddCommGroup E]
    (F : ℕ → ℝ → Point → E) : ℝ → Point → E :=
  fun t x => limUnder atTop (fun n => F n t x)

private theorem limit_eval {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → ℝ → Point → E} {w : Point → E} {t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, ‖F n t x-w x‖ ≤ ε) (x : Point) :
    Tendsto (fun n => F n t x) atTop (𝓝 (w x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [dist_eq_norm]
  exact (hN n hn x).trans_lt (half_lt_self hε)

private theorem at_time_eq {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → ℝ → Point → E} {w : Point → E} {t : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, ‖F n t x-w x‖ ≤ ε) :
    at_time F t = w := by
  funext x
  have hv := limit_eval (F := F) (t := t) h x
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_,hv⟩) hv

private theorem scalar_pass {s : Set ℝ} (h : ∀ n, XCont a s (θ n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ s,
      XBound a (θ n t-θ j t) ε) :
    XCont a s (at_time θ) ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s,
      XBound a (θ n t-at_time θ t) ε := by
  obtain ⟨η,_,hη⟩ := xCont_complete a s h hc
  have he (t : ℝ) (ht : t ∈ s) : at_time θ t = η t := by
    apply at_time_eq
    intro ε hε
    obtain ⟨N,hN⟩ := hη ε hε
    exact ⟨N,fun n hn => (hN n hn t ht).2.1.1⟩
  have hh : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s,
      XBound a (θ n t-at_time θ t) ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hη ε hε
    refine ⟨N,fun n hn t ht => ?_⟩
    rw [he t ht]
    exact hN n hn t ht
  exact ⟨XCont.of_uniform h hh,hh⟩

/-- Closedness of the exact velocity law in X, including when none of the
input scalars is smooth. The estimate for differences identifies the limit. -/
private theorem velocity_pass {s : Set ℝ}
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hv : ∀ n, ∀ t ∈ s, Velocity m (θ n t) (u n t))
    (hH : XCont a s H) (hθ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s,
      XBound a (θ n t-H t) ε) :
    (∀ t ∈ s, Velocity m (H t) (at_time u t)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s, ZeroBound (u n t-at_time u t) ε := by
  obtain ⟨C,hC,hvel⟩ := velocity_bound_of hm
  have hclose (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ s,
      ∀ w, Velocity m (H t) w → ZeroBound (u n t-w) ε := by
    obtain ⟨N,hN⟩ := hθ (ε/C) (div_pos hε hC)
    refine ⟨N,fun n hn t ht w hw => ?_⟩
    have hb := (hvel (hN n hn t ht) ((hv n t ht).sub hw)).2
    rwa [mul_div_cancel₀ _ hC.ne'] at hb
  have hw (t : ℝ) (ht : t ∈ s) : Velocity m (H t) (at_time u t) := by
    obtain ⟨w,hv',_⟩ := (hH.1 t ht).velocity hm
    have he : at_time u t = w := by
      apply at_time_eq
      intro ε hε
      obtain ⟨N,hN⟩ := hclose ε hε
      exact ⟨N,fun n hn => hN n hn t ht w hv'⟩
    exact he.symm ▸ hv'
  refine ⟨hw,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := hclose ε hε
  exact ⟨N,fun n hn t ht => hN n hn t ht _ (hw t ht)⟩

private theorem pass_transport (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hg : ∀ n, Solves m a (g n) T (θ n) (u n))
    (hH : XCont a (Icc 0 T) H)
    (hv : ∀ t ∈ Icc 0 T, Velocity m (H t) (V t))
    (hθ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-H t) ε)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      ZeroBound (u n t-V t) ε) :
    Transport T H V := by
  obtain ⟨B,hB⟩ := hH.compact_xbound isCompact_Icc
  obtain ⟨C,_,hc⟩ := velocity_bound_of hm
  have hU (t : ℝ) (ht : t ∈ Icc 0 T) := hc (hB t ht) (hv t ht)
  refine transport_limit (B := max B (C*B)) (fun n => (hg n).2.2.2.2.2) ?_
    (fun t ht => ⟨(hB t ht).1,(hU t ht).1⟩) ?_ ?_ ?_
  · intro n t ht
    obtain ⟨_,hs⟩ := (hg n).2.2.1.1 t ht
    exact hs.1
  · intro t ht x
    exact ⟨((hB t ht).2.1.1 x).trans (le_max_left _ _),
      ((hU t ht).2 x).trans (le_max_right _ _)⟩
  · intro ε hε
    obtain ⟨N,hN⟩ := hθ ε hε
    exact (eventually_ge_atTop N).mono (fun n hn t ht => (hN n hn t ht).2.1.1)
  · intro ε hε
    exact eventually_atTop.mpr (hu ε hε)

private theorem canonical_slab
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hg : ∀ n, Solves m a (g n) T (θ n) (u n))
    (hf : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-θ j t) ε) :
    Solves m a f T (at_time θ) (at_time u) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-at_time θ t) ε ∧ ZeroBound (u n t-at_time u t) ε := by
  obtain ⟨hH,hθ⟩ := scalar_pass (fun n => (hg n).2.2.1) hc
  obtain ⟨hv,hu⟩ := velocity_pass hm (fun n => (hg n).2.2.2.2.1) hH hθ
  have h0 : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr (hg 0).1.le
  have hi : at_time θ 0 = f := by
    funext x
    have hlim : Tendsto (fun n => θ n 0 x) atTop (𝓝 (at_time θ 0 x)) := by
      refine limit_eval (F := θ) (t := 0) ?_ x
      intro ε hε
      obtain ⟨N,hN⟩ := hθ ε hε
      exact ⟨N,fun n hn => (hN n hn 0 h0).2.1.1⟩
    exact tendsto_nhds_unique hlim ((hf x).congr' (Eventually.of_forall fun n =>
      (congrFun (hg n).2.1 x).symm))
  refine ⟨⟨(hg 0).1,hi,hH,hH.bcont hm hv,hv,pass_transport hm hg hH hv hθ hu⟩,
    fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := hθ ε hε
  obtain ⟨M,hM⟩ := hu ε hε
  exact ⟨max N M,fun n hn t ht => ⟨hN n (le_of_max_le_left hn) t ht,
    hM n (le_of_max_le_right hn) t ht⟩⟩

/-- A Cauchy assumption on the scalar alone suffices on a closed time slab. -/
theorem slab_limit_X
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hg : ∀ n, Solves m a (g n) T (θ n) (u n))
    (hf : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-θ j t) ε) :
    ∃ H V, Solves m a f T H V ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-H t) ε ∧ ZeroBound (u n t-V t) ε :=
  ⟨at_time θ,at_time u,canonical_slab hm hg hf hc⟩

/-- Slab version for simultaneous Cauchy control of the scalar and velocity. -/
theorem slab_limit
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hg : ∀ n, Solves m a (g n) T (θ n) (u n))
    (hf : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-θ j t) ε ∧ ZeroBound (u n t-u j t) ε) :
    ∃ H V, Solves m a f T H V ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-H t) ε ∧ ZeroBound (u n t-V t) ε := by
  apply slab_limit_X hm hg hf
  intro ε hε
  obtain ⟨N,hN⟩ := hc ε hε
  exact ⟨N,fun n hn j hj t ht => (hN n hn j hj t ht).1⟩

private theorem canonical_one
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hg : ∀ n, Solves m a (g n) T (θ n) (u n) ∧ OneCont (Icc 0 T) (u n))
    (hf : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-θ j t) ε ∧ OneBound (u n t-u j t) ε) :
    Solves m a f T (at_time θ) (at_time u) ∧ OneCont (Icc 0 T) (at_time u) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-at_time θ t) ε ∧ OneBound (u n t-at_time u t) ε := by
  have hθ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-θ j t) ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun n hn j hj t ht => (hN n hn j hj t ht).1⟩
  obtain ⟨hlim,hclose⟩ := canonical_slab hm (fun n => (hg n).1) hf hθ
  have hd (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :=
    ((hg n).2.1 t ht).1.differentiable_one
  have hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T, ∀ x,
      ‖u n t x-u j t x‖ ≤ ε ∧ ‖fderiv ℝ (u n t) x-fderiv ℝ (u j t) x‖ ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    refine ⟨N,fun n hn j hj t ht x => ?_⟩
    have hb := (hN n hn j hj t ht).2
    rw [← fderiv_sub (hd n t ht x) (hd j t ht x)]
    exact ⟨hb.1 x,hb.2 x⟩
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) (x : Point) :
      Tendsto (fun n => u n t x) atTop (𝓝 (at_time u t x)) := by
    refine limit_eval (F := u) (t := t) ?_ x
    intro ε hε
    obtain ⟨N,hN⟩ := hclose ε hε
    exact ⟨N,fun n hn => (hN n hn t ht).2⟩
  obtain ⟨hV,hU⟩ := oneCont_of_pointwise (Icc 0 T) (fun n => (hg n).2) hu hv
  refine ⟨hlim,hV,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := hclose ε hε
  obtain ⟨M,hM⟩ := hU ε hε
  refine ⟨max N M,fun n hn t ht => ?_⟩
  obtain ⟨hθ',hu'⟩ := hN n (le_of_max_le_left hn) t ht
  refine ⟨hθ',hu',fun x => ?_⟩
  rw [fderiv_sub (hd n t ht x) ((hV.1 t ht).1.differentiable_one x)]
  exact (hM n (le_of_max_le_right hn) t ht x).2

/-- On each bounded time interval the Cauchy estimates give convergence
in the full scalar topology and bounded spatial C¹ topology. The solution
is a single pair of histories on every such interval. -/
theorem global_limit
    (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p))
    (hg : ∀ n, Global m a (g n) (θ n) (u n))
    (hf : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hc : ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ j ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-θ j t) ε ∧ OneBound (u n t-u j t) ε) :
    ∃ H V, Global m a f H V ∧ ∀ T : ℝ, 0 < T →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (θ n t-H t) ε ∧ OneBound (u n t-V t) ε := by
  have hs (T : ℝ) (hT : 0 < T) :=
    canonical_one hm (fun n => hg n T hT) hf (hc T hT)
  exact ⟨at_time θ,at_time u,fun T hT => ⟨(hs T hT).1,(hs T hT).2.1⟩,
    fun T hT => (hs T hT).2.2⟩

end LogEuler.Plane.Rough
