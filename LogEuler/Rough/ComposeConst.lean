/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ComposeBasic

/-! Uniform-in-time criteria for spatial composition in L¹.
The index set may be an arbitrary time slab or a family of parameters. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough

variable {ι E : Type*} [NormedAddCommGroup E] {s : Set ι}
  {F : ι → Point → E} {f : ℕ → ι → Point → E} {X : ℕ → ι → Point → Point}

theorem LocalUniformOn.const {G : Point → E} (h : Continuous G) :
    LocalUniformOn s (fun _ => G) := by
  intro R _ ε hε
  have hu := (isCompact_closedBall (0:Point) R).uniformContinuousOn_of_continuous h.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ/2, half_pos hδ, fun _ _ x y hx hy hxy => ?_⟩
  rw [← dist_eq_norm]
  exact (hd x (by simpa [Metric.mem_closedBall] using hx)
    y (by simpa [Metric.mem_closedBall] using hy)
    (by rw [dist_eq_norm]; exact hxy.trans_lt (half_lt_self hδ))).le

theorem LocalUniformOn.of_continuousOn [PseudoMetricSpace ι] (hs : IsCompact s)
    (h : ContinuousOn (Function.uncurry F) (s ×ˢ univ)) : LocalUniformOn s F := by
  intro R _ ε hε
  have hu := (hs.prod (isCompact_closedBall (0:Point) R)).uniformContinuousOn_of_continuous
    (h.mono (by exact fun _ hx => ⟨hx.1, mem_univ _⟩))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ/2, half_pos hδ, fun t ht x y hx hy hxy => ?_⟩
  rw [← dist_eq_norm]
  exact (hd (t,x) ⟨ht, by simpa [Metric.mem_closedBall] using hx⟩
    (t,y) ⟨ht, by simpa [Metric.mem_closedBall] using hy⟩
    (by simpa [Prod.dist_eq, dist_eq_norm] using hxy.trans_lt (half_lt_self hδ))).le

theorem TightL1On.const {G : Point → E} (hi : Integrable G) :
    TightL1On s (fun _ => G) := by
  let A (n : ℕ) := {x : Point | (n:ℝ) < ‖x‖}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have ht : Tendsto (fun n => ∫ x, (A n).indicator (fun x => ‖G x‖) x) atTop
      (𝓝 (∫ _ : Point, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖G x‖)
      (fun n => (hi.norm.indicator (hm n)).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ A n <;> simp [hx]
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
      exact (indicator_of_notMem (show x ∉ A n from not_lt.mpr hn) _).symm
  rw [integral_zero] at ht
  intro ε hε
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hε))).exists
  rw [integral_indicator (hm n)] at he
  exact ⟨n, by exact_mod_cast hn, fun _ _ => he.le⟩

end LogEuler.Plane.Rough
