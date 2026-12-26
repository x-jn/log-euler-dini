/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ComposeConst

/-!
# Strong L¹ Cauchy stability under measure-preserving changes of variables

Freeze the fields at one sufficiently late index. For two uniformly close
maps, split in the image of the first map. On a bounded ball the frozen
field has a shared modulus, and off the ball both images lie in the tail.
There is no bound on displacement from the identity and no requirement of
invertibility. We only integrate real norms, so the target need not be
finite dimensional or complete.
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough

variable {ι E : Type*} [NormedAddCommGroup E] {s : Set ι}
  {F : ι → Point → E} {f : ℕ → ι → Point → E} {X : ℕ → ι → Point → Point}

section Pullback

variable {Y Z : Point → Point} {G H J : Point → E}

theorem integrable_comp_mp (hY : MeasurePreserving Y volume volume) (hi : Integrable G) :
    Integrable (G ∘ Y) :=
  (hY.integrable_comp hi.aestronglyMeasurable).mpr hi

theorem integral_comp_mp (hY : MeasurePreserving Y volume volume) {g : Field}
    (hi : Integrable g) : (∫ x, g (Y x)) = ∫ x, g x := by
  have he := integral_map (f := g) hY.measurable.aemeasurable
    (show AEStronglyMeasurable g (Measure.map Y volume) by
      rw [hY.map_eq]
      exact hi.aestronglyMeasurable)
  rw [hY.map_eq] at he
  exact he.symm

theorem l1_comp_mp (hY : MeasurePreserving Y volume volume) (hi : Integrable G)
    (hj : Integrable H) :
    (∫ x, ‖G (Y x) - H (Y x)‖) = ∫ x, ‖G x - H x‖ :=
  integral_comp_mp hY (hi.sub' hj).norm

theorem l1_triangle (hi : Integrable G) (hj : Integrable H) (hk : Integrable J) :
    (∫ x, ‖G x - J x‖) ≤ (∫ x, ‖G x - H x‖) + ∫ x, ‖H x - J x‖ := by
  rw [← integral_add (hi.sub' hj).norm (hj.sub' hk).norm]
  refine integral_mono (hi.sub' hk).norm ((hi.sub' hj).norm.add (hj.sub' hk).norm) (fun x => ?_)
  simpa only [sub_add_sub_cancel] using norm_add_le (G x - H x) (H x - J x)

private theorem separated_bound {R η : ℝ} (hδ : ∀ x, ‖Y x - Z x‖ ≤ 1)
    (hl : ∀ x : Point, ‖Y x‖ ≤ R+2 → ‖Z x‖ ≤ R+2 → ‖G (Y x) - G (Z x)‖ ≤ η)
    (x : Point) :
    ‖G (Y x) - G (Z x)‖ ≤
      (Metric.closedBall (0:Point) (R+1)).indicator (fun _ => η) (Y x) +
      ({z : Point | R < ‖z‖}).indicator (fun z => ‖G z‖) (Y x) +
      ({z : Point | R < ‖z‖}).indicator (fun z => ‖G z‖) (Z x) := by
  by_cases hx : Y x ∈ Metric.closedBall (0:Point) (R+1)
  · rw [indicator_of_mem hx]
    have hy : ‖Y x‖ ≤ R+1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hz : ‖Z x‖ ≤ R+2 := by
      have h := norm_sub_norm_le (Z x) (Y x)
      rw [norm_sub_rev] at h
      linarith [hδ x]
    refine (hl x (by linarith) hz).trans ?_
    exact (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => norm_nonneg _) _)).trans
      (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => norm_nonneg _) _))
  · rw [indicator_of_notMem hx, zero_add]
    have hy : R+1 < ‖Y x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hz : R < ‖Z x‖ := by linarith [norm_sub_norm_le (Y x) (Z x), hδ x]
    rw [indicator_of_mem (show Y x ∈ {z : Point | R < ‖z‖} from by
      change R < ‖Y x‖; linarith), indicator_of_mem (show Z x ∈ {z : Point | R < ‖z‖} from hz)]
    exact norm_sub_le _ _

end Pullback

/-- A radius controlling one frozen slice family at the required accuracy
suffices. The smallness threshold is independent of both maps and of time. -/
theorem LocalUniformOn.comp_bound (hl : LocalUniformOn s F) (hi : ∀ t ∈ s, Integrable (F t))
    (ε : ℝ) (hε : 0 < ε) {R : ℝ} (hR : 0 < R)
    (ht : ∀ t ∈ s, (∫ x in {x : Point | R < ‖x‖}, ‖F t x‖) ≤ ε/3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s, ∀ Y Z : Point → Point,
      MeasurePreserving Y volume volume → MeasurePreserving Z volume volume →
      (∀ x, ‖Y x - Z x‖ ≤ δ) → (∫ x, ‖F t (Y x) - F t (Z x)‖) ≤ ε := by
  let B := Metric.closedBall (0:Point) (R+1)
  let A := {z : Point | R < ‖z‖}
  have hB : MeasurableSet B := measurableSet_closedBall
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_norm.measurable
  have hv : 0 ≤ volume.real B := measureReal_nonneg
  let η := (ε/3) / (1+volume.real B)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hd⟩ := hl (R+2) (by positivity) η hη
  refine ⟨min 1 δ, lt_min one_pos hδ, fun t hts Y Z hY hZ hYZ => ?_⟩
  let G := B.indicator (fun _ => η)
  let H := A.indicator (fun z => ‖F t z‖)
  have hG : Integrable G := (integrableOn_const (C := η)
    (isCompact_closedBall (0:Point) (R+1)).measure_ne_top).integrable_indicator hB
  have hH : Integrable H := (hi t hts).norm.indicator hA
  have hb : (∫ x, G x) ≤ ε/3 := by
    unfold G
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hη.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have ha : (∫ x, H x) ≤ ε/3 := by
    unfold H
    rw [integral_indicator hA]
    exact ht t hts
  have h₁ := integrable_comp_mp hY hG
  have h₂ := integrable_comp_mp hY hH
  have h₃ := integrable_comp_mp hZ hH
  have hi' := ((integrable_comp_mp hY (hi t hts)).sub' (integrable_comp_mp hZ (hi t hts))).norm
  refine (integral_mono hi' ((h₁.add h₂).add h₃)
    (separated_bound (R := R) (η := η) (G := F t)
      (fun x => (hYZ x).trans (min_le_left _ _))
      (fun x hy hz => hd t hts _ _ hy hz ((hYZ x).trans (min_le_right _ _))))).trans ?_
  change (∫ x, (G ∘ Y + H ∘ Y + H ∘ Z) x) ≤ ε
  rw [integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂]
  simp only [Function.comp_apply, integral_comp_mp hY hG, integral_comp_mp hY hH,
    integral_comp_mp hZ hH]
  linarith

/-- Cofinal good indices suffice. At each accuracy a single good index
and one finite-radius tail bound at that accuracy are enough. -/
theorem UniL1Cauchy.comp_preserving_cofinal (hf : UniL1Cauchy s f)
    (hi : ∀ n t, t ∈ s → Integrable (f n t))
    (hg : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ j ≥ N, LocalUniformOn s (f j) ∧
      ∃ R : ℝ, 0 < R ∧ ∀ t ∈ s, (∫ x in {x : Point | R < ‖x‖}, ‖f j t x‖) ≤ ε)
    (hx : ∀ n t, t ∈ s → MeasurePreserving (X n t) volume volume)
    (hm : UniMapCauchy s X) :
    UniL1Cauchy s (fun n t => f n t ∘ X n t) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hf (ε/3) (by positivity)
  obtain ⟨j,hj,hl,R,hR,ht⟩ := hg N ((ε/3)/3) (by positivity)
  obtain ⟨δ,hδ,hd⟩ := hl.comp_bound (hi j) (ε/3) (by positivity) hR ht
  obtain ⟨M,hM⟩ := hm δ hδ
  refine ⟨max N M, fun n hn m hmn t hts => ?_⟩
  have hi' (k l : ℕ) : Integrable (f k t ∘ X l t) :=
    integrable_comp_mp (hx l t hts) (hi k t hts)
  refine (l1_triangle (hi' n n) (hi' j n) (hi' m m)).trans ?_
  refine (add_le_add le_rfl (l1_triangle (hi' j n) (hi' j m) (hi' m m))).trans ?_
  simp only [Function.comp_apply]
  rw [l1_comp_mp (hx n t hts) (hi n t hts) (hi j t hts),
    l1_comp_mp (hx m t hts) (hi j t hts) (hi m t hts)]
  have h₁ := hN n (le_of_max_le_left hn) j hj t hts
  have h₂ := hd t hts _ _ (hx n t hts) (hx m t hts)
    (hM n (le_of_max_le_right hn) m (le_of_max_le_right hmn) t hts)
  have h₃ := hN j hj m (le_of_max_le_left hmn) t hts
  exact (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by ring)

theorem UniL1Cauchy.comp_preserving_frequently (hf : UniL1Cauchy s f)
    (hi : ∀ n t, t ∈ s → Integrable (f n t))
    (hg : ∃ᶠ n in atTop, LocalUniformOn s (f n) ∧ TightL1On s (f n))
    (hx : ∀ n t, t ∈ s → MeasurePreserving (X n t) volume volume)
    (hm : UniMapCauchy s X) :
    UniL1Cauchy s (fun n t => f n t ∘ X n t) := by
  refine hf.comp_preserving_cofinal hi ?_ hx hm
  intro N ε hε
  obtain ⟨j,⟨hl,ht⟩,hj⟩ := (hg.and_eventually (eventually_ge_atTop N)).exists
  exact ⟨j,hj,hl,ht ε hε⟩

theorem UniL1Cauchy.comp_preserving_eventually (hf : UniL1Cauchy s f)
    (hi : ∀ n t, t ∈ s → Integrable (f n t))
    (hl : ∀ n, LocalUniformOn s (f n))
    (ht : ∀ᶠ n in atTop, TightL1On s (f n))
    (hx : ∀ n t, t ∈ s → MeasurePreserving (X n t) volume volume)
    (hm : UniMapCauchy s X) :
    UniL1Cauchy s (fun n t => f n t ∘ X n t) :=
  hf.comp_preserving_frequently hi (ht.mono fun n hn => ⟨hl n,hn⟩).frequently hx hm

/-- Strong pullback stability under uniformly Cauchy, measure-preserving maps.
No displacement or inverse bound is used. -/
theorem UniL1Cauchy.comp_preserving (hf : UniL1Cauchy s f)
    (hi : ∀ n t, t ∈ s → Integrable (f n t))
    (hl : ∀ n, LocalUniformOn s (f n))
    (ht : ∀ n, TightL1On s (f n))
    (hx : ∀ n t, t ∈ s → MeasurePreserving (X n t) volume volume)
    (hm : UniMapCauchy s X) :
    UniL1Cauchy s (fun n t => f n t ∘ X n t) :=
  hf.comp_preserving_eventually hi hl (Eventually.of_forall ht) hx hm

end LogEuler.Plane.Rough
