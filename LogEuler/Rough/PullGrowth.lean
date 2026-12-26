/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.EnvelopeIntegral

/-! Uniform-in-time L¹ comparison. Gronwall is applied to each label
before integration, with the total error on the slab as a majorant.
The spatial L¹ norms need not be known to depend continuously on time. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Real

variable {Y R : History} {K b c T t : ℝ}

private theorem time_line {F : History}
    (h : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ)) (x : Point) :
    ContinuousOn (fun s => F s x) (Icc 0 T) :=
  h.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,mem_univ _⟩)

private theorem one_label (ht : t ∈ Icc 0 T) (hK : 0 ≤ K)
    (hc : ContinuousOn (Function.uncurry Y) (Icc 0 T ×ˢ univ))
    (hn : ∀ s x, 0 ≤ Y s x)
    (hr : ContinuousOn (Function.uncurry R) (Icc 0 T ×ˢ univ))
    (hp : ∀ s x, 0 ≤ R s x)
    (h : ∀ s ∈ Icc 0 T, ∀ x, Y s x ≤ Y 0 x + ∫ r in (0:ℝ)..s, K*Y r x + R r x)
    (x : Point) :
    Y t x ≤ exp (K*T) * (Y 0 x + ∫ r in (0:ℝ)..T, R r x) := by
  have hT := ht.1.trans ht.2
  have hpos := intervalIntegral.integral_nonneg_of_forall (μ := volume) hT (fun r => hp r x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) (add_nonneg (hn 0 x) hpos))
  refine integral_gronwall (time_line hc x) hK ?_ ht
  intro s hs
  have h₁ : ContinuousOn (fun r => K * Y r x) (Icc 0 s) := ((continuousOn_const (c := K)).mul (time_line hc x)).mono
    (Icc_subset_Icc_right hs.2)
  have h₂ := (time_line hr x).mono (Icc_subset_Icc_right hs.2)
  refine (h s hs x).trans ?_
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable_of_Icc hs.1)
    (h₂.intervalIntegrable_of_Icc hs.1), add_comm (∫ r in (0:ℝ)..s, K * Y r x), ← add_assoc]
  exact add_le_add (add_le_add le_rfl (intervalIntegral.integral_mono_interval le_rfl hs.1
    hs.2 (Eventually.of_forall fun _ => hp _ x)
    ((time_line hr x).intervalIntegrable_of_Icc hT))) le_rfl

/-- A spatially integrated estimate for continuous nonnegative scalar
errors with a common stretching rate and a uniform L¹ source bound. -/
theorem label_gronwall (ht : t ∈ Icc 0 T) (hK : 0 ≤ K)
    (hc : ContinuousOn (Function.uncurry Y) (Icc 0 T ×ˢ univ))
    (hn : ∀ s x, 0 ≤ Y s x)
    (h₀ : Integrable (Y 0) ∧ (∫ x, Y 0 x) ≤ b)
    (hr : ContinuousOn (Function.uncurry R) (Icc 0 T ×ˢ univ))
    (hp : ∀ s x, 0 ≤ R s x)
    (hi : ∀ s ∈ Icc 0 T, Integrable (R s) ∧ (∫ x, R s x) ≤ c)
    (h : ∀ s ∈ Icc 0 T, ∀ x, Y s x ≤ Y 0 x + ∫ r in (0:ℝ)..s, K*Y r x + R r x) :
    Integrable (Y t) ∧ (∫ x, Y t x) ≤ exp (K*T) * (b + T*c) := by
  have hT := ht.1.trans ht.2
  obtain ⟨hI,hB⟩ := slab_fubini (B := fun _ => c) ⟨hT,le_rfl⟩ hr (fun s _ x => hp s x)
    (fun s hs => (hi s hs).1) continuousOn_const (fun s hs => (hi s hs).2)
  have hY : Continuous (Y t) :=
    hc.comp_continuous (f := fun x => (t,x)) (by fun_prop) (fun _ => ⟨ht,mem_univ _⟩)
  have him := (h₀.1.add hI).const_mul (exp (K*T))
  have hb := one_label ht hK hc hn hr hp h
  have hy : Integrable (Y t) := by
    refine him.mono' hY.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hn t x)]
    exact hb x
  refine ⟨hy,(integral_mono hy him hb).trans ?_⟩
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hB
  simp only [Pi.add_apply, integral_const_mul, integral_add h₀.1 hI]
  exact mul_le_mul_of_nonneg_left (add_le_add h₀.2 hB) (exp_pos _).le

end LogEuler.Plane.Rough
