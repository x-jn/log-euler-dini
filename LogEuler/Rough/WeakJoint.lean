/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakLow
public import LogEuler.Rough.WeakEquation
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute integrability of the relative work on the time-frequency cylinder. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

variable {m : ℝ → ℝ} {p S : ℝ} {f : Field} {g h : Path}

/-- At the Euler endpoint this is uniform on one full-measure set of times. -/
theorem Class.joint_endpoint (hg : Class p S g) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᵐ t ∂volume.restrict (Icc 0 S), p = 0 → ∀ k, ‖g t k‖ ≤ b := by
  by_cases hp : p = 0
  · obtain ⟨B,hB⟩ := hg.2.2.2 hp
    exact ⟨|B|, abs_nonneg _, hB.mono fun _ ht _ k => (ht k).trans (le_abs_self _)⟩
  exact ⟨0, le_rfl, ae_of_all _ fun _ h' => False.elim (hp h')⟩

private theorem joint_scale {A C b x z v L : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hV : v ≤ C * (1 + z)) (hL : 1 + z ≤ L) (hX : x + b ≤ L) :
    A * (z + v) * (x + b) * x ≤ A * (1 + C) * L^3 := by
  have hL' : 0 ≤ L := (by positivity : 0 ≤ 1 + z).trans hL
  have hx' : x ≤ L := (le_add_of_nonneg_right hb).trans hX
  have hZ : z + v ≤ (1 + C) * L := by
    rw [add_mul, one_mul]
    exact add_le_add ((le_add_of_nonneg_left zero_le_one).trans hL)
      (hV.trans (mul_le_mul_of_nonneg_left hL hC))
  calc
    _ ≤ A * ((1 + C) * L) * L * L := by gcongr
    _ = _ := by ring

/-- The low-frequency estimate supplies a single constant for almost all rows.
The two uncorrected transport blocks are estimated separately before subtraction. -/
private theorem joint_rows (hm : good m p) (hg : Solution m p S f g)
    (hh : Solution m p S f h) :
    ∃ A B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 S),
      Integrable (Pairing.work m p (g t) (h t) ((g-h) t)) ∧
      (∫ k, ‖Pairing.work m p (g t) (h t) ((g-h) t) k‖) ≤
        A * (B + size (g t) + size (h t) + size ((g-h) t))^3 := by
  obtain ⟨b,hb,hb'⟩ := hg.2.1.joint_endpoint
  obtain ⟨e,he,he'⟩ := hh.2.1.joint_endpoint
  obtain ⟨C,hC,hc⟩ := low_difference hm hg hh
  obtain ⟨A,hA,ha⟩ := Pairing.bound hm
  refine ⟨fac * (A * (1 + C) + A * (1 + C)), 1 + b + e, ?_⟩
  filter_upwards [hb', he', hc, hg.2.1.2.1, hh.2.1.2.1, (hg.2.1.delta hh.2.1).2.1]
    with t hbt het hct hgt hht hdt
  obtain ⟨hi,hi'⟩ := ha (Or.inl rfl) hdt.1 hgt.1 hgt.1 hct.2.1 hb hbt
  obtain ⟨hj,hj'⟩ := ha (Or.inl rfl) hdt.1 hht.1 hht.1 hct.2.1 he het
  obtain ⟨hw,hw'⟩ := Pairing.work_integrable (m := m) (p := p)
    (g := g t) (h := h t) (d := (g-h) t) hi hj
  have hf : 0 ≤ fac := by unfold fac; positivity
  have hx := Low.size_nn (g t)
  have hy := Low.size_nn (h t)
  have hz := Low.size_nn ((g-h) t)
  have hL : 1 + size ((g-h) t) ≤ 1 + b + e + size (g t) + size (h t) + size ((g-h) t) :=
    by linarith only [hb,he,hx,hy]
  refine ⟨hw, hw'.trans ?_⟩
  rw [mul_assoc fac, add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (hi'.trans ?_) (hj'.trans ?_)) hf
  · exact joint_scale hA.le hC hb hx hz hct.2.2 hL (by linarith only [he,hy,hz])
  · exact joint_scale hA.le hC he hy hz hct.2.2 hL (by linarith only [hb,hx,hz])

/-- Fourier work is integrable before taking its real part or using cancellation. -/
theorem joint_work (hm : good m p) (hg : Solution m p S f g) (hh : Solution m p S f h) :
    Integrable (Function.uncurry fun t k => Q m p k * ‖deltaRhs m g h t k‖ * ‖(g-h) t k‖)
      ((volume.restrict (Icc 0 S)).prod volume) := by
  let W := Function.uncurry fun t => Pairing.work m p (g t) (h t) ((g-h) t)
  have hW : AEStronglyMeasurable W ((volume.restrict (Icc 0 S)).prod volume) := by
    have hμ : (volume.restrict (Icc 0 S)).prod (volume : Measure Point) =
        ((volume : Measure ℝ).prod volume).restrict (Icc 0 S ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμ]
    have hq := Complex.measurable_ofReal.comp ((Q_measurable hm).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × Point → Point)))
    have hr := delta_rhs_measurable hm hg hh
    have hd := (hg.2.1.delta hh.2.1).1
    apply ((hq.mul hr).mul (Complex.continuous_conj.measurable.comp hd)).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
    simp only [Pi.mul_apply, Function.comp_apply, Function.uncurry, indicator_of_mem hz.1,
      W, Pairing.work, deltaRhs, Pi.sub_apply]
  obtain ⟨A,B,hr⟩ := joint_rows hm hg hh
  have hi : Integrable W ((volume.restrict (Icc 0 S)).prod volume) := by
    refine (integrable_prod_iff hW).mpr ⟨hr.mono fun _ h => h.1, ?_⟩
    refine ((hg.2.1.delta_cubic hh.2.1 B).integrable.const_mul A).mono'
      hW.norm.integral_prod_right' ?_
    filter_upwards [hr] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact ht.2
  convert hi.norm using 1
  funext ⟨t,k⟩
  exact (Pairing.work_norm hm (g t) (h t) ((g-h) t) k).symm

end LogEuler.Plane.Rough.Weak
