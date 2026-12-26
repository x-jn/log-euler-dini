/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakTime
public import LogEuler.Rough.WeakDynamics
public import LogEuler.Rough.WeakWeight

/-! From the relative energy comparison to equality at every time. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace LogEuler.Plane.Rough.Weak

variable {m : ℝ → ℝ} {p S : ℝ} {f : Field} {g h : Path}

/-- A vanishing relative energy implies equality almost everywhere in
frequency. Finiteness is essential because the integral is totalized. -/
theorem same_of_finite_energy_zero (hm : good m p) {a b : Spec}
    (hi : finite (Q m p) (a - b)) (hz : energy (Q m p) (a - b) = 0) :
    a =ᵐ[volume] b := by
  have h₀ : ∀ᵐ k : Point ∂volume, k ≠ 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (countable_singleton (0 : Point)).ae_notMem _
  have hq : (fun k => Q m p k * ‖(a - b) k‖^2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun k => mul_nonneg (Q_nonneg hm k) (sq_nonneg _))
      hi).mp hz
  filter_upwards [h₀, hq] with k hk he
  have hsq : ‖a k - b k‖^2 = 0 := (mul_eq_zero.mp he).resolve_left (Q_pos hm hk).ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- The production inequality is needed only almost everywhere in time.
The time primitive gives finiteness and zero energy separately at every
time, including the two endpoints. -/
theorem same_of_rate (hm : good m p) (hg : Solution m p S f g) (hh : Solution m p S f h)
    (hi : Integrable (Function.uncurry fun t k =>
      Q m p k * ‖deltaRhs m g h t k‖ * ‖(g-h) t k‖)
      ((volume.restrict (Icc 0 S)).prod volume))
    {L : ℝ → ℝ} (hL : IntegrableOn L (Icc 0 S))
    (hn : ∀ᵐ t ∂volume.restrict (Icc 0 S), 0 ≤ L t)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 S),
      |timeRate (Q m p) (deltaRhs m g h) (g-h) t| ≤ L t * energy (Q m p) ((g-h) t)) :
    ∀ t ∈ Icc 0 S, g t =ᵐ[volume] h t := by
  have hd := delta_dynamics hg hh
  have hr := delta_rhs_measurable hm hg hh
  have hd' := (hg.2.1.delta hh.2.1).1
  have hf := (energy_time hg.1 (Q_measurable hm) (Q_nonneg hm) hd hr hd' hi).1
  have hz := energy_time_zero hg.1 (Q_measurable hm) (Q_nonneg hm) hd hr hd' hi hL hn hb
  exact fun t ht => same_of_finite_energy_zero hm (hf t ht) (hz t ht)

end LogEuler.Plane.Rough.Weak

