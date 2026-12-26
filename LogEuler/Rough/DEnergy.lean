/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Norm
public import LogEuler.Rough.DEnergyTail
public import LogEuler.Rough.SpectralCount
public import LogEuler.Zoom.FrequencyEnergy
import LogEuler.Strip

/-! Dyadic frequency tails and the Dini bound for the weighted gradient energy. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {f : Field} {b A C : ℝ}

namespace Dini

private theorem partial_bound (hf : Rapid f) (hb : ModBound 0 f b) (ha : SobBound f A)
    (N : ℕ) :
    (∫ k, base f k + ∑ j ∈ Finset.range N, tail f j k) ≤ 5 * (2*π)^2 * b * A := by
  have hA : 0 ≤ A :=
    (integral_nonneg fun _ => norm_nonneg _).trans (ha 0 (by norm_num)).2
  have he : parts 0 f = Zoom.osc f := funext fun j => by simp [parts, wt]
  have hs := hb.2
  rw [he] at hs
  have hm : (∑ j ∈ Finset.range N, Zoom.osc f j) ≤ b :=
    (hs.1.sum_le_tsum _ (fun i _ => Zoom.osc_nonneg f i)).trans hs.2
  have hi (j : ℕ) (_ : j ∈ Finset.range N) := tail_integrable hf j
  rw [integral_add (base_integrable hf) (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  refine (add_le_add (show (∫ k, base f k) ≤ (2*π)^2 * b * A from sob_energy_diag hf hb.1 ha)
    (Finset.sum_le_sum fun j _ => tail_bound hf hb.1 ha j)).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg (2*π))) hA]

private def density (m : ℝ → ℝ) (f : Field) (k : Point) : ℝ :=
  sq k * (m (√(sq k)))^2 * sq (transform f k)

/-- A finite dyadic counting inequality at every cutoff is enough. The
absolute convergence is supplied separately, before removing the cutoff. -/
theorem energy_of_count (hm : SymbolBound m) (hC : 0 ≤ C)
    (hc : ∀ k : Point, ∀ N : ℕ, ‖k‖ ≤ (2 : ℝ)^N →
      (m (√(sq k)))^2 ≤ C * (1 + ∑ j ∈ Finset.range N,
        if 2 * (2 : ℝ)^j ≤ ‖k‖ then (1 : ℝ) else 0))
    (hf : Rapid f) (hb : ModBound 0 f b) (ha : SobBound f A) :
    Zoom.gradEnergy m f ≤ 5 * C * (2*π)^2 * b * A := by
  let S := fun N : ℕ => {k : Point | ‖k‖ ≤ (2:ℝ)^N}
  have hs (N : ℕ) : MeasurableSet (S N) :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hmono : Monotone S :=
    fun _ _ h k hk => (show ‖k‖ ≤ _ from hk).trans (pow_le_pow_right₀ (by norm_num) h)
  have hu : (⋃ N, S N) = univ := by
    apply eq_univ_of_forall
    intro k
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖k‖ (by norm_num : (1:ℝ) < 2)
    exact mem_iUnion.mpr ⟨N, hN.le⟩
  have hi : Integrable (density m f) := Zoom.gradFinite_symbol hm hf
  have ht := tendsto_setIntegral_of_monotone hs hmono hi.integrableOn
  rw [hu, setIntegral_univ] at ht
  apply le_of_tendsto ht
  filter_upwards with N
  let g : Field := fun k => base f k + ∑ j ∈ Finset.range N, tail f j k
  have hg : Integrable g :=
    (base_integrable hf).add (integrable_finsetSum _ (f := tail f) (fun j _ => tail_integrable hf j))
  have hn (k : Point) : 0 ≤ g k :=
    add_nonneg (base_nonneg f k) (Finset.sum_nonneg fun j _ => tail_nonneg f j k)
  refine (setIntegral_mono_on hi.integrableOn (hg.const_mul C).integrableOn (hs N) ?_).trans
    ((setIntegral_le_integral (hg.const_mul C) (ae_of_all _ (fun k => mul_nonneg hC (hn k)))).trans ?_)
  · intro k hk
    change density m f k ≤ C * g k
    have hh := mul_le_mul_of_nonneg_right (hc k N hk) (base_nonneg f k)
    rw [mul_assoc C, add_mul, one_mul, Finset.sum_mul] at hh
    simp only [g, tail_eq]
    exact (show density m f k = (m (√(sq k)))^2 * base f k by unfold density base; ring).trans_le hh
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (partial_bound hf hb ha N) hC).trans_eq (by ring)

end Dini

/-- Dini data suffice for the squared double-logarithmic gradient energy,
including the endpoint exponent one. -/
theorem dini_energy {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {b A : ℝ}, Rapid f → ModBound 0 f b → SobBound f A →
      Zoom.gradEnergy (doublePower p) f ≤ C * b * A := by
  obtain ⟨K, hK, hc⟩ := double_count hp hu
  exact ⟨5 * K * (2*π)^2, by positivity, fun hf hb ha =>
    Dini.energy_of_count (SymbolBound.doublePower_bound hp) hK.le hc hf hb ha⟩


/-- More generally, the square of the multiplier can consume a full logarithm.
The constant is independent of the number of frequency bands. -/
theorem dini_energy_of_log (hm : SymbolBound m) (hC : 0 ≤ C)
    (hc : ∀ r : ℝ, 0 ≤ r → (m r)^2 ≤ C * (1 + single r))
    (hf : Rapid f) (hb : ModBound 0 f b) (ha : SobBound f A) :
    Zoom.gradEnergy m f ≤ 25 * C * (2*π)^2 * b * A := by
  have hcount (k : Point) (N : ℕ) (hk : ‖k‖ ≤ (2:ℝ)^N) :
      (m (√(sq k)))^2 ≤ C * 5 * (1 + ∑ j ∈ Finset.range N,
        if 2 * (2:ℝ)^j ≤ ‖k‖ then (1:ℝ) else 0) := by
    refine (hc _ (sqrt_nonneg _)).trans ?_
    rw [single, Real.sq_sqrt (show 0 ≤ sq k by unfold sq; positivity), mul_assoc C]
    exact mul_le_mul_of_nonneg_left (log_count k N hk) hC
  exact (Dini.energy_of_count hm (by positivity : 0 ≤ C * 5) hcount hf hb ha).trans_eq (by ring)

/-- No upper restriction on the double-logarithmic exponent is needed
for the energy estimate alone. -/
theorem dini_energy_all {p : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : Field} {b A : ℝ}, Rapid f → ModBound 0 f b → SobBound f A →
      Zoom.gradEnergy (doublePower p) f ≤ C * b * A := by
  rcases le_or_gt p 1 with hu | hu
  · exact dini_energy hp hu
  have hd : 0 < p * 2 := by linarith
  refine ⟨25 * (p * 2)^(p * 2) * (2*π)^2, by positivity, fun hf hb ha =>
    dini_energy_of_log (SymbolBound.doublePower_bound hp) (by positivity) ?_ hf hb ha⟩
  intro r _
  have hs := (Strip.single_bound.2 r).1
  rw [doublePower, ← Real.rpow_mul_natCast (log_nonneg (le_add_of_nonneg_right hs)),
    Nat.cast_ofNat]
  exact ((Strip.doublePower_bound hd).2 r).2

/-- For a single logarithm, the same Dini budget covers powers through one half. -/
theorem dini_energy_log {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1 / 2)
    (hf : Rapid f) (hb : ModBound 0 f b) (ha : SobBound f A) :
    Zoom.gradEnergy (logPower p) f ≤ 25 * (2*π)^2 * b * A := by
  have hlog (r : ℝ) (_ : 0 ≤ r) : (logPower p r)^2 ≤ 1 * (1 + single r) := by
    have hs := (Strip.single_bound.2 r).1
    rw [logPower, ← Real.rpow_mul_natCast hs, Nat.cast_ofNat]
    rcases hp.eq_or_lt with h | h
    · rw [← h, zero_mul, Real.rpow_zero, one_mul]
      exact le_add_of_nonneg_right hs
    · exact ((Strip.logPower_bound (by positivity : 0 < p * 2) (by linarith)).2 r).2
  simpa only [mul_one] using
    dini_energy_of_log (SymbolBound.logPower_bound hp) zero_le_one hlog hf hb ha

end LogEuler.Plane.Rough
