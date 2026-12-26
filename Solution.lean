/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff

namespace LogEuler.Plane.Verified

open Rough

theorem local_theory {p : ℝ} (hp : 0 < p) :
    (Local (logPower p) ∧ Continues (logPower p)) ∧
    (Local (doublePower p) ∧ Continues (doublePower p)) := ⟨logPower_theory hp, doublePower_theory hp⟩

theorem double_regular {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) :
    Local (doublePower p) ∧ Regular (doublePower p) := doublePower_regular hp h

theorem persistence {p a : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1) :
    Persists (doublePower p) a := double_persists hp hpa ha

theorem weak_uniqueness {m : ℝ → ℝ} {p a T : ℝ} {f : Field} {θ : History} {u : Wind}
    (hm : Weak.good m p) (hs : Solves m a f T θ u) (hu : OneCont (Ico 0 T) u) :
    Weak.UniqueTrace m p T f θ := Weak.uniqueTrace hm hs hu

theorem physical_uniqueness {m : ℝ → ℝ} {p a b T : ℝ} {f : Field} {θ ψ : History} {u v : Wind}
    (hm : Weak.good m p) (hs : Solves m a f T θ u) (hu : OneCont (Ico 0 T) u)
    (hg : Solves m b f T ψ v) :
    ∀ t ∈ Icc 0 T, ψ t = θ t ∧ v t = u t := Solves.unique hm hs hu hg

theorem logarithmic_loss {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Loss (logPower p) p a := Rough.log_loss hp ha ha'

theorem single_loss {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Loss single 1 a := Rough.single_loss ha ha'

theorem double_logarithmic_loss {p a : ℝ} (hp : a < p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Loss (doublePower p) p a := Rough.double_loss hp ha ha'

theorem euler_limit {p : ℝ} (hp : 0 < p) :
    Zoom.Shadows (logPower p) ∧ Zoom.Shadows (doublePower p) := ⟨Zoom.log_shadow hp, Zoom.double_shadow hp⟩

theorem euler_inflation : Pulse.EnergyPulse := Pulse.energy_pulse

theorem velocity_inflation {p : ℝ} (hp : 0 < p) :
    Zoom.Burst (logPower p) ∧ Zoom.Burst (doublePower p) := ⟨Zoom.log_burst hp, Zoom.double_burst hp⟩

theorem early_inflation {p : ℝ} (hp : 0 < p) :
    Zoom.Window (logPower p) ∧ Zoom.Window (doublePower p) := ⟨Zoom.log_window hp, Zoom.double_window hp⟩

theorem directional_strain {p : ℝ} (hp : 0 < p) :
    Zoom.Strains (logPower p) ∧ Zoom.Strains (doublePower p) := ⟨Zoom.strains (SymbolBound.logPower_bound hp.le) (Zoom.log_window hp),
    Zoom.strains (SymbolBound.doublePower_bound hp.le) (Zoom.double_window hp)⟩

theorem energy_convergence {p : ℝ} (hp : 0 < p) {m : ℝ → ℝ} (hm : m = logPower p ∨ m = doublePower p)
    {R H ε : ℝ} (hr : 0 < R) (hh : 0 < H) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Field}, Rapid g → (∀ x, R < ‖x‖ → g x = 0) →
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ H) →
      Zoom.GradFinite m (Zoom.shrink m L g) ∧ Zoom.GradFinite (doublePower 0) g ∧
        |Zoom.gradEnergy m (Zoom.shrink m L g) - Zoom.gradEnergy (doublePower 0) g| ≤ ε := by
  have hs : Higher.Slowly m := by
    rcases hm with rfl | rfl
    · exact Higher.log_slow hp
    · exact Higher.double_slow hp
  filter_upwards [Zoom.energy_uniform_limit hs hr hh he,
    eventually_gt_atTop (0:ℝ)] with L h hL
  intro g hg hz hG
  rw [Zoom.gradFinite_shrink m hL,Zoom.gradEnergy_shrink m hL]
  exact ⟨Zoom.gradFinite_normalized hs hg hL, Zoom.gradFinite_euler hg, h hg hz hG⟩

def energyDensity (m : ℝ → ℝ) (f : Field) (k : Point) : ℝ :=
  (1 + sq k)^2 * sq k * (Weak.P m k)^2 * sq (transform f k)

private theorem square_bounds (k : Point) :
    ‖k‖^2 ≤ sq k ∧ sq k ≤ 2 * ‖k‖^2 := by
  constructor
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
    rcases le_total |k.1| |k.2| with h | h
    · rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [sq, two_mul]
    exact add_le_add
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le k))
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le k))

theorem inhomogeneous {p : ℝ} (hp : 0 < p) {m : ℝ → ℝ}
    (hm : m = logPower p ∨ m = doublePower p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Field, Rapid f → Zoom.GradFinite m f →
      Integrable (energyDensity m f) ∧
      (∫ k, energyDensity m f k) ≤ C * (∫ x, ‖f x‖)^2 + 4 * Zoom.gradEnergy m f := by
  have hgood : Weak.good m p := ⟨hp.le,hm⟩
  let b := Metric.closedBall (0:Point) 1
  let w : Point → ℝ := b.indicator (fun k => (‖k‖ * Weak.P m k)^2)
  have hi : Integrable w := (integrable_indicator_iff measurableSet_closedBall).2 (Weak.P_vel_low_sq hgood hp)
  have hw (k : Point) : 0 ≤ w k := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hn : 0 ≤ ∫ k, w k := integral_nonneg hw
  refine ⟨1 + 36 * ∫ k, w k,by positivity,?_⟩
  intro f hf hE
  let A := ∫ x, ‖f x‖
  let g := fun k : Point => sq k * (m (√(sq k)))^2 * sq (transform f k)
  have hg : Integrable g := hE
  have hM : Measurable (energyDensity m f) := by
    have hs : Continuous (fun k : Point => sq k) := by unfold sq; fun_prop
    exact (((measurable_const.add hs.measurable).pow_const 2).mul hs.measurable |>.mul
      ((Weak.P_measurable hgood).pow_const 2)).mul (hs.comp hf.continuous_transform).measurable
  have hU : Integrable (fun k => 36 * A^2 * w k + 4 * g k) :=
    (hi.const_mul _).add (hg.const_mul _)
  have hb (k : Point) : energyDensity m f k ≤ 36 * A^2 * w k + 4 * g k := by
    have hb := square_bounds k
    have hn : 0 ≤ sq k := (sq_nonneg _).trans hb.1
    have ht : 0 ≤ sq (transform f k) := by unfold sq; positivity
    by_cases hk : k ∈ b
    · have hk' : ‖k‖ ≤ 1 := mem_closedBall_zero_iff.mp hk
      have h₁ : (1 + sq k)^2 ≤ 9 := by
        have hc : 1 + sq k ≤ 3 := by nlinarith [norm_nonneg k,hb.2]
        nlinarith
      have h₂ : sq (transform f k) ≤ 2 * A^2 := by
        have hl : ‖transform f k‖ ≤ A := Rough.Fourier.transform_le hf.integrable k
        exact (square_bounds _).2.trans (by gcongr)
      have h₃ : 0 ≤ g k := by unfold g; positivity
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [energyDensity, show w k = (‖k‖ * Weak.P m k)^2 from indicator_of_mem hk _]
      calc
        _ ≤ 9 * (2 * ‖k‖^2) * (Weak.P m k)^2 * (2*A^2) := by gcongr; exact hb.2
        _ = _ := by ring
    · have hk' : 1 < ‖k‖ := lt_of_not_ge fun h => hk (mem_closedBall_zero_iff.mpr h)
      have hx : 1 < sq k := by nlinarith [hb.1]
      have hr : 0 < √(sq k) := by positivity
      have he : Weak.P m k = m (√(sq k)) / sq k := by
        rw [Weak.P,potential,ite_eq_right hr.ne',Real.sq_sqrt hn]
      refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hw k)) ?_
      rw [energyDensity,he]
      calc
        _ ≤ (2 * sq k)^2 * sq k * (m (√(sq k)) / sq k)^2 * sq (transform f k) := by
          gcongr; linarith
        _ = 4 * g k := by
          have : 0 < sq k := by linarith
          unfold g
          field_simp
          ring
  have he : Integrable (energyDensity m f) := by
    refine hU.mono' hM.aestronglyMeasurable (Eventually.of_forall fun k => ?_)
    have hn : 0 ≤ energyDensity m f k := by unfold energyDensity sq; positivity
    rw [Real.norm_of_nonneg hn]
    exact hb k
  refine ⟨he,(integral_mono he hU hb).trans ?_⟩
  rw [integral_add (hi.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]
  change 36 * A^2 * (∫ k, w k) + 4 * Zoom.gradEnergy m f ≤
    (1 + 36 * ∫ k, w k) * A^2 + 4 * Zoom.gradEnergy m f
  nlinarith [sq_nonneg A]

end LogEuler.Plane.Verified
