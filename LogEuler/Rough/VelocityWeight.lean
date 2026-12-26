/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Differentiation
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The majorant for the inverse transform with two integrable derivatives.
The point k = 0 uses the prescribed zero velocity mode, including for Euler. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
namespace LogEuler.Plane.Rough.Fourier

variable {m : ℝ → ℝ} {p : ℝ}

/-- The norm of the velocity symbol after two derivatives of decay. -/
def weight (m : ℝ → ℝ) (k : Point) : ℝ := ‖drift m k‖ / (1 + ‖k‖^2)

theorem weight_nonneg (m : ℝ → ℝ) (k : Point) : 0 ≤ weight m k := by
  unfold weight
  positivity

theorem symbol_bound (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)) :
    SymbolBound m := by
  obtain ⟨p,hp,rfl|rfl⟩ := hm
  · exact SymbolBound.logPower_bound hp
  · exact SymbolBound.doublePower_bound hp

theorem drift_measurable (hm : SymbolBound m) : Measurable (drift m) := by
  have h : Measurable (fun k : Point => √(k.1^2 + k.2^2)) := by fun_prop
  have hv : Measurable (fun k : Point => potential m (√(k.1^2 + k.2^2))) := by
    unfold potential
    exact Measurable.ite (measurableSet_eq_fun h measurable_const)
      measurable_const ((hm.1.comp h).div (by fun_prop))
  exact hv.smul (measurable_snd.neg.prodMk measurable_fst)

private theorem norm_sq (k : Point) :
    ‖k‖^2 ≤ sq k ∧ 1 + sq k ≤ (1 + ‖k‖)^4 := by
  have hx : k.1^2 ≤ ‖k‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le k)
  have hy : k.2^2 ≤ ‖k‖^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le k)
  unfold sq
  constructor
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |k.1| |k.2| with h | h
    · rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · nlinarith [norm_nonneg k, pow_nonneg (norm_nonneg k) 3, sq_nonneg (‖k‖^2)]

private theorem log_upper (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (log x)^p ≤ C * x^(1/8:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop p (show (0:ℝ) < 1/8 by norm_num)).bound one_pos)
  let B := max 1 N
  have hB : 1 ≤ B := le_max_left _ _
  have hb : 0 ≤ (log B)^p := rpow_nonneg (log_nonneg hB) _
  refine ⟨1 + (log B)^p, by positivity, fun x hx => ?_⟩
  have hx' := zero_lt_one.trans_le hx
  rcases le_total x B with h|h
  · exact (rpow_le_rpow (log_nonneg hx) (log_le_log hx' h) hp).trans
      ((le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (one_le_rpow hx (by norm_num))))
  · have hu := hN x ((le_max_right _ _).trans h)
    rw [one_mul, Real.norm_of_nonneg (rpow_nonneg (log_nonneg hx) _),
      Real.norm_of_nonneg (rpow_nonneg hx'.le _)] at hu
    exact hu.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hb))

private theorem symbol_growth (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Point, ‖m (√(sq k))‖ ≤ C * (1+‖k‖)^(1/2:ℝ) := by
  obtain ⟨p,hp,h⟩ := hm
  obtain ⟨C,hC,hlog⟩ := log_upper hp
  refine ⟨C,hC,fun k => ?_⟩
  have hs := (sq_nonneg _).trans (norm_sq k).1
  have hl := log_nonneg (le_add_of_nonneg_right (a := (1:ℝ)) hs)
  have hu : ‖m (√(sq k))‖ ≤ (log (1 + sq k))^p := by
    rcases h with rfl|rfl
    · rw [logPower, single, sq_sqrt hs, Real.norm_of_nonneg (rpow_nonneg hl _)]
    · rw [doublePower, single, sq_sqrt hs, Real.norm_of_nonneg
        (rpow_nonneg (log_nonneg (le_add_of_nonneg_right hl)) _)]
      apply rpow_le_rpow (log_nonneg (le_add_of_nonneg_right hl)) _ hp
      simpa only [add_sub_cancel_left] using
        log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg zero_lt_one hl)
  refine (hu.trans (hlog _ (le_add_of_nonneg_right hs))).trans
    (mul_le_mul_of_nonneg_left ?_ hC.le)
  refine (rpow_le_rpow (by positivity) (norm_sq k).2 (by norm_num : (0:ℝ) ≤ 1/8)).trans_eq ?_
  rw [← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num

private theorem weight_decay (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)) :
    ∃ C : ℝ, ∀ k : Point, 1 ≤ ‖k‖ → weight m k ≤ C * (1+‖k‖)^(-(5/2):ℝ) := by
  obtain ⟨C,hC,h⟩ := symbol_growth hm
  refine ⟨4*C, fun k hk => ?_⟩
  have hk' := zero_lt_one.trans_le hk
  have hs := lt_of_lt_of_le (pow_pos hk' 2) (norm_sq k).1
  have hd : ‖drift m k‖ ≤ (C * (1+‖k‖)^(1/2:ℝ)) / ‖k‖ := by
    rw [drift, norm_smul, show ‖(-k.2,k.1)‖ = ‖k‖ by simp [Prod.norm_def,max_comm]]
    change ‖potential m (√(sq k))‖ * ‖k‖ ≤ _
    rw [potential, ite_eq_right (sqrt_pos.mpr hs).ne', norm_div, sq_sqrt hs.le,
      Real.norm_of_nonneg hs.le, div_mul_eq_mul_div]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (h k) hk'.le)
      (by positivity) (norm_sq k).1).trans_eq ?_
    field_simp
  have hh : (1+‖k‖)^3 ≤ 4 * (‖k‖*(1+‖k‖^2)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (by positivity : 0 ≤ 3 * ‖k‖^2 + 1)]
  refine (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ 1+‖k‖^2)).trans ?_
  calc
    _ ≤ (C * (1+‖k‖)^(1/2:ℝ)) / ((1+‖k‖)^3 / 4) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((div_le_iff₀ (by norm_num)).mpr (by linarith))
    _ = 4*C * (1+‖k‖)^(-(5/2):ℝ) := by
      rw [div_div_eq_mul_div, mul_comm _ (4:ℝ), ← mul_assoc, mul_div_assoc,
        ← rpow_natCast, ← rpow_sub (by positivity)]
      norm_num

/-- In dimension two the singularity at zero is integrable, and the
logarithmic powers leave a summable tail after two integrations by parts. -/
theorem weight_integrable (hm : ∃ p : ℝ, 0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)) :
    Integrable (weight m) := by
  have hdim : Module.finrank ℝ Point = 2 := by simp [Point, Module.finrank_prod]
  let _ : (volume : Measure Point).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have hsm : AEStronglyMeasurable (weight m) volume :=
    ((drift_measurable (symbol_bound hm)).norm.div
      (by fun_prop : Measurable (fun k : Point => 1 + ‖k‖^2))).aestronglyMeasurable
  have hlow : IntegrableOn (weight m) (Metric.ball 0 1) := by
    obtain ⟨d,hd⟩ := (symbol_bound hm).drift_growth
    refine integrableOn_ball_of_norm_le_rpow (by rw [hdim]; norm_num)
      (C := 2^d) (α := 1) (by rw [hdim]; norm_num) ?_ hsm
    filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
    have hk' : ‖k‖ < 1 := mem_ball_zero_iff.mp hk
    rw [Real.norm_of_nonneg (weight_nonneg _ _), weight, rpow_neg_one]
    refine (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
      ((hd k).trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have hhigh : IntegrableOn (weight m) (Metric.ball 0 1)ᶜ := by
    obtain ⟨C,hC⟩ := weight_decay hm
    have hi : Integrable (fun k : Point => (1+‖k‖)^(-(5/2):ℝ)) :=
      integrable_one_add_norm (E := Point) (μ := volume) (r := 5/2) (by rw [hdim]; norm_num)
    refine (hi.const_mul C).integrableOn.mono' hsm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with k hk
    rw [Real.norm_of_nonneg (weight_nonneg _ _)]
    exact hC k (le_of_not_gt (mt mem_ball_zero_iff.mpr hk))
  exact integrableOn_univ.mp (by simpa only [union_compl_self] using hlow.union hhigh)

end LogEuler.Plane.Rough.Fourier
