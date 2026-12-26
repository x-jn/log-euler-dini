/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.OsgoodSlice
public import LogEuler.Rough.OsgoodDyadic
public import LogEuler.Rough.LipWeight
import all LogEuler.Rough.Lip

/-!
# A two-logarithm stability modulus for rearranged smooth fields

The kernel shift and the change of initial data are estimated separately
in every heat slice. The proof uses neither a bound on the derivative of
a transport map nor any uniform support restriction. The Laplace law
covers the Euler endpoint with Lebesgue measure on the positive ray.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal
namespace LogEuler.Plane.Rough

variable {μ : Measure ℝ} {p b D δ h : ℝ}

private def scaleCost (b D δ : ℝ) (j : ℕ) : ℝ :=
  b * min D ((1/2)^j) + δ * (1/2)^j

private theorem cost_nonneg (hb : 0 ≤ b) (hd : 0 < D) (hδ : 0 ≤ δ)
    (j : ℕ) : 0 ≤ scaleCost b D δ j := by
  unfold scaleCost
  positivity

private theorem small_time (hb : 0 ≤ b) (hd : 0 < D) (hδ : 0 ≤ δ) (hh : 0 < h)
    {j : ℕ} (hj : 1/h ≤ 4^(j+1)) :
    b * min (4/√h) (24*D/h) + δ*(2/√h) ≤ 96 * scaleCost b D δ j * 4^j := by
  have hs : 1 / √h ≤ 2 * ((1/2)^j * 4^j) := by
    rw [← mul_pow, show (1/2:ℝ)*4=2 by norm_num, ← pow_succ',
      ← sqrt_one, ← sqrt_div (by norm_num), sqrt_le_iff]
    refine ⟨by positivity,hj.trans_eq ?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hmin : min (4/√h) (24*D/h) ≤ 96 * min D ((1/2)^j) * 4^j := by
    rw [mul_min_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
    refine le_min ((min_le_right _ _).trans ?_) ((min_le_left _ _).trans ?_)
    · rw [pow_succ] at hj
      rw [show 24*D/h = 24*(D*(1/h)) by ring]
      linarith only [mul_le_mul_of_nonneg_left hj hd.le]
    · rw [show 4/√h = 4*(1/√h) by ring]
      linarith only [hs,show 0 ≤ (1:ℝ)/√h by positivity]
  have he : 2/√h ≤ 96 * ((1/2)^j) * 4^j := by
    rw [show 2/√h = 2*(1/√h) by ring]
    linarith only [hs,show 0 ≤ (1:ℝ)/√h by positivity]
  refine (add_le_add (mul_le_mul_of_nonneg_left hmin hb)
    (mul_le_mul_of_nonneg_left he hδ)).trans_eq ?_
  unfold scaleCost
  ring

private theorem large_time (hb : 0 ≤ b) (hd : 0 < D) (hD : D ≤ 1) (hδ : 0 ≤ δ)
    {j : ℕ} (hj : 4^j ≤ h) :
    b * (D/h^2) + δ*(1/(h*√h)) ≤ 4 * scaleCost b D δ j * (4^(j+1))⁻¹ := by
  have hj' : 1 ≤ (4:ℝ)^j := one_le_pow₀ (by norm_num)
  have hh := hj'.trans hj
  have h₁ : (2:ℝ)^j ≤ √h := by
    rw [Real.le_sqrt (by positivity) (zero_le_one.trans hh),← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
    exact hj
  have h₂ : √h ≤ h := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one.trans hh, by nlinarith⟩
  have hm : (4:ℝ)^j * 2^j ≤ h * √h :=
    mul_le_mul hj h₁ (by positivity) (zero_le_one.trans hh)
  have hg : (4:ℝ)^j * 2^j ≤ h^2 :=
    hm.trans ((mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hh)).trans_eq (pow_two h).symm)
  have ht : D * (1/2)^j ≤ min D ((1/2)^j) :=
    le_min (mul_le_of_le_one_right hd.le (pow_le_one₀ (by norm_num) (by norm_num)))
      (mul_le_of_le_one_left (by positivity) hD)
  calc
    _ ≤ b * (D / (4^j * 2^j)) + δ * (1 / (4^j * 2^j)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hd.le (by positivity) hg) hb)
        (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hm) hδ)
    _ = 4 * (b * (D * (1/2)^j) + δ * (1/2)^j) * (4^(j+1))⁻¹ := by
      rw [div_pow,one_pow,pow_succ (4:ℝ) j]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left ht hb) le_rfl) (by norm_num)) (by positivity)

private def flowEnvelope (b D δ : ℝ) (j : ℕ) (h : ℝ) : ℝ :=
  laplaceEnvelope (4^j) (96 * scaleCost b D δ j) h +
  laplaceEnvelope ((4^(j+1))⁻¹) (4 * scaleCost b D δ j) h

private theorem flowEnvelope_nonneg (hb : 0 ≤ b) (hd : 0 < D) (hδ : 0 ≤ δ)
    (j : ℕ) (h : ℝ) : 0 ≤ flowEnvelope b D δ j h := by
  have hn := cost_nonneg hb hd hδ j
  exact add_nonneg (laplaceEnvelope_nonneg (by positivity) (by positivity))
    (laplaceEnvelope_nonneg (by positivity) (by positivity))

private theorem flowEnvelope_covers (hb : 0 ≤ b) (hd : 0 < D) (hD : D ≤ 1) (hδ : 0 ≤ δ)
    (hh : 0 < h) {t : ℝ} (ht : t ≤ b * min (4/√h) (24*D/h) + δ*(2/√h) ∧
      t ≤ b * (D/h^2) + δ*(1/(h*√h))) : ∃ j, t ≤ flowEnvelope b D δ j h := by
  rcases le_total h 1 with hs | hs
  · have h₁ : 1 ≤ 1 / h := (le_div_iff₀ hh).mpr (by simpa using hs)
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h₁ (show (1:ℝ) < 4 by norm_num)
    have hn := cost_nonneg hb hd hδ j
    have h₂ : h * 4^j ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hh).mp hj
    refine ⟨j, ?_⟩
    unfold flowEnvelope
    refine le_add_of_le_of_nonneg ?_ (laplaceEnvelope_nonneg (by positivity) (by positivity))
    exact (ht.1.trans (small_time hb hd hδ hh hj'.le)).trans
      (laplaceEnvelope_ge (by positivity) (by positivity) h₂)
  · obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hs (show (1:ℝ) < 4 by norm_num)
    have hn := cost_nonneg hb hd hδ j
    have h₂ : h * (4^(j+1))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr hj'.le
    refine ⟨j, ?_⟩
    unfold flowEnvelope
    refine le_add_of_nonneg_of_le (laplaceEnvelope_nonneg (by positivity) (by positivity)) ?_
    exact (ht.2.trans (large_time hb hd hD hδ hj)).trans
      (laplaceEnvelope_ge (by positivity) (by positivity) h₂)

private theorem flowEnvelope_integral (hp : 0 ≤ p) (hu : p ≤ 1)
    (hm : HeatLaw (doublePower p) μ) (hb : 0 ≤ b) (hd : 0 < D) (hδ : 0 ≤ δ)
    (j : ℕ) : Integrable (flowEnvelope b D δ j) μ ∧
      (∫ h, flowEnvelope b D δ j h ∂μ) ≤
        388 * exp 1 * b * clippedWeight p D j + 388 * exp 1 * δ * clippedWeight p 1 j := by
  have hn := cost_nonneg hb hd hδ j
  obtain ⟨hi,he⟩ := laplaceEnvelope_integral hm (show (0:ℝ) < 4^j by positivity)
    (96 * scaleCost b D δ j)
  obtain ⟨hi',he'⟩ := laplaceEnvelope_integral hm (show (0:ℝ) < (4^(j+1))⁻¹ by positivity)
    (4 * scaleCost b D δ j)
  refine ⟨hi.add hi', ?_⟩
  unfold flowEnvelope
  rw [integral_add hi hi',he,he']
  refine (add_le_add (mul_le_mul_of_nonneg_left (dyadic_weight hp hu j) (by positivity))
    (mul_le_mul_of_nonneg_left ((dyadic_low hp (j+1)).trans (wt_ge_one hp j))
      (by positivity))).trans_eq ?_
  unfold scaleCost clippedWeight
  rw [min_eq_right (show (1/2:ℝ)^j ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))]
  ring

private theorem osgood_integral (hp : 0 ≤ p) (hu : p ≤ 1)
    (hm : HeatLaw (doublePower p) μ) (hb : 0 ≤ b) (hd : 0 < D) (hD : D ≤ 1) (hδ : 0 ≤ δ)
    {F : ℝ → Point} (hf : Integrable F μ)
    (ht : ∀ h, 0 < h → ‖F h‖ ≤ b * min (4/√h) (24*D/h) + δ*(2/√h) ∧
      ‖F h‖ ≤ b * (D/h^2) + δ*(1/(h*√h))) :
    ‖∫ h, F h ∂μ‖ ≤
      (11640 * exp 1)*b*D*(1 + log (1/D))*log (exp 1 + log (1/D)) + (11640 * exp 1)*δ := by
  obtain ⟨hs,hs'⟩ := clipped_sum hu hd hD
  obtain ⟨ht₁,ht₁'⟩ := clipped_one hu
  have ha := hs.mul_left (388 * exp 1 * b)
  have ha' := ht₁.mul_left (388 * exp 1 * δ)
  have hE := flowEnvelope_integral hp hu hm hb hd hδ
  refine (sum_majorants hf (fun j => (hE j).1) (flowEnvelope_nonneg hb hd hδ)
    (ha.add ha') (fun j => (hE j).2) ?_).trans ?_
  · filter_upwards [hm.1] with h hh
    exact flowEnvelope_covers hb hd hD hδ hh (ht h hh)
  · rw [ha.tsum_add ha',tsum_mul_left,tsum_mul_left]
    refine (add_le_add (mul_le_mul_of_nonneg_left hs' (by positivity))
      (mul_le_mul_of_nonneg_left ht₁' (by positivity))).trans_eq ?_
    ring

/-- Rearrangement stability with both the label map and the initial
field allowed to change. The constant is uniform on the closed exponent
interval and the upper bounds need hold only for the first field. -/
theorem flow_osgood_diff {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f r g k : Field} {u v X Y : Point → Point} {b D δ : ℝ},
      Rapid f → Rapid r → Rapid g → Rapid k →
      Velocity (doublePower p) g u → Velocity (doublePower p) k v →
      MeasurePreserving X volume volume → MeasurePreserving Y volume volume →
      (∀ z, g (X z) = f z) → (∀ z, k (Y z) = r z) →
      (∀ z, |f z| ≤ b) → (∫ z, |f z|) ≤ b →
      (∀ z, |f z - r z| ≤ δ) → (∫ z, |f z - r z|) ≤ δ →
      0 < D → D ≤ 1/4 → (∀ z, ‖X z - Y z‖ ≤ D) →
      ∀ x, ‖u x - v x‖ ≤ C*b*D*(1 + log (1/D))*log (exp 1 + log (1/D)) + C*δ := by
  have hm : ∃ μ : Measure ℝ, SFinite μ ∧ HeatLaw (doublePower p) μ := by
    rcases hp.eq_or_lt with h | h
    · subst p
      exact ⟨volume.restrict (Ioi 0), inferInstance, euler_law⟩
    · exact doublePower_law h hu
  obtain ⟨μ,hμ,hm⟩ := hm
  refine ⟨11640 * exp 1, by positivity, ?_⟩
  intro f r g k u v X Y b D δ hf hr hg hk hu' hv hX hY hfx hry hb hl hδ ha hd hD hxy x
  have hb' := (abs_nonneg _).trans (hb 0)
  have hδ' := (abs_nonneg _).trans (hδ 0)
  obtain ⟨hi,he⟩ := hu'.heat_law hg hm x
  obtain ⟨hi',he'⟩ := hv.heat_law hk hm x
  rw [he,he', ← integral_sub hi hi']
  refine osgood_integral hp hu hm hb' hd (by linarith) hδ' (hi.sub hi') ?_
  intro h hh
  exact transport_slice hf hr hg hk hX hY hfx hry hb hl hδ ha hxy hh x

/-- The common-data case. Inverse maps do not enter the estimate. -/
theorem flow_osgood {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g k : Field} {u v X Y : Point → Point} {b D : ℝ},
      Rapid f → Rapid g → Rapid k →
      Velocity (doublePower p) g u → Velocity (doublePower p) k v →
      MeasurePreserving X volume volume → MeasurePreserving Y volume volume →
      (∀ z, g (X z) = f z) → (∀ z, k (Y z) = f z) →
      (∀ z, |f z| ≤ b) → (∫ z, |f z|) ≤ b →
      0 < D → D ≤ 1/4 → (∀ z, ‖X z - Y z‖ ≤ D) →
      ∀ x, ‖u x - v x‖ ≤ C*b*D*(1 + log (1/D))*log (exp 1 + log (1/D)) := by
  obtain ⟨C,hC,h⟩ := flow_osgood_diff hp hu
  refine ⟨C,hC,?_⟩
  intro f g k u v X Y b D hf hg hk hu' hv hX hY hfx hfy hb hl hd hD hxy x
  simpa only [mul_zero, add_zero] using h (δ := 0) hf hf hg hk hu' hv hX hY hfx hfy
    hb hl (by simp) (by simp) hd hD hxy x

end LogEuler.Plane.Rough
