/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore

/-! Pointwise transport of the angular moment in a narrow vertical cone. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace LogEuler.Plane.Rough.Insert

private theorem action_parameters {ε : ℝ} (he : 0 < ε) :
    ∃ τ : ℝ, τ ∈ Ioc 0 1 ∧ 1 - ε ≤ exp (-5*τ) ∧
      exp (4*τ) * (1+τ^2)^2 ≤ 1 + ε := by
  have hl : ∀ᶠ τ : ℝ in 𝓝[>] 0, 1 - ε < exp (-5*τ) := by
    have hc : Continuous (fun τ : ℝ => exp (-5*τ)) := by fun_prop
    apply (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)).eventually
    apply lt_mem_nhds
    simp only [mul_zero, exp_zero]
    linarith
  have hu : ∀ᶠ τ : ℝ in 𝓝[>] 0, exp (4*τ) * (1+τ^2)^2 < 1 + ε := by
    have hc : Continuous (fun τ : ℝ => exp (4*τ) * (1+τ^2)^2) := by fun_prop
    have hv : exp (4*0) * (1+(0:ℝ)^2)^2 < 1 + ε := by simpa using he
    exact (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0)).eventually
      (gt_mem_nhds hv)
  have ht : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨τ, hτ, hlτ, huτ⟩ := (ht.and (hl.and hu)).exists
  exact ⟨τ, hτ, hlτ.le, huτ.le⟩

private theorem compare_moment {x y : Point} {a b c d : ℝ}
    (ha : 0 ≤ x.1*x.2*a) (hx : 0 < Plane.sq x) (hy : 0 < Plane.sq y)
    (hxy : y.1*y.2 = x.1*x.2*b)
    (hl : c * Plane.sq y ^ 2 ≤ b * Plane.sq x ^ 2)
    (hu : b * Plane.sq x ^ 2 ≤ d * Plane.sq y ^ 2) :
    c * (a * moment x) ≤ a * moment y ∧ a * moment y ≤ d * (a * moment x) := by
  have hw := mul_nonneg ha pi_pos.le
  have hx' : 0 < π * Plane.sq x ^ 2 := by positivity
  have hy' : 0 < π * Plane.sq y ^ 2 := by positivity
  simp only [moment, ← mul_div_assoc, hxy]
  constructor
  · rw [div_le_div_iff₀ hx' hy']
    convert mul_le_mul_of_nonneg_left hl hw using 1 <;> ring
  · rw [div_le_div_iff₀ hy' hx']
    convert mul_le_mul_of_nonneg_left hu hw using 1 <;> ring

private theorem lower_action {ε τ r t H s : ℝ}
    (hc : 1 - ε ≤ exp (-5*τ))
    (hs : 0 ≤ s) (hr : exp (-H-3*s) ≤ r) (ht : exp (H-τ) ≤ t) :
    (1-ε)*exp (-24*s)*exp (-4*H) * (exp (H+3*s+τ)^2)^2 ≤ r*t := by
  calc
    _ ≤ exp (-5*τ) * exp (-24*s) * exp (-4*H) * (exp (H+3*s+τ)^2)^2 := by
      gcongr
    _ ≤ exp (-H-3*s) * exp (H-τ) := by
      simp only [pow_two, ← exp_add, exp_le_exp]
      linarith
    _ ≤ r*t := mul_le_mul hr ht (exp_pos _).le ((exp_pos _).le.trans hr)

private theorem upper_action {ε τ r t H : ℝ}
    (he : 0 < ε) (hc : exp (4*τ) * (1+τ^2)^2 ≤ 1+ε)
    (hr : r ≤ exp (-H+τ)) (ht : exp (H-τ) ≤ t) :
    r*t * (1+τ^2)^2 ≤ (1+ε)*exp (-4*H) * (t^2)^2 := by
  have ht₀ := (exp_pos _).trans_le ht
  have heq : exp (-H+τ) =
      exp (4*τ) * exp (-4*H) * (exp (H-τ) * exp (H-τ) * exp (H-τ)) := by
    simp only [← exp_add]
    congr 1
    ring
  calc
    _ = r * (1+τ^2)^2 * t := by ring
    _ ≤ exp (-H+τ) * (1+τ^2)^2 * t := by gcongr
    _ = (exp (4*τ) * (1+τ^2)^2) * exp (-4*H) *
        (exp (H-τ) * exp (H-τ) * exp (H-τ)) * t := by rw [heq]; ring
    _ ≤ (1+ε) * exp (-4*H) * (t*t*t) * t := by gcongr
    _ = _ := by ring

/-- Moving a label changes its angular moment by the fourth power of the
hyperbolic contraction up to a fixed aperture error and a one-sided time loss. -/
theorem narrow_action {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1) :
    ∃ η τ : ℝ, η ∈ Ioc 0 1 ∧ τ ∈ Ioc 0 1 ∧
    ∀ {x y : Point} {a H s : ℝ}, 0 ≤ x.1*x.2*a → x.1 ≠ 0 → x.2 ≠ 0 →
    |x.1| ≤ η*|x.2| → 0 ≤ H → 0 ≤ s →
    exp (-H-3*s) ≤ y.1/x.1 → y.1/x.1 ≤ exp (-H+τ) →
    exp (H-τ) ≤ y.2/x.2 → y.2/x.2 ≤ exp (H+3*s) →
    (1-ε)*exp (-24*s)*exp (-4*H)*(a*moment x) ≤ a*moment y ∧
    a*moment y ≤ (1+ε)*exp (-4*H)*(a*moment x) := by
  obtain ⟨τ,hτ,hl,hu⟩ := action_parameters he
  refine ⟨τ,τ,hτ,hτ,?_⟩
  intro x y a H s ha hx₁ hx₂ hn hH hs hr₁ hr₂ ht₁ ht₂
  let r := y.1/x.1
  let t := y.2/x.2
  let K := exp (H+3*s+τ)
  have hr : 0 < r := (exp_pos _).trans_le hr₁
  have ht : 0 < t := (exp_pos _).trans_le ht₁
  have hy₁ : y.1 = r * x.1 := (div_mul_cancel₀ _ hx₁).symm
  have hy₂ : y.2 = t * x.2 := (div_mul_cancel₀ _ hx₂).symm
  have hxy : y.1*y.2 = x.1*x.2*(r*t) := by rw [hy₁, hy₂]; ring
  have hx : 0 < Plane.sq x := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx₂)
  have hyb : t^2 * x.2^2 ≤ Plane.sq y := by
    unfold Plane.sq
    rw [hy₂, mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hy : 0 < Plane.sq y :=
    (mul_pos (sq_pos_of_pos ht) (sq_pos_of_ne_zero hx₂)).trans_le hyb
  apply compare_moment ha hx hy hxy
  · have hrK : r ≤ K := hr₂.trans (exp_le_exp.mpr (by linarith))
    have htK : t ≤ K := ht₂.trans (exp_le_exp.mpr (by linarith [hτ.1]))
    have hyK : Plane.sq y ≤ K^2 * Plane.sq x := by
      unfold Plane.sq
      rw [hy₁, hy₂, mul_pow, mul_pow, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrK 2) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le htK 2) (sq_nonneg _))
    have hε := sub_nonneg.mpr hle
    calc
      _ ≤ (1-ε)*exp (-24*s)*exp (-4*H) * (K^2 * Plane.sq x)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyK 2) (by positivity)
      _ = ((1-ε)*exp (-24*s)*exp (-4*H) * (K^2)^2) * Plane.sq x ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (lower_action hl hs hr₁ ht₁) (sq_nonneg _)
  · have hcone : x.1^2 ≤ τ^2 * x.2^2 := by
      simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
    have hxb : Plane.sq x ≤ (1+τ^2) * x.2^2 := by
      unfold Plane.sq
      linarith only [hcone]
    calc
      _ ≤ r*t * ((1+τ^2) * x.2^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxb 2) (mul_pos hr ht).le
      _ = (r*t * (1+τ^2)^2) * (x.2^2)^2 := by ring
      _ ≤ ((1+ε)*exp (-4*H) * (t^2)^2) * (x.2^2)^2 :=
        mul_le_mul_of_nonneg_right (upper_action he hu hr₂ ht₁) (sq_nonneg _)
      _ = (1+ε)*exp (-4*H) * (t^2*x.2^2)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hyb 2) (by positivity)

end LogEuler.Plane.Rough.Insert
