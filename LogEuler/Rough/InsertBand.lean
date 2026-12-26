/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertInner
public import LogEuler.Rough.InsertSpeed

/-! Estimates for a single transported annulus and interactions between
annuli at separated physical scales. -/
@[expose] public section
noncomputable section
open Filter
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {R A ε : ℝ}

private theorem shrink_comparison {D L : ℝ} (hR : 1 ≤ R) (hD : 16*R ≤ D) (hL : 0 < L) :
    4*L/D ≤ L ∧ 4*R*(4*L/D) ≤ L := by
  have hD' : 0 < D := by linarith
  have h4 : 4 ≤ D := by linarith
  rw [div_le_iff₀ hD', ← mul_div_assoc, div_le_iff₀ hD']
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h4 hL.le]
  · linarith only [mul_le_mul_of_nonneg_right hD hL.le]

/-- Away from the transition region the strain of an annulus is small
outside and nearly constant inside, uniformly in its positive weight. -/
theorem Enhanced.single_band (hm : Enhanced m) (hR : 1 ≤ R) (hA : 0 < A) (hε : 0 < ε) :
    ∃ D : ℝ, R < D ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {f : Field} {v : VectorField} {w : ℝ}, 0 < w → Rapid f → Ring R L f →
        Velocity m f v → Jets 2 L (cost m (A*w) L) f →
        (∀ x, ‖v x‖ ≤ ε*w) ∧ (∀ x, ‖fderiv ℝ v x‖ ≤ C*w) ∧
        (∀ x, L*‖x‖ ≤ D⁻¹ → ‖fderiv ℝ v x - fderiv ℝ v 0‖ ≤ ε*w) ∧
        (∀ x, D ≤ L*‖x‖ → ‖fderiv ℝ v x‖ ≤ ε*w) := by
  obtain ⟨U,hU,hjets⟩ := hm.speed_jets hR
  obtain ⟨I,hI,hinner⟩ := hm.linear_inner hR
  obtain ⟨O,hO,houter⟩ := hm.outer 1 hR
  obtain ⟨N,hN⟩ := eventually_atTop.mp houter
  have hR' := zero_lt_one.trans_le hR
  let D := 16*R + I*A/ε + 4*O*A/ε
  have hD : 16*R ≤ D := by
    unfold D
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hD' : 0 < D := by positivity
  have hDi : I*A/D ≤ ε := by
    have hh : I*A/ε ≤ D := by
      unfold D
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    rw [div_le_iff₀ hD']
    linarith only [(div_le_iff₀ hε).mp hh]
  have hDo : 4*O*A/D ≤ ε := by
    have hh : 4*O*A/ε ≤ D := le_add_of_nonneg_left (by positivity)
    rw [div_le_iff₀ hD']
    linarith only [(div_le_iff₀ hε).mp hh]
  refine ⟨D,by linarith,U*A,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (U*A/ε),
    eventually_ge_atTop (N*D/4), hjets, hinner] with L hL hspeed hlarge hj hi
  intro f v w hw hf hs hv hjet
  have hvel := hj (mul_pos hA hw) hf (fun x hx => (hs x hx).2) hv hjet
  have ha : ∀ y, |f y| ≤ cost m (A*w) L := by
    intro y
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one] using
      hjet 0 (by decide) y
  refine ⟨fun x => ?_,fun x => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · have he := hvel 0 (by decide) x
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one] at he
    refine he.trans ?_
    rw [div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hspeed) hw.le]
  · have he := hvel 1 (by decide) x
    rw [norm_iteratedFDeriv_one,pow_one,div_mul_cancel₀ _ hL.ne'] at he
    exact he.trans_eq (by ring)
  · have hx' : L*‖x‖ ≤ (2*R)⁻¹ :=
      hx.trans (inv_anti₀ (by positivity) (by linarith))
    exact (hi hx' hf hs ha hv).trans
      ((mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ I*(A*w))).trans
        ((show I*(A*w)*D⁻¹ = I*A/D*w by rw [div_eq_mul_inv]; ring).trans_le
          (mul_le_mul_of_nonneg_right hDi hw.le)))
  · let K := 4*L/D
    have hK : 0 < K := by unfold K; positivity
    have hn : N ≤ K := (le_div_iff₀ hD').mpr (by linarith only [hlarge])
    have hx' : 4 ≤ K*‖x‖ := by
      unfold K
      rw [div_mul_eq_mul_div, le_div_iff₀ hD']
      linarith only [hx]
    obtain ⟨hkl,hsep⟩ := shrink_comparison hR hD hL
    have he := hN K hn hkl hx' hsep hf hs ha hv
    rw [norm_iteratedFDeriv_one,pow_one,mul_div_cancel_right₀ _ hK.ne'] at he
    have hfrac : (K/L)^2 ≤ K/L := by
      have hk : K/L ≤ 1 := (div_le_one hL).mpr hkl
      have hk' : 0 ≤ K/L := by positivity
      nlinarith
    calc
      _ ≤ O*(A*w)*(K/L)^2 := he
      _ ≤ O*(A*w)*(K/L) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 4*O*A/D*w := by unfold K; field_simp
      _ ≤ ε*w := mul_le_mul_of_nonneg_right hDo hw.le


private theorem separated_inner {L M : ℝ} {x : Point}
    (hR : 1 ≤ R) (hL : 0 < L) (hsep : 16*R^2*L ≤ M) (hx : ringAt R M x) :
    L ≤ M ∧ L * ‖x‖ ≤ (2*R)⁻¹ := by
  have hR' := zero_lt_one.trans_le hR
  have hLM : L ≤ M := (le_mul_of_one_le_left hL.le (by nlinarith : 1 ≤ 16*R^2)).trans hsep
  refine ⟨hLM,?_⟩
  have he : 2*R^2*L*‖x‖ ≤ R := by
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)).trans hx.2
    exact (mul_le_mul_of_nonneg_right (by nlinarith : 2*R^2 ≤ 16*R^2) hL.le).trans hsep
  rw [← one_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ hR').mp
  linarith only [he]

private theorem separated_outer {L M : ℝ} {x : Point}
    (hR : 1 ≤ R) (hM : 0 < M) (hsep : 16*R^2*M ≤ L) (hx : ringAt R M x) :
    M ≤ 4*R*M ∧ 4*R*M ≤ L ∧ 4 ≤ (4*R*M)*‖x‖ ∧ 4*R*(4*R*M) ≤ L := by
  have hR' := zero_lt_one.trans_le hR
  have he := hx.1
  rw [← one_div,div_le_iff₀ hR'] at he
  exact ⟨le_mul_of_one_le_left hM.le (by linarith),
    (mul_le_mul_of_nonneg_right (by nlinarith : 4*R ≤ 16*R^2) hM.le).trans hsep,
    by linarith only [he],by linarith only [hsep]⟩

/-- The Hessian on a different annulus costs its observation scale.
The only size information on the source is its amplitude. -/
theorem Enhanced.cross_hess (hm : Enhanced m) (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∃ H : ℝ, 0 < H ∧
      ∀ L : ℝ, H ≤ L → ∀ M : ℝ, H ≤ M →
      (16*R^2*L ≤ M ∨ 16*R^2*M ≤ L) →
      ∀ {f : Field} {v : VectorField} {w : ℝ}, 0 < w → Rapid f → Ring R L f →
        Velocity m f v → (∀ y, |f y| ≤ cost m w L) →
        ∀ x, ringAt R M x → ‖iteratedFDeriv ℝ 2 v x‖ ≤ B*w*M := by
  obtain ⟨I,hI,hinner⟩ := hm.inner 2 hR
  obtain ⟨O,hO,houter⟩ := hm.outer 2 hR
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hinner.and houter)
  have hR' := zero_lt_one.trans_le hR
  let B := max I (O*(4*R))
  have hB : 0 < B := hI.trans_le (le_max_left _ _)
  refine ⟨B,hB,max 1 N,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro L hL M hM hsep f v w hw hf hs hv ha x hx
  obtain ⟨hL1,hNL⟩ := max_le_iff.mp hL
  obtain ⟨hM1,hNM⟩ := max_le_iff.mp hM
  have hL' := zero_lt_one.trans_le hL1
  have hM' := zero_lt_one.trans_le hM1
  rcases hsep with hsep | hsep
  · obtain ⟨hLM,hx'⟩ := separated_inner hR hL' hsep hx
    calc
      _ ≤ I*w*L^2/L := (hN L hNL).1 hx' hf hs ha hv
      _ = I*w*L := by field_simp
      _ ≤ B*w*M := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le)
        hLM hL'.le (by positivity)
  · obtain ⟨hmK,hKl,hx',he⟩ := separated_outer hR hM' hsep hx
    let K := 4*R*M
    have hK : 0 < K := hM'.trans_le hmK
    have hq : (K/L)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hL').mpr hKl)
    calc
      _ ≤ O*w*(K/L)^2*K^2/K := (hN K (hNM.trans hmK)).2 hKl hx' he hf hs ha hv
      _ = O*w*K*(K/L)^2 := by field_simp
      _ ≤ O*w*K := mul_le_of_le_one_right (by positivity) hq
      _ = O*(4*R)*w*M := by unfold K; ring
      _ ≤ B*w*M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le) hM'.le

end LogEuler.Plane.Rough.Insert
