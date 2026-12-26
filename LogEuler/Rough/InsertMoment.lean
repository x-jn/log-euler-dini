/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore

/-! Comparison of the central strain and the signed angular moment.
The annulus is fixed before the scale tends to infinity. -/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough.Insert

variable {m d : ℝ → ℝ} {R L : ℝ} {f : Field}

theorem moment_nonneg (ha : agrees f) (x : Point) : 0 ≤ f x * moment x := by
  rw [moment, ← mul_div_assoc, mul_comm (f x)]
  exact div_nonneg (ha x) (by positivity)

/-- The heat radius is Euclidean, while the transported ring uses the max norm. -/
private theorem ring_frequency (hR : 0 < R) (hL : 0 < L) {x : Point} (hx : ringAt R L x) :
    0 < sq x ∧ L^2 * (1/R^2) ≤ 4 / sq x ∧ 4 / sq x ≤ L^2 * (4*R^2) := by
  have hr : 0 < ‖x‖ := pos_of_mul_pos_right ((inv_pos.mpr hR).trans_le hx.1) hL.le
  have hs : ‖x‖^2 ≤ sq x := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, sq]
    rcases le_total |x.1| |x.2| with h|h
    · rw [max_eq_right h, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hs' : sq x ≤ 2 * ‖x‖^2 := by
    rw [sq, two_mul]
    exact add_le_add
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_fst_le x))
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_snd_le x))
  have hp := (sq_pos_of_pos hr).trans_le hs
  refine ⟨hp, ?_, ?_⟩
  · rw [← mul_div_assoc, mul_one, le_div_iff₀ hp, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg L),
      pow_le_pow_left₀ (mul_nonneg hL.le hr.le) hx.2 2, sq_nonneg R]
  · have h : 1 ≤ R * (L*‖x‖) := by
      simpa only [mul_inv_cancel₀ hR.ne'] using mul_le_mul_of_nonneg_left hx.1 hR.le
    rw [div_le_iff₀ hp]
    nlinarith only [one_le_pow₀ h (n := 2),
      mul_le_mul_of_nonneg_left hs (sq_nonneg (L*R))]

private theorem angular_factor (m d : ℝ → ℝ) {x : Point} (hx : 0 < sq x) :
    angular m d x = (m (√(4 / sq x)) * d (4 / sq x)) * moment x := by
  have he : x.1*x.2 * (4 / sq x)^2 / (16*π) = moment x := by
    unfold moment
    field_simp
    ring
  change x.1*x.2 * (4 / sq x)^2 / (16*π) * m (√(4 / sq x)) * d (4 / sq x) = _
  rw [he]
  ring

/-- Two endpoint comparisons suffice by monotonicity of the symbol.
The radial correction itself need not be monotone. -/
private theorem radial_bounds (hm : Enhanced m) (hd : Tendsto d atTop (𝓝 1))
    {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, L^2*a ≤ q → q ≤ L^2*b →
      (1-δ)^2*m L ≤ m (√q)*d q ∧ m (√q)*d q ≤ (1+δ)^2*m L := by
  have ht : Tendsto (fun L : ℝ => L^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hlo : 1-δ < 1 := by linarith
  have hhi : 1 < 1+δ := by linarith
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((hd.eventually (lt_mem_nhds hlo)).and (hd.eventually (gt_mem_nhds hhi)))
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ((hm.slow.2.2.1 a ha).comp ht).eventually (lt_mem_nhds hlo),
    ((hm.slow.2.2.1 b hb).comp ht).eventually (gt_mem_nhds hhi),
    (ht.atTop_mul_const ha).eventually (eventually_ge_atTop T)] with L hL h₁ h₂ h₃
  intro q hq₁ hq₂
  have hq := (show 0 < L^2*a by positivity).trans_le hq₁
  obtain ⟨hd₁,hd₂⟩ := hT q (h₃.trans hq₁)
  simp only [Function.comp_apply, sqrt_sq hL.le] at h₁ h₂
  have hM := hm.slow.1 _ hL
  have hN := hm.slow.1 _ (sqrt_pos.mpr hq)
  have hl : (1-δ)*m L ≤ m (√q) :=
    ((le_div_iff₀ hM).mp h₁.le).trans
      (hm.slow.2.1 _ _ (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt hq₁))
  have hu : m (√q) ≤ (1+δ)*m L :=
    (hm.slow.2.1 _ _ (sqrt_pos.mpr hq) (sqrt_le_sqrt hq₂)).trans
      ((div_le_iff₀ hM).mp h₂.le)
  have h₀ : 0 ≤ 1-δ := sub_nonneg.mpr hδ'.le
  constructor
  · refine le_trans ?_ (mul_le_mul hl hd₁.le h₀ hN.le)
    exact le_of_eq (by ring)
  · exact (mul_le_mul hu hd₂.le (h₀.trans hd₁.le) (by positivity)).trans_eq (by ring)

/-- Uniform central strain comparison for sign-compatible profiles on the same shrinking ring. -/
theorem Enhanced.center_bounds (hm : Enhanced m) {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Field} {v : VectorField},
      Rapid f → OddOdd f → agrees f → Ring R L f → Velocity m f v →
      Integrable (fun x => f x * moment x) ∧
      (1-ε)*m L*(∫ x, f x * moment x) ≤ center v ∧
      center v ≤ (1+ε)*m L*(∫ x, f x * moment x) := by
  obtain ⟨d,hd,_,hmix⟩ := hm.mixed
  let δ := min (ε/4) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδe : δ ≤ ε/4 := min_le_left _ _
  have hδh : δ ≤ 1/2 := min_le_right _ _
  have hδ' : δ < 1 := by linarith
  have hR0 := zero_lt_one.trans_le hR
  filter_upwards [eventually_gt_atTop (0:ℝ),
    radial_bounds hm hd (show 0 < 1/R^2 by positivity)
      (show 0 < 4*R^2 by positivity) hδ hδ'] with L hL hrad
  intro f v hf ho ha hr hv
  obtain ⟨hi,hc⟩ := hmix hv hf (ho.vanish (by simp))
  have hcenter : center v = ∫ x, f x * angular m d x := by
    rw [(hv.central_of_odd ho hm.symb hf (q := center v) rfl).1] at hc
    exact (neg_neg (center v)).symm.trans hc
  have hpoint (x : Point) :
      (1-δ)^2*m L * (f x * moment x) ≤ f x * angular m d x ∧
      f x * angular m d x ≤ (1+δ)^2*m L * (f x * moment x) := by
    by_cases hx : f x = 0
    · simp [hx]
    obtain ⟨hs,hl,hu⟩ := ring_frequency hR0 hL (hr x hx)
    have h := hrad _ hl hu
    rw [angular_factor m d hs, mul_left_comm (f x) (m _ * d _)]
    exact ⟨mul_le_mul_of_nonneg_right h.1 (moment_nonneg ha x),
      mul_le_mul_of_nonneg_right h.2 (moment_nonneg ha x)⟩
  have hmL := hm.slow.1 L hL
  have hA : 0 < (1-δ)^2*m L := mul_pos (sq_pos_of_pos (sub_pos.mpr hδ')) hmL
  have hI : Integrable (fun x => f x * moment x) := by
    have hmeas : Measurable (fun x => f x * moment x) :=
      hf.1.continuous.measurable.mul (by unfold moment sq; fun_prop)
    refine (hi.const_mul (((1-δ)^2*m L)⁻¹)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (moment_nonneg ha x), le_inv_mul_iff₀ hA]
    exact (hpoint x).1
  have hI0 : 0 ≤ ∫ x, f x * moment x := integral_nonneg (moment_nonneg ha)
  have hlo : 1-ε ≤ (1-δ)^2 := by nlinarith [sq_nonneg δ]
  have hhi : (1+δ)^2 ≤ 1+ε := by
    nlinarith only [hδe,hδ.le,mul_le_mul_of_nonneg_left hδh hδ.le]
  have hleft := integral_mono (hI.const_mul ((1-δ)^2*m L)) hi (fun x => (hpoint x).1)
  have hright := integral_mono hi (hI.const_mul ((1+δ)^2*m L)) (fun x => (hpoint x).2)
  rw [integral_const_mul] at hleft hright
  rw [hcenter]
  exact ⟨hI,(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo hmL.le) hI0).trans hleft,
    hright.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hmL.le) hI0)⟩

end LogEuler.Plane.Rough.Insert
