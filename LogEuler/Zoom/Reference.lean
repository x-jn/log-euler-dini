/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.MassCore
public import LogEuler.Zoom.Slab

/-! Reference constants and a common support radius on a smooth Euler interval. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {f : Field} {T S : ℝ}
  {θ η : History} {u v : ℝ → Point → Point}

theorem reference (h : Closed (doublePower 0) f T θ u) :
    ∃ A : ℝ, 1 ≤ A ∧ Reference θ u T A := by
  obtain ⟨C, hC, hv⟩ := euler_lip euler_law
  obtain ⟨b₀,h₀⟩ := h.2.2.2.2.1 0 0
  obtain ⟨b₁,h₁⟩ := h.2.2.2.2.1 0 1
  obtain ⟨b₂,h₂⟩ := h.2.2.2.2.1 0 2
  let M := max 1 (max (∫ z, |f z|) (max b₀ (max b₁ b₂)))
  have hm : 1 ≤ M := le_max_left _ _
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have hmas : (∫ z, |f z|) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm₀ : max b₀ (max b₁ b₂) ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hm₁ : max b₁ b₂ ≤ M := (le_max_right _ _).trans hm₀
  refine ⟨max M (C*M), hm.trans (le_max_left _ _), fun t ht => ?_⟩
  have hd (x : Point) : ‖fderiv ℝ (θ t) x‖ ≤ M := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using
      (h₁ t ht x).trans ((le_max_left _ _).trans hm₁)
  have he (x : Point) : ‖fderiv ℝ (fderiv ℝ (θ t)) x‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    simpa only [pow_zero, one_mul] using
      (h₂ t ht x).trans ((le_max_right _ _).trans hm₁)
  have ha (x : Point) : |θ t x| ≤ M := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (h₀ t ht x).trans ((le_max_left _ _).trans hm₀)
  have hs := h.mass_of_symbol (SymbolBound.doublePower_bound le_rfl) ht
  refine ⟨fun x => (hd x).trans (le_max_left _ _),?_,?_⟩
  · have hc := (h.rapid_at ht).1.fderiv_right (m := 1) (by simp)
    intro x y
    exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hc.differentiable one_ne_zero z) (fun z _ => (he z).trans (le_max_left _ _))
      (mem_univ y) (mem_univ x)
  · intro x y
    have h1 := hv (h.2.2.2.2.2 t ht).2.1 (h.rapid_at ht) M 1 hm' le_rfl ha
      (hs.trans_le hmas) (fun z => by simpa only [mul_one] using hd z) x y
    rw [Real.log_one, add_zero, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- One radius works for every normalized solution on every subinterval. -/
theorem common_box (h : Closed (doublePower 0) f T θ u) (hf : HasCompactSupport f)
    (hb : ∀ L : ℝ, 0 < L → SymbolBound (normalized m L)) (hm : MassSpeed m) :
    ∃ R : ℝ, 0 < R ∧
      (∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ t x = 0) ∧
      ∀ᶠ L : ℝ in atTop, ∀ {S η v}, Closed (normalized m L) f S η v → S ≤ T →
        ∀ t ∈ Icc 0 S, ∀ x, R < ‖x‖ → η t x = 0 := by
  obtain ⟨r,hr,hz⟩ := euler_box h hf
  obtain ⟨b,hb'⟩ := h.2.2.2.2.1 0 0
  let A := max 1 (max (∫ z, |f z|) b)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hB : b ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have h0 (z) : |f z| ≤ A := by
    simpa only [h.2.1, pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (hb' 0 ⟨le_rfl,h.1.le⟩ z).trans hB
  have hg (x) (hx : r < ‖x‖) : f x = 0 := by
    rw [← h.2.1]
    exact hz 0 ⟨le_rfl,h.1.le⟩ x hx
  obtain ⟨C,hC,hs⟩ := hm A hA
  have ht₀ := h.1
  refine ⟨r+C*T, by positivity,
    fun t ht x hx => hz t ht x (lt_trans (lt_add_of_pos_right _ (mul_pos hC ht₀)) hx),?_⟩
  filter_upwards [hs,eventually_gt_atTop (0 : ℝ)] with L hL hl
  intro S η v he hst t ht x hx
  refine he.vanish_of_speed hg (U := C) ?_ ht x
    (lt_of_le_of_lt (add_le_add_right
      (mul_le_mul_of_nonneg_left (ht.2.trans hst) hC.le) r) hx)
  intro s hss
  refine hL (he.2.2.2.2.2 s hss).2.1 (he.rapid_at hss) ((he.bound_iff hss hA.le).mpr h0) ?_
  rw [he.mass_of_symbol (hb L hl) hss]
  exact (le_max_left _ _).trans (le_max_right _ _)

end LogEuler.Plane.Zoom
