/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Barrier
public import LogEuler.Zoom.Pair
public import LogEuler.Zoom.Reference

/-! Quantitative local-in-time comparison, uniform on a prescribed Euler slab. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {f : Field} {T S R A C δ k α : ℝ}
  {θ η : History} {u v : ℝ → Point → Point}

private theorem triangular {E : Type} [NormedAddCommGroup E] {x y z : E}
    {a b c : ℝ} (h : ‖x-y‖ ≤ a) (g : ‖y-z‖ ≤ b) (hl : a+b ≤ c) : ‖x-z‖ ≤ c :=
  by
    rw [← dist_eq_norm] at h g ⊢
    exact (dist_triangle x y z).trans ((add_le_add h g).trans hl)

theorem velocity_close (hb : SymbolBound m) (hC : SpeedOneAt m R C)
    {g : Field} {w v : Point → Point} (hf : Rapid f) (hg : Rapid g)
    (hw : Velocity m g w)
    (hz : ∀ x, R < ‖x‖ → (g - f) x = 0)
    (hδ : 0 < δ) (hα : 0 < α) (hscale : C*α ≤ 1/2)
    (happrox : ∀ u, Velocity m f u → Close u v (δ/2))
    (hd : Close g f (α*δ)) : Close w v δ := by
  obtain ⟨u,hu,-⟩ := hf.moments.existsUnique_velocity_of_bound hb hf.integrable
  have he (x : Point) := speed_diff hb hC hg hf hw hu hz
    (mul_pos hα hδ) ⟨fun z => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hd z).1,
      fun z => by
        rw [fderiv_sub (hg.1.differentiable (by simp) z) (hf.1.differentiable (by simp) z)]
        exact (hd z).2⟩ x
  have hle : C*(α*δ) + δ/2 ≤ δ := by
    rw [← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hscale hδ.le]
  intro x
  exact ⟨triangular (he x).1 (happrox u hu x).1 hle,
    triangular (he x).2 (happrox u hu x).2 hle⟩

/-- Exponentially weighted comparison of scalar and velocity, assuming
spatial supports in a fixed box and existence through time S. -/
theorem compare (hs : Closed m f S η v) (h : Closed (doublePower 0) f T θ u)
    (hst : S ≤ T) (hb : SymbolBound m) (hC : SpeedOneAt m R C)
    (hA : 1 ≤ A) (hr : Reference θ u T A)
    (hd : 0 < δ) (hk : 0 < k) (hsmall : δ * exp (k*T) ≤ 1)
    (hα : 0 < α) (ha : α ≤ 1) (hscale : C*α ≤ 1/2)
    (himp : 2*A*exp ((A+1)*T) / k < α)
    (hz : ∀ t ∈ Icc 0 S, ∀ x, R < ‖x‖ → η t x = 0)
    (hz' : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ t x = 0)
    (he : ∀ t ∈ Icc 0 T, ∀ w, Velocity m (θ t) w → Close w (u t) (δ/2)) :
    ∀ t ∈ Icc 0 S, Close (η t) (θ t) (δ*exp (k*T)) ∧
      Close (v t) (u t) (δ*exp (k*T)) := by
  have transfer (t : ℝ) (ht : t ∈ Icc 0 S)
      (hc : Close (η t) (θ t) (α*(δ*exp (k*t)))) :
      Close (v t) (u t) (δ*exp (k*t)) := by
    have ht' := Icc_subset_Icc_right hst ht
    refine velocity_close hb hC (h.rapid_at ht') (hs.rapid_at ht)
      (hs.2.2.2.2.2 t ht).2.1 (fun z hZ => ?_) (by positivity) hα hscale ?_ hc
    · simp only [Pi.sub_apply, hz _ ht _ hZ, hz' _ ht' _ hZ, sub_self]
    intro w hw x
    have hle : δ/2 ≤ δ*exp (k*t)/2 :=
      div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hd.le (one_le_exp_iff.mpr (mul_nonneg hk.le ht.1))) (by norm_num)
    exact ⟨(he t ht' w hw x).1.trans hle, (he t ht' w hw x).2.trans hle⟩
  have control : ∀ t ∈ Icc 0 S, Close (η t) (θ t) (α*(δ*exp (k*t))) := by
    apply below hs h hst (by fun_prop) (fun _ _ => by positivity) hz
      (fun t ht => hz' t (Icc_subset_Icc_right hst ht))
    intro s hs' hbefore x
    have hv (t : ℝ) (ht : t ∈ Icc 0 s) :=
      transfer t (Icc_subset_Icc_right hs'.2 ht) (hbefore t ht)
    have hp := pair_bound h (hs.restrict hs'.1 hs'.2) (hs'.2.trans hst)
      hA hr hd hk hsmall hv s ⟨hs'.1.le,le_rfl⟩
    exact (Close.discrepancy_le (η := η) (θ := θ) (t := s) hp x).trans_lt
      (mul_lt_mul_of_pos_right himp (by positivity))
  intro t ht
  have hle : δ*exp (k*t) ≤ δ*exp (k*T) :=
    mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hst) hk.le)) hd.le
  have hle' := (mul_le_of_le_one_left (by positivity : 0 ≤ δ*exp (k*t)) ha).trans hle
  have hx := control t ht
  have hv := transfer t ht hx
  exact ⟨fun x => ⟨(hx x).1.trans hle', (hx x).2.trans hle'⟩,
    fun x => ⟨(hv x).1.trans hle,(hv x).2.trans hle⟩⟩

end LogEuler.Plane.Zoom
