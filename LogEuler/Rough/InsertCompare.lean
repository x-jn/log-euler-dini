/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertAxes
public import LogEuler.Rough.InsertExist
public import LogEuler.Rough.InsertLayers

/-! Uniform end-time comparison for a trial. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S a η τ ε R L A D w e : ℝ} {f g F : Field}
  {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {l N j : ℕ}

def Net (u v : Wind) (t ε : ℝ) : Prop :=
  Gain u v t ε ∧ AxisBounds (v t - u t) ε ∧ OneBound (v t-u t) (3/2)

theorem Exterior.allowance (hs : Exterior m T f θ u) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ 4*d ≤ ε ∧ 4*d ≤ 1/4 ∧
      ∀ t ∈ Icc 0 T, 4*d ≤ exp (-24*t)*exp (-4*action u t) := by
  have hC : ContinuousOn (action u) (Icc 0 T) := by
    have hi : IntegrableOn (strain u) (Icc 0 T) := hs.strain_continuous.integrableOn_Icc
    refine (intervalIntegral.continuousOn_primitive hi).congr fun t ht => ?_
    simp only [action, intervalIntegral.integral_of_le ht.1]
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs.1.1.le)
    (show ContinuousOn (fun t => exp (-24*t)*exp (-4*action u t)) (Icc 0 T) by fun_prop)
  let d := min (1/4) (min ε (exp (-24*t)*exp (-4*action u t)))
  have hd : 0 < d := by unfold d; positivity
  have h4 : d ≤ 1/4 := min_le_left _ _
  have hu : d ≤ ε := le_trans (min_le_right _ _) (min_le_left _ _)
  have hv : d ≤ exp (-24*t)*exp (-4*action u t) := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨d/4,by positivity,by linarith,by linarith,by linarith,fun r hr => ?_⟩
  exact (le_trans (by linarith : 4 * (d / 4) ≤ d) hv).trans (hmin hr)

theorem raw {t d x y z : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ action u t)
    (hd : 0 < d) (hd1 : d ≤ 1) (he : 4*d ≤ ε) (h4 : 4*d ≤ 1/4)
    (hlo : 4*d ≤ exp (-24*t)*exp (-4*action u t))
    (hb : Tight d u t y) (hx : |x| ≤ d) (hz : z = x+y) :
    0 ≤ z ∧ exp (-24*t)*exp (-4*action u t)-ε ≤ z ∧
    z ≤ exp (-4*action u t)+ε ∧ z+3*d ≤ 3/2 := by
  have hn : exp (-24*t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hn' : exp (-4*action u t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hn'' := (mul_le_of_le_one_left (exp_pos _).le hn).trans hn'
  have h1 : exp (-24*t)*exp (-4*action u t) - 2*d ≤ y := by
    refine le_trans ?_ hb.1
    nlinarith only [mul_le_mul_of_nonneg_left hn'' hd.le,
      mul_nonneg (sq_nonneg d) (mul_nonneg (exp_pos (-24*t)).le (exp_pos (-4*action u t)).le)]
  have h2 : y ≤ exp (-4*action u t) + 3*d := by
    refine hb.2.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hn' hd.le,
      mul_le_mul_of_nonneg_left hn' (sq_nonneg d), mul_le_mul_of_nonneg_left hd1 hd.le]
  obtain ⟨hu,hv⟩ := abs_le.mp hx
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hd,he,hlo,h4,h1,h2,hz,hu,hv,hn']

theorem bound_mono {p : VectorField} {x y : ℝ} (h : OneBound p x) (hl : x ≤ y) :
    OneBound p y := ⟨fun z => (h.1 z).trans hl,fun z => (h.2 z).trans hl⟩

theorem compare_parts {p q : VectorField} {t b d : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ action u t)
    (hd : 0 < d) (hd1 : d ≤ 1) (he : 4*d ≤ ε) (h4 : 4*d ≤ 1/4)
    (hlo : 4*d ≤ exp (-24*t)*exp (-4*action u t))
    (hb : Tight d u t (center q)) (hb' : b ≤ d)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hr : OneBound p b) (hg : AxisBounds q b)
    (hsub : v t - u t = p + q)
    (hcen : center (v t - u t) = strain v t - strain u t) :
    Net u v t ε := by
  have h := hg.perturb hr hp hq
  rw [← hsub] at h
  obtain ⟨h0,h1,h2,h3⟩ := raw ht ha hd hd1 he h4 hlo hb
    ((center_abs hr).trans hb')
    (show strain v t - strain u t = center p + center q by rw [← hcen,hsub,center_add hp hq])
  have hu := h.1
  rw [hcen] at hu
  refine ⟨⟨h0,h1,h2⟩,⟨bound_mono hu (by rw [hcen]; linarith),fun x => ?_⟩,
    bound_mono hu (by linarith)⟩
  exact ⟨(by linarith only [(h.2 x).1,he,hb',hd]),
    by linarith only [(h.2 x).2,he,hb',hd]⟩

theorem Trial.decompose (ht : Trial m T f (packet m F l N) u U S ψ v Φ)
    (he : Exterior m T f θ u) (hm : Enhanced m) {t : ℝ} (hs : t ∈ Icc 0 S)
    (hr : Rapid (error f θ Φ t)) :
    Rapid (group m F l N Φ t) ∧
    v t - u t = wind m (error f θ Φ t) + wind m (group m F l N Φ t) ∧
    center (v t - u t) = strain v t - strain u t := by
  have hψ := ht.1.rapid_at (ht.hU hs)
  have hθ := he.1.rapid_at (ht.hT hs)
  have hv := ((ht.1.2.2.2.2.2 _ (ht.hU hs)).2.1)
  have hu := ((he.1.2.2.2.2.2 _ (ht.hT hs)).2.1)
  have hg : Rapid (group m F l N Φ t) := by
    have hx := (hψ.sub hθ).sub hr
    rw [ht.split_sub hs,add_sub_cancel_left] at hx
    exact hx
  refine ⟨hg,?_,center_sub (hv.smooth_of_bound hm.symb hψ.moments)
    (hu.smooth_of_bound hm.symb hθ.moments)⟩
  rw [← wind_eq hv, ← wind_eq hu, ← wind_sub hm hψ hθ, ht.split_sub hs, wind_add hm hr hg]


end LogEuler.Plane.Rough.Insert
