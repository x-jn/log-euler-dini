/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertEnd
public import LogEuler.Rough.InsertTemplate
public import LogEuler.Plateau

/-! One insertion in a given smooth solution, with control of all requested errors. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S a η τ ε R L A D w e : ℝ} {f g F : Field}
  {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {l N j : ℕ}

private theorem add_data {g : Field} (hs : Exterior m T f θ u)
    (hg : Rapid g) (ho : OddOdd g) (ha : agrees g) (hc : HasCompactSupport g)
    (hz : ∃ r, 0 < r ∧ Dead r g) :
    Rapid (f+g) ∧ OddOdd (f+g) ∧ agrees (f+g) ∧ HasCompactSupport (f+g) ∧
    ∃ r, 0 < r ∧ Dead r (f+g) := by
  have h0 : 0 ∈ Icc (0:ℝ) T := ⟨le_rfl,hs.1.1.le⟩
  have hr : Rapid f := hs.1.2.1 ▸ hs.1.rapid_at h0
  have hcp := hs.2.1.add hc
  refine ⟨rapid_of_smooth_compact (hr.1.add hg.1) hcp,?_,?_,hcp,?_⟩
  · intro x y
    simp only [Pi.add_apply,(ho x y).1,(ho x y).2,(hs.odd x y).1,(hs.odd x y).2,neg_add,and_self]
  · intro x
    rw [Pi.add_apply,mul_add]
    exact add_nonneg (hs.agree x) (ha x)
  · obtain ⟨r,hr,hz'⟩ := hs.dead
    obtain ⟨s,hs,hzg⟩ := hz
    exact ⟨min r s,lt_min hr hs,fun x hx => by simp [hz' x (hx.trans (min_le_left _ _)),
      hzg x (hx.trans (min_le_right _ _))]⟩

theorem Exterior.packet_step (hs : Exterior m T f θ u) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hm' : Strict m a) (k : ℕ) (he : 0 < ε) (hη : η ∈ Ioc 0 1) (h : Template η F)
    (hw : SmoothAway m a T f F θ u)
    (hn : ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
      Trial m T f (packet m F l N) u U S ψ v Φ → Net u v S ε) :
    ∃ g ψ v, Good m a T f θ u k ε g ψ v := by
  have hm := hm'.enhanced ha
  obtain ⟨R,A,hR,hA,hb⟩ := hs.bands hm h hη hw
  have hsmall := hb.small ha ha' hm' hR hA (half_pos he)
  have hout := hb.outside (show 0 < ((k:ℝ)+1)⁻¹ by positivity)
  obtain ⟨_,_,hw'⟩ := hw
  obtain ⟨l,hl,hgap,h1,h2,h3,h4⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_gt_atTop 4)).and (hn.and (hsmall.and (hout.and (hw' k _ (half_pos he))))))).exists
  obtain ⟨N,hN,hp,hz,hn,hat,hout,hw⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hs.pieces h hη hl hgap).and (((scale_tendsto hl).eventually (eventually_gt_atTop 2)).and
      (h1.and (h2.and (h3.and h4)))))).exists
  obtain ⟨hr,ho,ha₀,hc,hd,hz'⟩ := h.packet (l := l) hm hη.1 hη.2 hN
  obtain ⟨hr',ho',ha',hc',hd'⟩ := add_data hs hr ho ha₀ hc hd
  obtain ⟨ψ,v,Φ,ht⟩ := exists_trial hm hs hr' (fun hx => (hn hx).2.2)
  have ht0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hs.1.1.le⟩
  have hh (s : ℝ) (hst : s ∈ Icc 0 T) := hn (ht.shrink hst)
  have hpos (s : ℝ) (hst : s ∈ Icc 0 T) : 0 ≤ center (v s) :=
    (hs.sign _ hst).trans (sub_nonneg.mp (hh s hst).1.1)
  refine ⟨_,_,_,⟨ht.1,hc',ho',ha',hd',hpos⟩,hp.2.2,?_,?_,?_⟩
  · intro x hx
    have hz0 : packet m F l N x = 0 := by
      by_contra h'
      exact hz.not_ge ((le_mul_of_one_le_right (scale_pos l N 0).le hx.le).trans (hz' x h'))
    rw [Pi.add_apply,hz0,add_zero]
  · intro y hy
    have hv := ((ht.1.2.2.2.2.2 _ ht0).2.1)
    have hu := ((hs.1.2.2.2.2.2 _ ht0).2.1)
    have hzv := hv.stagnation_of_odd (by rw [ht.1.2.1]; exact ho')
    have hzu := hu.stagnation_of_odd (by rw [hs.1.2.1]; exact hs.odd)
    exact axis_of_sign (hh _ ht0).2.1 (smooth_time_slice ht.1.2.2.2.1 ht0)
      (smooth_time_slice hs.1.2.2.2.1 ht0) (by rw [hzv,hzu]) hy.1
  · intro t hts
    obtain ⟨hg,hb⟩ := net_controls (hh t hts) (smooth_time_slice ht.1.2.2.2.1 hts)
      (smooth_time_slice hs.1.2.2.2.1 hts) le_rfl
    obtain ⟨_,hx,hj,_,_⟩ := hw ht t hts
    refine ⟨hg,hb,?_,?_⟩
    · rw [ht.split_sub hts]
      exact (hx.add (hat ht t hts)).mono (add_halves _).le
    · intro i hi x hx
      have eq : ψ t - θ t =ᶠ[𝓝 x] error f θ Φ t := by
        rw [ht.split_sub hts]
        simpa only [add_zero] using (Filter.EventuallyEq.rfl (f := error f θ Φ t)).add
          (hout ht t hts x hx)
      rw [(eq.iteratedFDeriv ℝ i).eq_of_nhds]
      exact (hj i hi x).trans (by rw [one_pow,mul_one]; exact (half_lt_self he).le)

end LogEuler.Plane.Rough.Insert
