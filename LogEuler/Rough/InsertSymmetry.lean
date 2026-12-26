/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore
import LogEuler.Rough.EnvelopeFlow
import LogEuler.Axis
import all LogEuler.Gradient

/-!
# Reflection and signs of transported pieces

Reflection of the active solution follows from uniqueness for the exact
multiplier. The velocity then transports every odd-odd label equivariantly,
whether or not it drives any part of the velocity. Preservation of the weak
quadrant sign does not require a label to vanish on the axes.
-/
@[expose] public section
noncomputable section
open Real Set
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {f g : Field} {T s t : ℝ} {θ : History}
  {u : Wind} {Φ : Saddle.Flow}

theorem Enhanced.unique (hm : Enhanced m) : Unique m := by
  obtain ⟨p,hp,rfl|rfl⟩ := hm
  · exact (logPower_theory hp).1.1
  · exact (doublePower_theory hp).1.1

theorem Enhanced.separates (hm : Enhanced m) (h : Closed m f T θ u) :
    ∃ L : ℝ, 0 ≤ L ∧ Saddle.Separates u T L := by
  have he : ∃ P, LipEstimate m P := by
    obtain ⟨p,hp,rfl|rfl⟩ := hm
    · exact ⟨_,logPower_estimate hp⟩
    · exact ⟨_,doublePower_estimate hp⟩
  obtain ⟨P,C,_,hl⟩ := he
  obtain ⟨G,hG,hgrad⟩ := h.gradient_bound
  obtain ⟨A,hA⟩ := h.2.2.2.2.1 0 0
  let M := max A G
  have hM : 0 < M := hG.trans_le (le_max_right A G)
  refine ⟨|C*M*P (1+log 1)|,abs_nonneg _,fun r hr x y => ?_⟩
  have ha (z : Point) : |θ r z| ≤ M := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      (hA r hr z).trans (le_max_left A G)
  have hd (z : Point) : ‖fderiv ℝ (θ r) z‖ ≤ M * 1 := by
    rw [mul_one]
    exact (hgrad r hr z).trans (le_max_right _ _)
  exact (hl (h.2.2.2.2.2 r hr).2.1 (h.rapid_at hr) M 1 hM le_rfl ha hd x y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

/-- The same flow and its inverse preserve area between all times in the slab. -/
theorem tracks_area (hm : Enhanced m) (h : Closed m f T θ u) :
    ∃ Φ : Saddle.Flow, Saddle.Tracks u T Φ ∧ Saddle.Area Φ T := by
  obtain ⟨_,hL,hl⟩ := hm.separates h
  obtain ⟨Φ,hΦ⟩ := Saddle.tracks h hL hl
  exact ⟨Φ,hΦ,area_of_symbol hm.symb h hΦ⟩

theorem axes (hm : Enhanced m) (h : Closed m f T θ u) (ho : OddOdd f)
    (ht : t ∈ Icc 0 T) (r : ℝ) : (u t (0,r)).1 = 0 ∧ (u t (r,0)).2 = 0 :=
  h.axes hm.unique ho ht r

theorem full_symmetry (hm : Enhanced m) (h : Closed m f T θ u)
    (ho : OddOdd f) (ha : agrees f) (ht : t ∈ Icc 0 T) :
    OddOdd (θ t) ∧ agrees (θ t) := by
  obtain ⟨h₁,h₂,_⟩ := h.symmetry hm.unique ho ha ht
  exact ⟨h₁,h₂⟩

/-- A reflected path and the path from the reflected point agree at time zero
by the quantitative separation estimate. Endpoint derivatives are unnecessary. -/
theorem label_flip (hm : Enhanced m) (h : Closed m f T θ u) (ho : OddOdd f)
    (hΦ : Saddle.Tracks u T Φ) (ht : t ∈ Icc 0 T) (b : Bool) (x : Point) :
    Φ t (axisFlip b x) 0 = axisFlip b (Φ t x 0) := by
  obtain ⟨L,_,hl⟩ := hm.separates h
  obtain ⟨hX,hXt⟩ := hΦ.1 t ht x
  obtain ⟨hY,hYt⟩ := hΦ.1 t ht (axisFlip b x)
  have hr : Characteristic u T (fun r => axisFlip b (Φ t x r)) := by
    refine ⟨(axisFlip b).continuous.comp_continuousOn hX.1,fun r hs => ?_⟩
    rw [(h.parity hm.unique ho (Ioo_subset_Icc_self hs)).2 b]
    exact (axisFlip b).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      r (hX.2 r hs)
  have hd (r : ℝ) (_ : r ∈ Ioo 0 T) : HasDerivAt (fun s => L*s) L r := by
    simpa using (hasDerivAt_id' r).const_mul L
  have hsep := hr.separation_of_projected_bound hY (A := fun r => L*r) (D := fun _ => L)
    (continuous_const.mul continuous_id).continuousOn (mul_zero _) hd
    (fun r hs => projected_of_norm (hl r (Ioo_subset_Icc_self hs) _ _)) t ht
  rw [hYt,hXt,sub_self,norm_zero,mul_zero] at hsep
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hsep)

/-- Equivariance of the flow for both forward and reverse time. -/
theorem flow_flip (hm : Enhanced m) (h : Closed m f T θ u) (ho : OddOdd f)
    (hΦ : Saddle.Tracks u T Φ) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (b : Bool) (x : Point) : Φ t (axisFlip b x) s = axisFlip b (Φ t x s) := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.1.le⟩
  have he := label_flip hm h ho hΦ hs b (Φ t x s)
  rw [hΦ.2.1 t ht s hs 0 h₀,← label_flip hm h ho hΦ ht b x] at he
  calc
    _ = Φ 0 (Φ t (axisFlip b x) 0) s := (hΦ.2.1 t ht 0 h₀ s hs _).symm
    _ = Φ 0 (Φ s (axisFlip b (Φ t x s)) 0) s := by rw [he]
    _ = _ := (hΦ.2.1 s hs 0 h₀ s hs _).trans (hΦ.1 s hs _).2

private theorem same_sign {x y z a b : ℝ} (hx : 0 < z ↔ 0 < x) (hy : 0 < z ↔ 0 < y)
    (hx' : |x| ≤ a*|z|) (hy' : |y| ≤ b*|z|)
    (hx'' : |z| ≤ a*|x|) (hy'' : |z| ≤ b*|y|) :
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) := by
  have hz : x = 0 ↔ y = 0 := by
    constructor
    · intro he
      simp only [he,abs_zero,mul_zero,abs_nonpos_iff] at hx''
      simpa only [hx'',abs_zero,mul_zero,abs_nonpos_iff] using hy'
    · intro he
      simp only [he,abs_zero,mul_zero,abs_nonpos_iff] at hy''
      simpa only [hy'',abs_zero,mul_zero,abs_nonpos_iff] using hx'
  have hp := hx.symm.trans hy
  have hn : 0 ≤ x ↔ 0 ≤ y := by
    rw [le_iff_lt_or_eq,le_iff_lt_or_eq,hp,show 0 = x ↔ x = 0 from eq_comm,hz,
      show 0 = y ↔ y = 0 from eq_comm]
  exact ⟨hp,by simpa only [not_le] using not_congr hn,hz⟩

/-- Preservation of strict signs and zero for each coordinate, including
trajectories that carry the scalar value zero. -/
theorem flow_sign (hm : Enhanced m) (h : Closed m f T θ u) (ho : OddOdd f)
    (hΦ : Saddle.Tracks u T Φ) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (x : Point) :
    ((0 < (Φ t x s).1 ↔ 0 < x.1) ∧ ((Φ t x s).1 < 0 ↔ x.1 < 0) ∧
      ((Φ t x s).1 = 0 ↔ x.1 = 0)) ∧
    ((0 < (Φ t x s).2 ↔ 0 < x.2) ∧ ((Φ t x s).2 < 0 ↔ x.2 < 0) ∧
      ((Φ t x s).2 = 0 ↔ x.2 = 0)) := by
  obtain ⟨_,hL,hl⟩ := hm.separates h
  obtain ⟨hX,hXt⟩ := hΦ.1 t ht x
  have ht' := h.axis_distortion_of_unique hm.unique ho hL hl hX ht
  rw [hXt] at ht'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht'
  obtain ⟨k₁,k₂,k₃,k₄,k₅,k₆⟩ := h.axis_distortion_of_unique hm.unique ho hL hl hX hs
  exact ⟨same_sign k₁ h₁ k₃ h₃ k₅ h₅,same_sign k₂ h₂ k₄ h₄ k₆ h₆⟩

theorem carry_odd (hm : Enhanced m) (h : Closed m f T θ u) (ho : OddOdd f)
    (hΦ : Saddle.Tracks u T Φ) (hg : OddOdd g) (ht : t ∈ Icc 0 T) :
    OddOdd (carry Φ g t) := by
  have hflip (b : Bool) (x : Point) :
      carry Φ g t (axisFlip b x) = -carry Φ g t x := by
    rw [carry, label_flip hm h ho hΦ ht b]
    cases b
    · exact (hg _ _).2
    · exact (hg _ _).1
  exact fun x y => ⟨hflip true (x,y),hflip false (x,y)⟩

private theorem same_product_pos {a b : ℝ} (hp : 0 < a ↔ 0 < b) (hn : a < 0 ↔ b < 0)
    (h : b ≠ 0) : 0 < a*b := by
  rcases lt_or_gt_of_ne h with hb|hb
  · exact mul_pos_of_neg_of_neg (hn.mpr hb) hb
  · exact mul_pos (hp.mpr hb) hb

theorem carry_agrees (hm : Enhanced m) (h : Closed m f T θ u) (ho : OddOdd f)
    (hΦ : Saddle.Tracks u T Φ) (hg : agrees g) (ht : t ∈ Icc 0 T) :
    agrees (carry Φ g t) := by
  intro x
  by_cases h₁ : x.1 = 0
  · simp [h₁]
  by_cases h₂ : x.2 = 0
  · simp [h₂]
  let y := Φ t x 0
  obtain ⟨⟨hxp,hxn,_⟩,hyp,hyn,_⟩ := flow_sign hm h ho hΦ ht ⟨le_rfl,h.1.le⟩ x
  have hp : 0 < y.1*y.2*(x.1*x.2) :=
    (mul_pos (same_product_pos hxp hxn h₁) (same_product_pos hyp hyn h₂)).trans_eq
      (by unfold y; ring)
  change 0 ≤ x.1*x.2*g y
  apply nonneg_of_mul_nonneg_right _ hp
  exact (mul_nonneg (hg y) (sq_nonneg (x.1*x.2))).trans_eq (by ring)

theorem carry_symmetry (hm : Enhanced m) (h : Closed m f T θ u) (ho : OddOdd f)
    (hΦ : Saddle.Tracks u T Φ) (hg : OddOdd g) (ha : agrees g) (ht : t ∈ Icc 0 T) :
    OddOdd (carry Φ g t) ∧ agrees (carry Φ g t) :=
  ⟨carry_odd hm h ho hΦ hg ht,carry_agrees hm h ho hΦ ha ht⟩

end LogEuler.Plane.Rough.Insert
