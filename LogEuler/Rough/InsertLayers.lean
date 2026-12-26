/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertControl
import LogEuler.Rough.InsertBand
import LogEuler.Rough.InsertDistort
import LogEuler.Rough.InsertJetFlow
import LogEuler.Rough.InsertPieces
import LogEuler.Rough.InsertSymmetry
import LogEuler.Rough.InsertWind
import LogEuler.Plateau
import LogEuler.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform estimates for the second spatial jets of the transported layers. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {a T U S t η R L A B D : ℝ} {f g F : Field}
  {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {l N : ℕ}

/-- Stop at the earliest saturation of any of the three derivative bounds.
Only the open interval before that time enters the velocity estimate. -/
private theorem layer_boot {K : Set Point} (hK : IsCompact K)
    (hU : 0 < U) (hS : S ∈ Icc 0 U) (hT : U ≤ T)
    (hg : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 U ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 U ×ˢ univ))
    (hΦ : Saddle.Tracks v U Φ) (hL : 0 < L) (ha : 0 < a) (hB : 0 < B)
    (hA : a * exp (2^2*B*T) < A)
    (hz : ∀ s ∈ Icc 0 S, ∀ x ∉ K, θ s x = 0)
    (h₀ : Jets 2 L a (θ 0))
    (hm : ∀ s ∈ Ioo 0 U, material θ v s = 0)
    (hb : ∀ s ∈ Ioo 0 S, Jets 2 L A (θ s) → ∀ x ∈ K,
      ‖fderiv ℝ (v s) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 (v s) x‖ ≤ B*L) :
    ∀ s ∈ Icc 0 S, Jets 2 L A (θ s) := by
  let Ω := Icc 0 S ×ˢ K
  let bad := fun i : ℕ => {p : ℝ × Point | p ∈ Ω ∧
    A * L^i ≤ ‖iteratedFDeriv ℝ i (θ p.1) p.2‖}
  let E := ⋃ i ∈ Iic (2 : ℕ), bad i
  have hΩ : IsCompact Ω := isCompact_Icc.prod hK
  have hc : IsCompact E := by
    refine (finite_Iic _).isCompact_biUnion fun i _ => ?_
    have hs : Ω ⊆ Icc 0 U ×ˢ (univ : Set Point) :=
      prod_mono (Icc_subset_Icc_right hS.2) (subset_univ _)
    have hd := ((smooth_iterated_space hU hg i).continuousOn.mono hs).norm
    exact hΩ.of_isClosed_subset
      (hΩ.isClosed.isClosed_le continuousOn_const hd) (fun _ h => h.1)
  have bound (s : ℝ) (hs : s ∈ Icc 0 S) (hn : ∀ x, (s,x) ∉ E) :
      Jets 2 L A (θ s) := by
    intro i hi x
    by_cases hx : x ∈ K
    · exact le_of_not_ge fun he => hn x (mem_biUnion hi ⟨⟨hs,hx⟩,he⟩)
    have he : θ s =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hz s hs y hy
    have hpos := (mul_pos ha (exp_pos _)).trans hA
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity
  by_cases hn : E.Nonempty
  · obtain ⟨⟨r,x⟩,hr,hmin⟩ := hc.exists_isMinOn hn continuous_fst.continuousOn
    obtain ⟨i,hi,⟨hr,hx⟩,hbad⟩ := mem_iUnion₂.mp hr
    change r ∈ Icc 0 S at hr
    have hrU := hr.2.trans hS.2
    have hrT := hrU.trans hT
    have hgap : a * exp (2^2*B*r) < A :=
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hrT (by positivity))) ha.le).trans_lt hA
    have hj : Jets 2 L (a * exp (2^2*B*r)) (θ r) := by
      rcases hr.1.eq_or_lt with he|hp
      · simpa only [← he,mul_zero,exp_zero,mul_one] using h₀
      have hflow := jet_flow_explicit 2 hp hrU hg hv hΦ hL ha.le (le_refl (0:ℝ))
        hB.le hK (fun s hs => hz s (Icc_subset_Icc_right hr.2 hs)) h₀
      have hjet := hflow (by
        intro s hs b hb' _ y hy
        have hs' : s ∈ Ioo 0 S := ⟨hs.1,hs.2.trans_le hr.2⟩
        have hJ := bound s (Ioo_subset_Icc_self hs') fun z hz' =>
          hs.2.not_ge (hmin (a := (s,z)) hz')
        obtain ⟨h₁,h₂⟩ := hb s hs' hJ y hy
        constructor
        · intro j hj hj'
          interval_cases j
          · simpa only [norm_iteratedFDeriv_one,Nat.sub_self,pow_zero,mul_one] using h₁
          · simpa only [show 2 - 1 = (1:ℕ) by decide,pow_one] using h₂
        intro j _
        rw [hm s ⟨hs.1,hs.2.trans_le hrU⟩,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
        positivity) r (right_mem_Icc.mpr hp.le)
      simpa only [zero_mul,add_zero] using hjet
    exact False.elim (hbad.not_gt ((hj i hi x).trans_lt
      (mul_lt_mul_of_pos_right hgap (pow_pos hL _))))
  exact fun s hs => bound s hs (fun _ h => hn ⟨_,h⟩)

private theorem layer_compact (R : ℝ) (hL : 0 < L) :
    IsCompact {x | ringAt R L x} := by
  refine (isCompact_closedBall (0 : Point) (R/L)).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc (a := R⁻¹) (b := R)).preimage
      (show Continuous (fun x : Point => L*‖x‖) from continuous_const.mul continuous_norm)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hL, mul_comm]
  exact hx.2

private theorem layer_ring (h : Trial m T f g u U S ψ v Φ)
    (hd : Distort Φ S D) (hD : 1 ≤ D) (hL : 0 < L)
    (hr : Ring 2 L F) (ht : t ∈ Icc 0 S) : Ring (2*D) L (carry Φ F t) := by
  intro x hx
  have hD' := zero_lt_one.trans_le hD
  have hz : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr h.2.2.1.1
  obtain ⟨h₁,h₂⟩ := hr (Φ t x 0) hx
  have hlo := mul_le_mul_of_nonneg_left (hd t ht 0 hz x) hL.le
  have hhi := hd 0 hz t ht (Φ t x 0)
  rw [h.tracks.2.1 t (h.hU ht) 0 (h.hU hz) t (h.hU ht) x,
    (h.tracks.1 t (h.hU ht) x).2] at hhi
  constructor
  · rw [← one_div, div_le_iff₀ (by positivity)]
    linarith only [h₁,hlo]
  linarith only [mul_le_mul_of_nonneg_left hhi hL.le,
    mul_le_mul_of_nonneg_right h₂ hD'.le]

private theorem split_hess {q : Field} {w : VectorField} {G : ℕ → Field}
    {j : ℕ} {x : Point} (hm : Enhanced m) (hp : Rapid q) (hw : Velocity m q w)
    (hg : ∀ i < N, Rapid (G i)) (hj : j < N)
    (hB : Jets 2 1 B (wind m (q - ∑ i ∈ Finset.range N, G i)))
    (hL : 1 ≤ L) (hb : 0 < B) (hA : 0 < A)
    (hc : ∀ i < N, i ≠ j →
      ‖iteratedFDeriv ℝ 2 (wind m (G i)) x‖ ≤ A * (N:ℝ)⁻¹ * L)
    (hs : ‖iteratedFDeriv ℝ 2 (wind m (G j)) x‖ ≤ L) :
    ‖iteratedFDeriv ℝ 2 w x‖ ≤ (B + (1+A))*L := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hsum : Rapid (∑ i ∈ Finset.range N, G i) := by
    have hz : Rapid 0 := by simpa using hp.sub hp
    clear hB hc hs hj hn
    induction N with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty] using hz
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simpa only [zero_sub,sub_neg_eq_add] using
        (ih fun i hi => hg i (Nat.lt_succ_of_lt hi)).sub (hz.sub (hg k (Nat.lt_succ_self _)))
  have he : w = wind m (q - ∑ i ∈ Finset.range N, G i) +
      wind m (∑ i ∈ Finset.range N, G i) := by
    rw [wind_sub hm hp hsum, sub_add_cancel, wind_eq hw]
  rw [he,iteratedFDeriv_add ((wind_smooth hm (hp.sub hsum)).of_le (by simp))
    ((wind_smooth hm hsum).of_le (by simp)),Pi.add_apply]
  apply (norm_add_le _ _).trans
  rw [add_mul]
  refine add_le_add ?_ ?_
  · exact (hB 2 le_rfl x).trans (by simpa using le_mul_of_one_le_right hb.le hL)
  rw [wind_sum hm hg,iteratedFDeriv_sum_apply
    (fun i hi => ((wind_smooth hm (hg i (Finset.mem_range.mp hi))).of_le
      (by simp)).contDiffAt)]
  apply (norm_sum_le _ _).trans
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj),add_mul,one_mul]
  refine add_le_add hs ?_
  let c := A*(N:ℝ)⁻¹*L
  have hpos : 0 ≤ c := by
    have := zero_lt_one.trans_le hL
    unfold c
    positivity
  calc
    _ ≤ ∑ _i ∈ (Finset.range N).erase j, c := Finset.sum_le_sum fun i hi =>
      hc i (Finset.mem_range.mp (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1
    _ ≤ ∑ _i ∈ Finset.range N, c := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) (fun _ _ _ => hpos)
    _ = A * L := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      unfold c
      field_simp

/-- The common flow changes the radii of the layers by a fixed factor. At each
layer the sum of the Hessians from all other layers costs only the observation
scale, by the transported amplitude estimate. The self term costs an extra
factor proportional to the bootstrap constant divided by the number of layers. -/
theorem Exterior.bands (he : Exterior m T f θ u) (hm : Enhanced m)
    (ht : Template η F) (hη : η ∈ Ioc 0 1) (hw : SmoothAway m a T f F θ u) :
    ∃ R A : ℝ, 1 ≤ R ∧ 0 < A ∧ BoundedBands m T f F u R A := by
  obtain ⟨D,hD,hd⟩ := he.distortion hm
  let R := 2*D
  have hR : 1 ≤ R := by unfold R; linarith
  obtain ⟨B,hB,hb⟩ := hw
  obtain ⟨P,hP,hp⟩ := he.gradient_bound hm
  obtain ⟨C,hC,hc⟩ := ht.produce_jets hm 2
  obtain ⟨K,hK,H,_,hk⟩ := hm.cross_hess hR
  obtain ⟨W,hW,hw⟩ := hm.speed_jets hR
  obtain ⟨Z,hz⟩ := eventually_atTop.mp hw
  let M := max P (B + (1+K*C))
  have hM : 0 < M := hP.trans_le (le_max_left _ _)
  let A := C * exp (2^2*M*T) + 1
  have hA : 0 < A := by unfold A; positivity
  refine ⟨R,A,hR,hA,?_⟩
  have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_gt_atTop (0:ℕ),htend.eventually (eventually_gt_atTop 4),
    htend.eventually (eventually_ge_atTop (16*R^2)),hb 2 1 zero_lt_one] with l hl hl4 hgap hb'
  filter_upwards [eventually_gt_atTop (0:ℕ),he.pieces ht hη hl hl4,hb',
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (W*A)),
    (scale_tendsto hl).eventually (eventually_ge_atTop (max H Z))] with N hN hpieces hext hNA hscale
  intro U S ψ v Φ h
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hni := inv_pos.mpr hn
  have hs (i : ℕ) : max H Z ≤ scale l N i :=
    hscale.trans (scale_mono l N (Nat.zero_le i))
  have hsep (i j : ℕ) (hij : i < j) : 16*R^2*scale l N i ≤ scale l N j :=
    (mul_le_mul_of_nonneg_right hgap (scale_pos l N i).le).trans (scale_lower l N hij)
  have ho := (ht.packet (l := l) hm hη.1 hη.2 hN).2.1
  have hall : OddOdd (f + packet m F l N) := by
    intro x y
    constructor <;> simp only [Pi.add_apply,(he.odd x y).1,(he.odd x y).2,(ho x y).1,
      (ho x y).2,neg_add]
  have hdist := hd h ho
  have hpatch (i : ℕ) := ht.produce hm hη.1 hη.2 hni (scale_pos l N i)
  have hring (i : ℕ) (s : ℝ) (hs : s ∈ Icc 0 S) :
      Ring R (scale l N i) (band m F l N Φ i s) :=
    layer_ring h hdist hD (scale_pos l N i) (hpatch i).2.2.2.1 hs
  have hsmooth (i : ℕ) (hi : i < N) :=
    carry_smooth h.1 h.tracks (g := patch m F l N i) (hpieces.2.1 i hi)
  have hr (s : ℝ) (hs : s ∈ Icc 0 S) (i : ℕ) (hi : i < N) :
      Rapid (band m F l N Φ i s) := by
    refine rapid_of_smooth_compact (smooth_time_slice (hsmooth i hi).1 (h.hU hs))
      (HasCompactSupport.of_support_subset_isCompact (layer_compact R (scale_pos l N i)) ?_)
    exact fun x hx => hring i s hs x hx
  have hamp (s : ℝ) (i : ℕ) (y : Point) :
      |band m F l N Φ i s y| ≤ cost m (C*(N:ℝ)⁻¹) (scale l N i) := by
    have ha := hc (scale_pos l N i) hni 0 (by decide) (Φ s y 0)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one] at ha
    exact ha
  intro t ht' j hj
  obtain ⟨hodd,hagree⟩ := carry_symmetry hm h.1 hall h.tracks
    (hpatch j).2.1 (hpatch j).2.2.1 (h.hU ht')
  refine ⟨hr t ht' j hj,hodd,hagree,hring j t ht',?_⟩
  let L := scale l N j
  have hL : 0 < L := scale_pos l N j
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have h₀ : Jets 2 L (cost m (C*(N:ℝ)⁻¹) L) (band m F l N Φ j 0) := by
    rw [band,carry_zero h.tracks h.1.1]
    exact hc hL hni
  have hgapA : cost m (C*(N:ℝ)⁻¹) L * exp (2^2*M*T) < cost m (A*(N:ℝ)⁻¹) L := by
    unfold cost
    rw [div_mul_eq_mul_div]
    apply (div_lt_div_iff_of_pos_right (hm.slow.1 _ hL)).mpr
    unfold A
    linarith only [hni]
  refine layer_boot (layer_compact R hL) h.1.1 h.2.2.1 h.2.1 (hsmooth j hj).1
    h.1.2.2.2.1 h.tracks hL (cost_pos hm (mul_pos hC hni) hL) hM hgapA
    (fun s hs x hx => by_contra fun hn => hx (hring j s hs x hn)) h₀
    (hsmooth j hj).2 ?_ t ht'
  intro s hs' hjet x hx
  have hss := Ioo_subset_Icc_self hs'
  refine ⟨(hp h s ⟨hs'.1,hs'.2.le⟩ x).trans (le_max_left _ _),?_⟩
  have hw' : Jets 2 1 B (wind m (ψ s - ∑ i ∈ Finset.range N, band m F l N Φ i s)) := by
    rw [h.split hss,group,add_sub_cancel_right]
    exact (hext h s hss).2.2.2.2
  have hv := (h.1.2.2.2.2.2 s (h.hU hss)).2.1
  refine (split_hess hm (h.1.rapid_at (h.hU hss)) hv (hr s hss) hj hw' hL1 hB
    (mul_pos hK hC) ?_ ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le)
  · intro i hi hij
    have hsep' : 16*R^2*scale l N i ≤ L ∨ 16*R^2*L ≤ scale l N i :=
      (lt_or_gt_of_ne hij).imp (hsep i j) (hsep j i)
    have hri := hr s hss i hi
    have hi' := hk _ (max_le_iff.mp (hs i)).1 _ (max_le_iff.mp (hs j)).1 hsep'
      (mul_pos hC hni) hri (hring i s hss) (wind_velocity hm hri) (hamp s i) x hx
    exact hi'.trans_eq (by rw [← mul_assoc])
  · have hrj := hr s hss j hj
    have hj' := hz L (max_le_iff.mp (hs j)).2 (mul_pos hA hni) hrj
      (fun y hy => (hring j s hss y hy).2) (wind_velocity hm hrj) hjet 2 le_rfl x
    calc
      _ ≤ W*(A*(N:ℝ)⁻¹)/L * L^2 := hj'
      _ = (W*A/(N:ℝ))*L := by field_simp
      _ ≤ L := mul_le_of_le_one_left hL.le ((div_le_one hn).mpr hNA)

end LogEuler.Plane.Rough.Insert
