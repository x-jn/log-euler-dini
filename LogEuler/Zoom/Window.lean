/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Tiny
public import LogEuler.Zoom.Uniform
public import LogEuler.Zoom.EnergyUniform
public import LogEuler.Pulse.Propagation

/-! Control of critical norms throughout the early increase, with a prescribed continuation horizon. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {f : Field} {L ε : ℝ}

theorem shrink_shell (hf : Pulse.Shell f) (hp : 0 < L) (ht : Tiny ε (shrink m L f)) :
    Pulse.Shell (shrink m L f) := by
  obtain ⟨h,ho,-,r,hr,hgap⟩ := hf
  refine ⟨rapid_shrink hp h,?_,?_,r/L,by positivity,?_⟩
  · intro a b
    simp only [shrink, Prod.smul_mk, smul_eq_mul, mul_neg]
    simp only [(ho (L*a) (L*b)).1,(ho (L*a) (L*b)).2,neg_div, and_self]
  · apply (isCompact_closedBall (0:Point) ε).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt fun he => hx (ht.1 _ he.le)
  · intro z hz
    rw [shrink, hgap (L • z) (by
      rw [norm_smul,Real.norm_of_nonneg hp.le,mul_comm]
      exact (le_div_iff₀ hp).mp hz), zero_div]

/-- The cap controls the rescaled scalar gradient energy. A separate
frequency estimate absorbs the high-frequency tail of the symbol. -/
theorem window (hslow : Higher.Slowly m) (hi : Tendsto m atTop atTop)
    (hb : ∀ L : ℝ, 0 < L → SymbolBound (normalized m L)) (hm : MassSpeed m)
    (hs : Speed m) (hsd : Shadows m) : Window m := by
  intro S ε B hS he hB
  obtain ⟨K,hK,hprop⟩ := Pulse.propagation
  let D := 4*(2*π)^2
  have hD : 0 < D := by unfold D; positivity
  let a := ε/2 / (D*K)
  have ha : 0 < a := by unfold a; positivity
  let r := ε/32
  have hr : 0 < r := by unfold r; positivity
  have hre : r * 32 = ε := div_mul_cancel₀ _ (by norm_num)
  obtain ⟨f,θ,u,T,hf,h,ht,hbT,hE,hsmall,hcap,x,hx⟩ := prepare hS hr hB ha
  obtain ⟨hamp,hcurl⟩ := reference_small h (half_pos hr) hsmall
  obtain ⟨R,A,hR,hA,hu⟩ := uniform_jets h hf hb hm hs
  let δ := min 1 r / 2
  have hd : 0 < δ := half_pos (lt_min zero_lt_one hr)
  have hd' : δ < 1 := (half_lt_self (lt_min zero_lt_one hr)).trans_le (min_le_left _ _)
  have he' : δ ≤ r/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨L,hL,hL',hj,hδ,hjet,hmod,hener⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop (A/ε)).and (hu.and ((hsd h hf.2.2.1 δ hd).and
      ((tiny hi he R A).and ((small_mod hslow (by positivity : 0 < 2*(r/2)) hA).and
        (energy_uniform hslow hR hA (half_pos he)))))))).exists
  obtain ⟨η,v,hsol,hclose⟩ := hδ
  have hn := (dilation hL (hslow.1 L hL)).mp hsol
  have hz := hj hn (fun t ht' x => (hclose t ht' x).2.2.1.trans hd'.le)
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS.le⟩
  have hT : T ∈ Icc 0 S := ⟨ht.1.le,ht.2.le⟩
  have hv (s : ℝ) (hs' : s ∈ Icc 0 S) : Differentiable ℝ (v s) :=
    ((hn.2.2.2.2.2 s hs').2.1.smooth_of_bound (hb L hL)
      (hn.rapid_at hs').moments).differentiable (by simp)
  have tv (t : ℝ) (hs' : t ∈ Icc 0 S) :=
    hjet (hn.rapid_at hs') (hz t hs').1 (hz t hs').2.1
  have cv : Pulse.Cap v T (B+2) := by
    intro s hs' y
    have hc := (hclose s (Icc_subset_Icc_right ht.2.le hs') y).2.2.2
    linarith only [hc,hcap s hs' y,hd',
      norm_sub_norm_le (fderiv ℝ (v s) y) (fderiv ℝ (u s) y)]
  have htin : Tiny ε (shrink m L f) := hn.2.1 ▸ tv 0 h0
  refine ⟨shrink m L f,_,_,T,shrink_shell hf hL htin,hsol,ht,
    hbT.trans_le ((min_le_right _ _).trans (by linarith only [hre,hr])),?_,?_,?_,?_,L⁻¹ • x,?_⟩
  · intro t hs'
    obtain ⟨hsum,hsize⟩ := hmod (hn.rapid_at hs')
      ((hn.bound_iff hs' (by positivity : 0 ≤ 2*(r/2))).mpr hamp)
      (fun z => by simpa only [norm_iteratedFDeriv_one] using
        (hz t hs').2.1 1 (by decide) z)
    refine ⟨tv t hs',fun y => ?_,fun y => ?_,hsum,
      hsize.trans (by linarith only [hre,hr]),?_⟩
    · rw [reduceV,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ L⁻¹),
        ← div_eq_inv_mul,div_le_iff₀ hL,mul_comm]
      exact ((hz t hs').2.2 _).trans ((div_le_iff₀ he).mp hL')
    · rw [curl_dilated hL (hv t hs')]
      have hdif := curl_diff (hclose t hs' (L • y)).2.2.2
      have hh := hcurl t hs' (L • y)
      rw [abs_le] at hdif hh ⊢
      constructor <;> linarith only [hdif.1,hdif.2,hh.1,hh.2,he',hre,hr]
    · intro hm'
      subst m
      obtain ⟨hh,hh'⟩ := single_dini _ hsum
      exact ⟨hh,by linarith only [hh',hsize,hre,hr]⟩
  · intro y
    rw [deriv_reduceV hL (hv 0 h0)]
    linarith only [(hclose 0 h0 (L • y)).2.2.2,hsmall (L • y),he',hre,hr,
      norm_sub_norm_le (fderiv ℝ (v 0) (L • y)) (fderiv ℝ (u 0) (L • y))]
  · intro s hs' y
    rw [deriv_reduceV hL (hv s (Icc_subset_Icc_right ht.2.le hs'))]
    exact cv s hs' _
  · intro s hs'
    have hsS := Icc_subset_Icc_right ht.2.le hs'
    have hI := hprop (hb L hL) hf (hn.restrict ht.1 ht.2.le)
      (by linarith : 1 ≤ B+2) (hbT.le.trans (min_le_left _ _)) cv s hs'
    have hJ := hener (hn.rapid_at hsS) (hz s hsS).1 ((hz s hsS).2.1 2 le_rfl)
    rw [gradFinite_shrink m hL,gradEnergy_shrink m hL]
    refine ⟨gradFinite_normalized hslow (hn.rapid_at hsS) hL,hJ.trans ?_⟩
    calc
      _ ≤ D*(K*a)+ε/2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left
          (hI.trans (mul_le_mul_of_nonneg_left hE hK.le)) hD.le) _
      _ = ε := by unfold a; field_simp; ring
  · rw [deriv_reduceV hL (hv T hT),smul_inv_smul₀ hL.ne']
    have hw := (hclose T hT x).2.2.2
    rw [norm_sub_rev] at hw
    linarith only [hw,hx,hd',norm_sub_norm_le (fderiv ℝ (u T) x) (fderiv ℝ (v T) x)]

variable {p : ℝ}

theorem log_window (hp : 0 < p) : Window (logPower p) :=
  window (Higher.log_slow hp) (log_infty hp) (log_bound hp)
    (log_mass hp) (log_speed hp) (log_shadow hp)

theorem double_window (hp : 0 < p) : Window (doublePower p) :=
  window (Higher.double_slow hp) (double_infty hp) (double_bound hp)
    (double_mass hp) (double_speed hp) (double_shadow hp)

end LogEuler.Plane.Zoom
