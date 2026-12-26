/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Tools
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Geometry and linearization of a smooth Euler shell. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

theorem Shell.annulus {f : Field} (hf : Shell f) :
    ∃ R : ℝ, 1 ≤ R ∧ Annulus f R := by
  obtain ⟨K,hK⟩ := hf.2.2.1.isCompact.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨r,hr,hzero⟩ := hf.2.2.2
  let R := max 1 (max K (1/r))
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨R,hR,?_⟩
  intro z hz
  have hl : r ≤ ‖z‖ := le_of_not_ge fun he => hz (hzero z he)
  have hin : 1/r ≤ R := (le_max_right K _).trans (le_max_right 1 _)
  have hout : K ≤ R := (le_max_left K _).trans (le_max_right 1 _)
  refine ⟨?_,(hK z (subset_tsupport f hz)).trans hout⟩
  calc
    1 = 1/r*r := (div_mul_cancel₀ _ hr.ne').symm
    _ ≤ R*‖z‖ := mul_le_mul hin hl hr.le (zero_le_one.trans hR)

theorem Shell.addShell {f F : Field} (hf : Shell f) (hF : Shell F)
    {L : ℝ} (hL : 0 < L) (c : ℝ) : Shell (Pulse.addShell f F c L) := by
  have hscale : ContDiff ℝ ∞ (fun x : Point => L • x) := by fun_prop
  have hd : ContDiff ℝ ∞ (Pulse.addShell f F c L) :=
    hf.1.1.add (contDiff_const.mul (hF.1.1.comp hscale))
  have hc : HasCompactSupport (Pulse.addShell f F c L) := by
    obtain ⟨R,_,hr⟩ := hf.annulus
    obtain ⟨S,_,hs⟩ := hF.annulus
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Point) (max R (S/L)))
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h : f z = 0
    · have hn : F (L • z) ≠ 0 := by
        intro he
        exact hz (by simp [Pulse.addShell,h,he])
      have hb := (hs _ hn).2
      rw [norm_smul, Real.norm_of_nonneg hL.le] at hb
      exact le_max_of_le_right ((le_div_iff₀ hL).mpr (by rwa [mul_comm]))
    · exact le_max_of_le_left (hr _ h).2
  refine ⟨rapid_of_smooth_compact hd hc, ?_, hc, ?_⟩
  · intro x y
    simp only [Pulse.addShell, Prod.smul_mk, smul_eq_mul, mul_neg,
      (hf.2.1 x y).1, (hf.2.1 x y).2, (hF.2.1 (L*x) (L*y)).1, (hF.2.1 (L*x) (L*y)).2]
    constructor <;> ring
  obtain ⟨r,hr,hf₀⟩ := hf.2.2.2
  obtain ⟨s,hs,hF₀⟩ := hF.2.2.2
  refine ⟨min r (s/L), lt_min hr (div_pos hs hL), ?_⟩
  intro z hz
  have he : ‖L • z‖ ≤ s := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, mul_comm]
    exact (le_div_iff₀ hL).mp (hz.trans (min_le_right _ _))
  simp [Pulse.addShell, hf₀ z (hz.trans (min_le_left _ _)), hF₀ _ he]

variable {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}

private theorem velocity_diff (h : Closed (doublePower 0) f T θ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Differentiable ℝ (u t) :=
  ((h.2.2.2.2.2 t ht).2.1.smooth_of_bound (SymbolBound.doublePower_bound le_rfl)
    (h.rapid_at ht).moments).differentiable (by simp)

private theorem shell_of_annulus {R : ℝ} (hf : Rapid f) (ho : OddOdd f)
    (hR : 1 ≤ R) (ha : Annulus f R) : Shell f := by
  have hr := zero_lt_one.trans_le hR
  refine ⟨hf,ho,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Point) R)
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ha z hz).2
  refine ⟨(1/2)/R, by positivity, ?_⟩
  intro z hz
  by_contra hn
  have hle := (le_div_iff₀ hr).mp hz
  linarith [(ha z hn).1]

/-- A cap of one on the accumulated Lipschitz bound permits a factor of
at most three in both directions along a characteristic. -/
theorem transport : ShellTransport := by
  intro f T θ u B R ho h hB hBT hc hR ha t ht
  have hb := zero_le_one.trans hB
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) (x y : Point) :
      ‖u s x - u s y‖ ≤ B * ‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => velocity_diff h hs z) (fun z _ => hc s hs z)
      (mem_univ y) (mem_univ x)
  have hzero : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun _ : ℝ => (0:Point)) (u s 0) (Icc 0 T) s := by
    intro s hs
    rw [h.stagnation euler_theory.1.1 ho hs]
    exact hasDerivWithinAt_const _ _ _
  have he : exp (B*t) ≤ 3 :=
    (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left ht.2 hb).trans hBT)).trans
      Real.exp_one_lt_three.le
  have ht0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,h.1.le⟩
  have hA : Annulus (θ t) (3*R) := by
    intro z hz
    obtain ⟨X,hx,hd⟩ := h.path_deriv hb hu ht z
    have hX : Characteristic u T X :=
      ⟨HasDerivWithinAt.continuousOn hd, fun s hs =>
        (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩
    have hne : f (X 0) ≠ 0 := by rwa [← h.conserved hX ht, hx]
    have h₁ := path_distance hu hd (Y := fun _ => 0) hzero ht ht0
    have h₂ := path_distance hu hd (Y := fun _ => 0) hzero ht0 ht
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg ht.1, hx] at h₁ h₂
    obtain ⟨hin,hout⟩ := ha _ hne
    constructor
    · refine hin.trans ?_
      calc
        _ ≤ R * (3*‖z‖) := mul_le_mul_of_nonneg_left
          (h₁.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (zero_le_one.trans hR)
        _ = _ := by ring
    · exact h₂.trans (mul_le_mul he hout (norm_nonneg _) (by norm_num))
  exact ⟨shell_of_annulus (h.rapid_at ht) (h.parity euler_theory.1.1 ho ht).1
    (by linarith : 1 ≤ 3*R) hA, hA⟩

/-- The axes force the off-diagonal derivatives to vanish. Incompressibility
then determines the second diagonal entry from the first one. -/
theorem diag (ho : OddOdd f) (h : Closed (doublePower 0) f T θ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Point) :
    fderiv ℝ (u t) 0 x = driftLin (rate (u t)) x := by
  let D := fderiv ℝ (u t) 0
  have hd : HasFDerivAt (u t) D 0 := (velocity_diff h ht 0).hasFDerivAt
  have h₁ : (D (1,0)).2 = 0 := by
    have hh : HasDerivAt (fun r : ℝ => u t (r,0)) (D (1,0)) 0 :=
      hd.comp_hasDerivAt (f := fun r : ℝ => (r,0)) 0
        ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ _))
    have hh' : HasDerivAt (fun r : ℝ => (u t (r,0)).2) (D (1,0)).2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hh
    rw [show (fun r : ℝ => (u t (r,0)).2) = fun _ => 0 from
      funext fun r => (h.axes euler_theory.1.1 ho ht r).2] at hh'
    exact hh'.unique (hasDerivAt_const _ _)
  have h₂ : (D (0,1)).1 = 0 := by
    have hh : HasDerivAt (fun r : ℝ => u t (0,r)) (D (0,1)) 0 :=
      hd.comp_hasDerivAt (f := fun r : ℝ => (0,r)) 0
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0:ℝ)))
    have hh' : HasDerivAt (fun r : ℝ => (u t (0,r)).1) (D (0,1)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hh
    rw [show (fun r : ℝ => (u t (0,r)).1) = fun _ => 0 from
      funext fun r => (h.axes euler_theory.1.1 ho ht r).1] at hh'
    exact hh'.unique (hasDerivAt_const _ _)
  have ht' : (D (1,0)).1 + (D (0,1)).2 = 0 :=
    (h.2.2.2.2.2 t ht).2.1.divergence_of_bound (SymbolBound.doublePower_bound le_rfl)
      (h.rapid_at ht).moments 0
  have h₃ : (D (0,1)).2 = -(D (1,0)).1 := by linarith
  have he : D x = x.1 • D (1,0) + x.2 • D (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  change D x = (-(-(D (1,0)).1) * x.1, -(D (1,0)).1 * x.2)
  rw [he]
  ext <;> simp [h₁,h₂,h₃] <;> ring

/-- Restrict the space-time differential to spatial vectors. This also
works at the two time faces where the time derivative is one-sided. -/
private theorem velocity_jet (h : Closed (doublePower 0) f T θ u) :
    ContinuousOn (fun p : ℝ × Point => fderiv ℝ (u p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have hd := h.2.2.2.1.continuousOn_fderivWithin
    ((uniqueDiffOn_Icc h.1).prod uniqueDiffOn_univ) (by simp)
  refine (hd.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ Point))).congr ?_
  rintro ⟨t, x⟩ hp
  have hs := ((h.2.2.2.1.differentiableOn (by simp)) (t,x) hp).hasFDerivWithinAt
  exact (hs.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    (Eventually.of_forall fun y => ⟨hp.1, mem_univ y⟩)).fderiv

theorem cont_rate (h : Closed (doublePower 0) f T θ u) :
    ContinuousOn (fun t => rate (u t)) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => fderiv ℝ (u t) 0) (Icc 0 T) :=
    (velocity_jet h).comp' (f := fun t => (t,0)) (by fun_prop) (fun _ ht => ⟨ht, mem_univ _⟩)
  exact (hc.clm_apply (continuousOn_const (c := ((1,0) : Point)))).fst.neg

theorem tangent : Tangent := by
  intro f T θ u hf h ε hε
  have hc := (isCompact_Icc.prod (isCompact_closedBall (0:Point) 1)).uniformContinuousOn_of_continuous
    ((velocity_jet h).mono (prod_mono (Subset.refl _) (subset_univ _)))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  let r := min 1 (δ/2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hδ)
  refine ⟨r,hr,?_⟩
  intro t ht x hx
  have hb (z : Point) (hz : z ∈ Metric.closedBall (0:Point) r) :
      ‖fderiv ℝ (u t) z - fderiv ℝ (u t) 0‖ ≤ ε := by
    have hz' : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
    have hb₀ : (0 : Point) ∈ Metric.closedBall (0:Point) 1 := by simp
    have hbz := mem_closedBall_zero_iff.mpr (hz'.trans (min_le_left 1 (δ/2)))
    have hd' : dist (t,z) (t,(0:Point)) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      exact (hz'.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    rw [← dist_eq_norm]
    exact (hd (t,z) ⟨ht,hbz⟩ (t,0) ⟨ht,hb₀⟩ hd').le
  have he := (convex_closedBall (0:Point) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => velocity_diff h ht z) hb
    (Metric.mem_closedBall_self hr.le) (mem_closedBall_zero_iff.mpr hx)
  rw [h.stagnation euler_theory.1.1 hf.2.1 ht, sub_zero, sub_zero, diag hf.2.1 h ht] at he
  exact he

end LogEuler.Plane.Pulse
