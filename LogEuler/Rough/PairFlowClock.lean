/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ModBasic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Comparison for a family of trajectory differences

An explicit positive Osgood supersolution provides a fixed margin at
the initial time. A common coarse bound on the speeds propagates that
margin over one step. Finite induction avoids taking a maximum over
the unbounded set of labels.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal
namespace LogEuler.Plane.Rough

variable {K E T M : ℝ}

def pairRate (K D : ℝ) : ℝ :=
  K * D * (exp 1 + log (1/D)) * log (exp 1 + log (1/D))

/-- The barrier can be chosen below any prescribed positive terminal scale. -/
theorem pair_clock (hK : 0 ≤ K) (hE : 0 < E) (T : ℝ) :
    ∃ d : ℝ → ℝ, Continuous d ∧ Monotone d ∧
      (∀ t, 0 < d t) ∧ (∀ t ≤ T, d t ≤ E) ∧
      ∀ t, HasDerivAt d (pairRate K (d t)) t := by
  let y := fun t => K * (T-t) + (exp 1 - log E)
  let w := fun t => exp (exp (y t))
  let d := fun t => exp (exp 1 - w t)
  have hd : Monotone d := by
    intro s t hst
    apply exp_le_exp.mpr
    exact sub_le_sub_left (exp_le_exp.mpr (exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hst T) hK) le_rfl))) _
  refine ⟨d, by unfold d w y; fun_prop, hd, fun _ => exp_pos _, ?_, ?_⟩
  · intro t ht
    refine (hd ht).trans ?_
    have he : exp 1 - log E ≤ w T := by
      have hy : y T = exp 1 - log E := by simp [y]
      unfold w
      rw [hy]
      linarith only [add_one_le_exp (exp 1 - log E), add_one_le_exp (exp (exp 1 - log E))]
    change exp (exp 1 - w T) ≤ E
    exact (exp_le_exp.mpr (show exp 1 - w T ≤ log E by linarith)).trans_eq (exp_log hE)
  · intro t
    have hy : HasDerivAt y (-K) t := by
      simpa only [neg_mul, mul_neg, mul_one] using
        ((((hasDerivAt_id' t).const_sub T).const_mul K).add_const (exp 1 - log E))
    have hw : HasDerivAt w (exp (exp (y t)) * (exp (y t) * (-K))) t := hy.exp.exp
    have he : exp 1 + log (1/d t) = w t := by
      unfold d
      rw [one_div,log_inv,log_exp]
      ring
    rw [pairRate,he]
    convert (hw.const_sub (exp 1)).exp using 1
    unfold d w
    rw [log_exp]
    ring

private theorem comparison {s t : ℝ} {Y V : ℝ → Point} {d q : ℝ → ℝ}
    (hst : s ≤ t) (hc : ContinuousOn Y (Icc s t))
    (hv : ∀ r ∈ Ioo s t, HasDerivAt Y (V r) r)
    (hd : ContinuousOn d (Icc s t))
    (hq : ∀ r ∈ Ioo s t, HasDerivAt d (q r) r)
    (hb : ∀ r ∈ Ioo s t, ‖V r‖ ≤ q r) :
    ‖Y t - Y s‖ ≤ d t - d s := by
  rcases hst.eq_or_lt with rfl | ht
  · simp
  obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (Y t - Y s)
  have he' : l (Y t - Y s) = ‖Y t - Y s‖ := by simpa using he
  rw [map_sub] at he'
  let F := fun r => l (Y r) - d r
  let G := fun r => l (V r) - q r
  have hF : ContinuousOn F (Icc s t) :=
    (l.continuous.comp_continuousOn hc).sub hd
  have hG (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivAt F (G r) r := by
    have hh : HasDerivAt (fun τ => l (Y τ)) (l (V r)) r :=
      l.hasFDerivAt.comp_hasDerivAt (l := l) (l' := l) r (hv r hr)
    exact hh.sub (hq r hr)
  obtain ⟨r,hr,hr'⟩ := exists_hasDerivAt_eq_slope F G ht hF hG
  have hg : G r ≤ 0 := by
    have hg : |l (V r)| ≤ ‖V r‖ := by simpa using l.le_of_opNorm_le hl (V r)
    exact sub_nonpos.mpr ((le_abs_self _).trans (hg.trans (hb r hr)))
  have hdiff : F t - F s ≤ 0 := by
    rw [← (eq_div_iff (sub_ne_zero.mpr ht.ne')).mp hr']
    exact mul_nonpos_of_nonpos_of_nonneg hg (sub_nonneg.mpr ht.le)
  unfold F at hdiff
  linarith only [hdiff,he']

/-- The fine derivative bound is needed only when every label is under
the barrier. A uniform coarse speed bound suffices at all other times. -/
theorem pair_barrier {d : ℝ → ℝ} {Y V : Point → ℝ → Point}
    (hM : 0 < M) (h0 : 0 < d 0) (hd : Continuous d) (hm : Monotone d)
    (hq : ∀ t, HasDerivAt d (pairRate K (d t)) t)
    (hy : ∀ x, Y x 0 = 0) (hc : ∀ x, ContinuousOn (Y x) (Icc 0 T))
    (hv : ∀ x, ∀ t ∈ Ioo 0 T, HasDerivAt (Y x) (V x t) t)
    (hcoarse : ∀ t ∈ Ioo 0 T, ∀ x, ‖V x t‖ ≤ M)
    (hfine : ∀ t ∈ Ioo 0 T, (∀ x, ‖Y x t‖ ≤ d t) → ∀ x, ‖V x t‖ ≤ pairRate K (d t)) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖Y x t‖ ≤ d t := by
  let Δ := d 0 / M
  have hΔ : 0 < Δ := div_pos h0 hM
  have hstep : M * Δ = d 0 := mul_div_cancel₀ _ hM.ne'
  have hgap (s : ℝ) (hs : s ∈ Icc 0 T)
      (hall : ∀ r ∈ Icc 0 s, ∀ x, ‖Y x r‖ ≤ d r) (x : Point) :
      ‖Y x s‖ ≤ d s - d 0 := by
    have hi : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hs.2
    have hb := comparison (V := V x) (q := fun t => pairRate K (d t)) hs.1
      ((hc x).mono (Icc_subset_Icc_right hs.2)) (fun r hr => hv x r (hi hr))
      hd.continuousOn (fun r _ => hq r)
      (fun r hr => hfine r (hi hr) (hall r (Ioo_subset_Icc_self hr)) x)
    simpa only [hy,sub_zero] using hb
  have hinc {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) (hst : s ≤ t) (x : Point) :
      ‖Y x t - Y x s‖ ≤ M*t - M*s := by
    have hi : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs ht
    exact comparison (V := V x) (d := fun r => M*r) (q := fun _ => M) hst
      ((hc x).mono (Icc_subset_Icc hs ht)) (fun r hr => hv x r (hi hr)) (by fun_prop)
      (fun r _ => by simpa using (hasDerivAt_id' r).const_mul M)
      (fun r hr => hcoarse r (hi hr) x)
  have hind (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n * Δ → ∀ x, ‖Y x t‖ ≤ d t := by
    induction n with
    | zero =>
      intro t ht ht' x
      simp only [Nat.cast_zero,zero_mul] at ht'
      rw [le_antisymm ht' ht.1,hy,norm_zero]
      exact h0.le
    | succ n ih =>
      intro t ht ht' x
      by_cases h : t ≤ n * Δ
      · exact ih t ht h x
      let s := (n:ℝ) * Δ
      have hst : s ≤ t := (not_le.mp h).le
      have hs : s ∈ Icc 0 T := ⟨by unfold s; positivity,hst.trans ht.2⟩
      have hs' := hgap s hs (fun r hr => ih r (Icc_subset_Icc_right hs.2 hr) hr.2) x
      have htt : t ≤ s + Δ := by simpa only [Nat.cast_succ,add_mul,one_mul,s] using ht'
      have hu : M*t - M*s ≤ d 0 := by
        linarith only [hstep,mul_le_mul_of_nonneg_left htt hM.le]
      have hl := (hinc hs.1 ht.2 hst x).trans hu
      have hn : ‖Y x t‖ ≤ ‖Y x t - Y x s‖ + ‖Y x s‖ := by
        simpa only [sub_zero] using norm_sub_le_norm_sub_add_norm_sub (Y x t) (Y x s) 0
      linarith only [hs',hl,hn,hm hst]
  obtain ⟨n,hn⟩ := exists_nat_gt (T/Δ)
  exact fun t ht => hind n t ht (ht.2.trans ((div_lt_iff₀ hΔ).mp hn).le)

theorem pair_rate {B C b D δ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hd : 0 < D) (hD : D ≤ 1) (hδ : δ ≤ D) :
    B*D + (C*b*D*(1 + log (1/D))*log (exp 1 + log (1/D)) + C*δ) ≤
      pairRate (B + C*|b| + C) D := by
  have hl : 0 ≤ log (1/D) := log_nonneg ((one_le_div hd).mpr hD)
  have he : 1 ≤ exp 1 := one_le_exp zero_le_one
  have hx := log_weight_ge_one hl
  let L := exp 1 + log (1/D)
  have hL : 1 ≤ L := he.trans (le_add_of_nonneg_right hl)
  have hg : D ≤ D * L * log L :=
    (le_mul_of_one_le_right hd.le hL).trans
      (le_mul_of_one_le_right (mul_nonneg hd.le (zero_le_one.trans hL)) hx)
  have hm : C*b*D*(1 + log (1/D))*log L ≤ C*b*D*L*log L :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity))
      (zero_le_one.trans hx)
  refine (add_le_add (mul_le_mul_of_nonneg_left hg hB)
    (add_le_add hm (mul_le_mul_of_nonneg_left (hδ.trans hg) hC))).trans_eq ?_
  rw [pairRate,abs_of_nonneg hb]
  unfold L
  ring

end LogEuler.Plane.Rough
