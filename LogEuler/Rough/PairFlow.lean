/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PairFlowClock
public import LogEuler.Rough.Osgood
public import LogEuler.Rough.Budget
public import LogEuler.Dipole.Pull
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Uniform stability of smooth double-log flow maps

The same tolerance controls the forward maps at all labels and the
inverse maps at all terminal positions. Its choice uses only the initial
norm bound, exponents, time horizon and requested error.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology NNReal
namespace LogEuler.Plane.Rough
open Saddle

variable {u v : Wind} {Φ Ψ : Flow} {T B E t : ℝ}

private theorem inverse_pair (hΦ : Tracks u T Φ) (hΨ : Tracks v T Ψ)
    (hlip : Separates u T B) (hB : 0 ≤ B) (ht : t ∈ Icc 0 T)
    (hfor : ∀ x, ‖Φ 0 x t - Ψ 0 x t‖ ≤ E) (x : Point) :
    ‖Φ t x 0 - Ψ t x 0‖ ≤ exp (B*T) * E := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  let z := Ψ t x 0
  obtain ⟨hX,hXt⟩ := hΦ.1 t ht x
  obtain ⟨hY,hY0⟩ := hΦ.1 0 h₀ z
  have hΨt : Ψ 0 z t = x := (hΨ.2.1 t ht 0 h₀ t ht x).trans (hΨ.1 t ht x).2
  have hd (s : ℝ) (_ : s ∈ Ioo 0 T) : HasDerivAt (fun r => B*r) B s := by
    simpa using (hasDerivAt_id' s).const_mul B
  have hp (s : ℝ) (hs : s ∈ Ioo 0 T) :
      ∃ l : Point →L[ℝ] ℝ, ‖l‖ ≤ 1 ∧
        l (Φ t x s - Φ 0 z s) = ‖Φ t x s - Φ 0 z s‖ ∧
        -(B * ‖Φ t x s - Φ 0 z s‖) ≤ l (u s (Φ t x s) - u s (Φ 0 z s)) := by
    obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℝ (Φ t x s - Φ 0 z s)
    refine ⟨l,hl,by simpa using he,?_⟩
    let w := u s (Φ t x s) - u s (Φ 0 z s)
    have hw : |l w| ≤ ‖w‖ := by simpa using l.le_of_opNorm_le hl w
    exact (neg_le_neg (hw.trans (hlip s (Ioo_subset_Icc_self hs) _ _))).trans (neg_abs_le _)
  have hg := hY.separation_of_projected_bound hX (A := fun s => B*s)
    (D := fun _ => B) (by fun_prop) (mul_zero _) hd hp t ht
  rw [hY0,hXt,norm_sub_rev x] at hg
  have hh := hfor z
  rw [hΨt] at hh
  exact hg.trans (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hB))
    hh (norm_nonneg _) (exp_pos _).le)

/-- Uniform continuity of both flow maps on a bounded family of smooth
data with the initial uniform and L¹ distances taken together. -/
theorem pair_flow {p a : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    (b T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {f g : Field} {θ η : History} {u v : Saddle.Wind} {Φ Ψ : Saddle.Flow},
      Closed (doublePower p) f T θ u → Closed (doublePower p) g T η v →
      ModBound a f b → ModBound a g b → (∫ x, |f x|) ≤ b → (∫ x, |g x|) ≤ b →
      Saddle.Tracks u T Φ → Saddle.Area Φ T → Saddle.Tracks v T Ψ → Saddle.Area Ψ T →
      (∀ x, |f x - g x| ≤ δ) → (∫ x, |f x - g x|) ≤ δ →
      ∀ t ∈ Icc 0 T, ∀ x, ‖Φ 0 x t - Ψ 0 x t‖ ≤ ε ∧ ‖Φ t x 0 - Ψ t x 0‖ ≤ ε := by
  obtain ⟨B,hB,hbudget⟩ := double_budget hp hpa ha b T
  obtain ⟨C,hC,hos⟩ := flow_osgood_diff hp (hpa.trans ha)
  let E := min (1/4) (ε / exp (B*T))
  have hE : 0 < E := by unfold E; positivity
  let K := B + C*|b| + C
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨d,hd,hm,hpos,hend,hrate⟩ := pair_clock hK hE T
  refine ⟨d 0, hpos 0, ?_⟩
  intro f g θ η u v Φ Ψ hf hg hfb hgb hfl hgl hΦ haΦ hΨ haΨ hδ hδ'
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hf.1.le⟩
  have hrf : Rapid f := by rw [← hf.2.1]; exact hf.rapid_at h₀
  have hrg : Rapid g := by rw [← hg.2.1]; exact hg.rapid_at h₀
  have hu := hbudget hf le_rfl hfb hfl
  have hv := hbudget hg le_rfl hgb hgl
  have hlip : Separates u T B := fun t ht => (hu t ht).2.2.1
  let Y := fun x t => Φ 0 x t - Ψ 0 x t
  let V := fun x t => u t (Φ 0 x t) - v t (Ψ 0 x t)
  have hy (x : Point) : Y x 0 = 0 := by
    unfold Y
    rw [(hΦ.1 0 h₀ x).2,(hΨ.1 0 h₀ x).2,sub_self]
  have hc (x : Point) : ContinuousOn (Y x) (Icc 0 T) :=
    (hΦ.1 0 h₀ x).1.1.sub (hΨ.1 0 h₀ x).1.1
  have hder (x : Point) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (Y x) (V x t) t :=
    ((hΦ.1 0 h₀ x).1.2 t ht).sub ((hΨ.1 0 h₀ x).1.2 t ht)
  have hcoarse (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Point) : ‖V x t‖ ≤ B+B := by
    have ht' := Ioo_subset_Icc_self ht
    exact (norm_sub_le _ _).trans
      (add_le_add ((hu t ht').2.1 _).1 ((hv t ht').2.1 _).1)
  have hfine (t : ℝ) (ht : t ∈ Ioo 0 T) (h : ∀ x, ‖Y x t‖ ≤ d t) (x : Point) :
      ‖V x t‖ ≤ pairRate K (d t) := by
    have ht' := Ioo_subset_Icc_self ht
    have hfX (z : Point) : θ t (Φ 0 z t) = f z := by
      rw [hf.conserved (hΦ.1 0 h₀ z).1 ht',(hΦ.1 0 h₀ z).2]
    have hgY (z : Point) : η t (Ψ 0 z t) = g z := by
      rw [hg.conserved (hΨ.1 0 h₀ z).1 ht',(hΨ.1 0 h₀ z).2]
    have hsmall : d t ≤ 1/4 := (hend t ht'.2).trans (min_le_left _ _)
    have he := hos hrf hrg (hf.rapid_at ht') (hg.rapid_at ht')
      (hf.2.2.2.2.2 t ht').2.1 (hg.2.2.2.2.2 t ht').2.1
      (Dipole.pull_meas hΦ haΦ h₀ ht') (Dipole.pull_meas hΨ haΨ h₀ ht')
      hfX hgY hfb.1 hfl hδ hδ' (hpos t) hsmall h (Ψ 0 x t)
    have hu' := (hlip t ht' (Φ 0 x t) (Ψ 0 x t)).trans
      (mul_le_mul_of_nonneg_left (h x) hB.le)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u t (Ψ 0 x t)) _).trans
      ((add_le_add hu' he).trans ?_)
    exact pair_rate hB.le hC.le hfb.nonneg (hpos t) (by linarith) (hm ht'.1)
  have hall := pair_barrier (add_pos hB hB) (hpos 0) hd hm hrate hy hc hder hcoarse hfine
  intro t ht x
  have hfor (z : Point) : ‖Φ 0 z t - Ψ 0 z t‖ ≤ E :=
    (hall t ht z).trans (hend t ht.2)
  have he : exp (B*T)*E ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (exp_pos _)).mp (min_le_right _ _)
  exact ⟨(hfor x).trans ((le_mul_of_one_le_left hE.le
      (one_le_exp (mul_nonneg hB.le hf.1.le))).trans he),
    (inverse_pair hΦ hΨ hlip hB.le ht hfor x).trans he⟩

end LogEuler.Plane.Rough
