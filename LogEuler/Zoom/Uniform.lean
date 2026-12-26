/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.WindowCore
public import LogEuler.Zoom.Hessian

/-! A common second-order bound on all close normalized solutions. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {f : Field} {S : ℝ} {θ : History} {u : ℝ → Point → Point}

theorem uniform_jets (h : Closed (doublePower 0) f S θ u) (hf : Pulse.Shell f)
    (hb : ∀ L : ℝ, 0 < L → SymbolBound (normalized m L)) (hm : MassSpeed m) (hs : Speed m) :
    ∃ R A : ℝ, 0 < R ∧ 0 < A ∧ ∀ᶠ L : ℝ in atTop, ∀ {η v},
      Closed (normalized m L) f S η v →
      (∀ t ∈ Icc 0 S, ∀ x, ‖fderiv ℝ (η t) x - fderiv ℝ (θ t) x‖ ≤ 1) →
      ∀ t ∈ Icc 0 S, (∀ x, R < ‖x‖ → η t x = 0) ∧
        (∀ b : ℕ, b ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ b (η t) x‖ ≤ A) ∧ ∀ x, ‖v t x‖ ≤ A := by
  obtain ⟨R,hR,-,hz⟩ := common_box h hf.2.2.1 hb hm
  obtain ⟨C,hC,hc⟩ := hs (R+2) (by positivity)
  obtain ⟨A,ha,hr⟩ := reference h
  obtain ⟨D,hd⟩ := hf.1.2 0 0
  obtain ⟨E,he⟩ := hf.1.2 0 2
  let M := max (A+1) D
  have hA : A+1 ≤ M := le_max_left _ _
  have hM : 1 ≤ M := by linarith
  have hM' := zero_lt_one.trans_le hM
  let P := max M (C*M)
  have hP : M ≤ P := le_max_left _ _
  let Q := max 1 E
  let H := Q * exp ((C+3)*P*S)
  have h0 (z : Point) : |f z| ≤ M := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      (hd z).trans (le_max_right (A+1) D)
  have h2 (z : Point) : ‖iteratedFDeriv ℝ 2 f z‖ ≤ Q := by
    simpa only [pow_zero,one_mul] using (he z).trans (le_max_right 1 E)
  refine ⟨R,max P H,hR,(hM'.trans_le hP).trans_le (le_max_left _ _),?_⟩
  filter_upwards [hz,hc,eventually_gt_atTop (0:ℝ)] with L hbox hspeed hL
  intro η v hg hclose
  have hZ := hbox hg le_rfl
  have hval (t) ht := (hg.bound_iff (t := t) ht hM'.le).mpr h0
  have hder (t) (ht : t ∈ Icc 0 S) (x) : ‖fderiv ℝ (η t) x‖ ≤ M := by
    linarith only [norm_sub_norm_le (fderiv ℝ (η t) x) (fderiv ℝ (θ t) x),
      hclose t ht x,(hr t ht).1 x,hA]
  have hv (t) (ht : t ∈ Icc 0 S) := SpeedAt.one hspeed (hb L hL)
    (hg.2.2.2.2.2 t ht).2.1 (hg.rapid_at ht)
    (fun x hx => hZ t ht x (by linarith)) M hM' (hval t ht) (hder t ht)
  have hb' (t) (ht : t ∈ Icc 0 S) (x) :
      ‖fderiv ℝ (η t) x‖ ≤ P ∧ ‖fderiv ℝ (v t) x‖ ≤ P :=
    ⟨(hder t ht x).trans hP,(hv t ht x).2.trans (le_max_right _ _)⟩
  have hess := hessian (hb L hL) hspeed hC (hM.trans hP) hf.1 hg hZ hb'
    (le_max_left 1 E) h2
  intro t ht
  refine ⟨hZ t ht,?_,fun x => ((hv t ht x).1.trans (le_max_right _ _)).trans (le_max_left P H)⟩
  intro b hbb x
  interval_cases b
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact ((hval t ht x).trans hP).trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_one]
    exact (hb' t ht x).1.trans (le_max_left _ _)
  · exact (hess t ht x).trans (le_max_right _ _)

end LogEuler.Plane.Zoom
