/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertTrial
public import LogEuler.Rough.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Order.IntermediateValue

/-! Continuous induction on the test length. The comparison hypothesis
excludes time zero, so the zero-length test gives the initial strict gain. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {T U t : ℝ} {u v : Wind}

private theorem variation_norm {E : Type} [NormedAddCommGroup E]
    {A B C D : E} {b ε : ℝ} (hv : ‖A-C‖ ≤ ε/2) (hu : ‖B-D‖ ≤ ε/2)
    (h : ‖C-D‖ ≤ b) : ‖A-B‖ ≤ b+ε := by
  calc
    _ ≤ ‖A-C‖ + ‖C-D‖ + ‖D-B‖ :=
      (norm_sub_le_norm_sub_add_norm_sub A D B).trans (add_le_add
        (norm_sub_le_norm_sub_add_norm_sub A C D) le_rfl)
    _ ≤ _ := by rw [norm_sub_rev D B]; linarith

private theorem variation_one {A B C D : VectorField} {b ε : ℝ}
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hC : Differentiable ℝ C) (hD : Differentiable ℝ D)
    (hv : OneBound (A-C) (ε/2)) (hu : OneBound (B-D) (ε/2))
    (h : OneBound (C-D) b) : OneBound (A-B) (b+ε) := by
  refine ⟨fun x => variation_norm (hv.1 x) (hu.1 x) (h.1 x),fun x => ?_⟩
  have hv' := hv.2 x
  have hu' := hu.2 x
  have h' := h.2 x
  rw [fderiv_sub (hA x) (hC x)] at hv'
  rw [fderiv_sub (hB x) (hD x)] at hu'
  rw [fderiv_sub (hC x) (hD x)] at h'
  rw [fderiv_sub (hA x) (hB x)]
  exact variation_norm hv' hu' h'

private theorem flip_bound {A B : VectorField} {b : ℝ} (h : OneBound (A-B) b) :
    OneBound (B-A) b := by
  rw [← neg_sub]
  refine ⟨fun x => ?_,fun x => ?_⟩
  · rw [Pi.neg_apply,norm_neg]; exact h.1 x
  · rw [fderiv_neg,norm_neg]; exact h.2 x

private theorem variation (hUT : U ≤ T) (hu : OneCont (Icc 0 T) u)
    (hv : OneCont (Icc 0 U) v) (ht : t ∈ Icc 0 U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[Icc 0 U] t, ∀ b : ℝ,
      (OneBound (v t-u t) b → OneBound (v r-u r) (b+ε)) ∧
      (OneBound (v r-u r) b → OneBound (v t-u t) (b+ε)) := by
  have hs : Icc 0 U ⊆ Icc 0 T := Icc_subset_Icc_right hUT
  have hd (s : ℝ) (h : s ∈ Icc 0 U) :=
    ((hu.1 s (hs h)).1.differentiable_one)
  have he (s : ℝ) (h : s ∈ Icc 0 U) := (hv.1 s h).1.differentiable_one
  filter_upwards [self_mem_nhdsWithin,hv.2 t ht _ (half_pos hε),
    (hu.2 t (hs ht) _ (half_pos hε)).filter_mono (nhdsWithin_mono _ hs)] with r hr hr' hr''
  intro b
  exact ⟨variation_one (he r hr) (hd r hr) (he t ht) (hd t ht) hr' hr'',
    variation_one (he t ht) (hd t ht) (he r hr) (hd r hr)
      (flip_bound hr') (flip_bound hr'')⟩

/-- If the test bound of two implies a bound of three halves at the end
of every prefix, then the improved bound holds everywhere on the slab. -/
theorem one_bootstrap (hUT : U ≤ T) (hu : OneCont (Icc 0 T) u)
    (hv : OneCont (Icc 0 U) v) (hU : 0 < U)
    (hstep : ∀ s ∈ Icc 0 U, (∀ r ∈ Ioc 0 s, OneBound (v r-u r) 2) →
      OneBound (v s-u s) (3/2)) :
    ∀ t ∈ Icc 0 U, OneBound (v t-u t) (3/2) := by
  let G := {s | OneBound (v s-u s) 2}
  have hc : IsClosed (G ∩ Icc 0 U) := by
    apply isClosed_of_closure_subset
    intro t ht
    have ht' : t ∈ Icc 0 U := closure_minimal inter_subset_right isClosed_Icc ht
    have hlim (ε : ℝ) (hε : 0 < ε) : OneBound (v t-u t) (2+ε) := by
      obtain ⟨r,hr,hvar⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually
        (eventually_nhdsWithin_iff.mp (variation hUT hu hv ht' hε))).exists
      exact (hvar hr.2 2).2 hr.1
    exact ⟨⟨fun x => le_of_forall_pos_le_add fun ε hε => (hlim ε hε).1 x,
      fun x => le_of_forall_pos_le_add fun ε hε => (hlim ε hε).2 x⟩, ht'⟩
  have h0 : 0 ∈ G := by
    have hb := hstep 0 ⟨le_rfl,hU.le⟩ (by simp)
    exact ⟨fun x => (hb.1 x).trans (by norm_num),fun x => (hb.2 x).trans (by norm_num)⟩
  have hall : Icc 0 U ⊆ G := by
    apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0
    intro s hs hprefix
    have hs' : s ∈ Icc 0 U := ⟨hs.1,hs.2.le⟩
    have himp := hstep s hs' (fun _ hr => hprefix ⟨hr.1.le,hr.2⟩)
    have hm : 𝓝[>] s ≤ 𝓝[Icc 0 U] s := by
      apply nhdsWithin_le_of_mem
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)]
        with r hr hr'
      exact ⟨hs.1.trans (le_of_lt hr),le_of_lt hr'⟩
    filter_upwards [(variation hUT hu hv hs' (by norm_num : (0:ℝ) < 1/2)).filter_mono hm]
      with r hr
    have hb := (hr (3/2)).1 himp
    rw [show (3:ℝ)/2 + 1/2 = 2 by norm_num] at hb
    exact hb
  exact fun t ht => hstep t ht (fun r hr => hall ⟨hr.1.le,hr.2.trans ht.2⟩)

end LogEuler.Plane.Rough.Insert
