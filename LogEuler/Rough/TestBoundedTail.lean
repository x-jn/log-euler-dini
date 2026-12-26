/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Solution
public import LogEuler.Rough.ComposeConst
import LogEuler.Rough.Sob

/-! Compact time intervals give uniform spatial tails even without a spatial moment bound. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace LogEuler.Plane.Rough

variable {a : ℝ} {u : Wind} {θ : History} {s : Set ℝ}

theorem BCont.compact_zeroBound (hu : BCont s u) (hs : IsCompact s) :
    ∃ U : ℝ, 0 < U ∧ ∀ t ∈ s, ZeroBound (u t) U := by
  refine hs.induction_on (p := fun w => ∃ b : ℝ, 0 < b ∧ ∀ t ∈ w, ZeroBound (u t) b)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro w z hw ⟨b,hb,hb'⟩
    exact ⟨b,hb,fun t ht => hb' t (hw ht)⟩
  · rintro w z ⟨b,hb,hb'⟩ ⟨c,_,hc'⟩
    refine ⟨max b c,lt_max_of_lt_left hb,fun t ht x => ?_⟩
    rcases ht with ht | ht
    · exact (hb' t ht x).trans (le_max_left _ _)
    · exact (hc' t ht x).trans (le_max_right _ _)
  · intro t ht
    obtain ⟨b,hb⟩ := (hu.1 t ht).2
    refine ⟨{r | ZeroBound (u r-u t) 1}, hu.2 t ht 1 one_pos, 1+b,
      add_pos_of_pos_of_nonneg one_pos ((norm_nonneg _).trans (hb 0)), fun r hr x => ?_⟩
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add ((show ZeroBound (u r-u t) 1 from hr) x) (hb x))

theorem XCont.compact_tight (h : XCont a s θ) (hs : IsCompact s) : TightL1On s θ := by
  intro ε hε
  let A (R : ℝ) := {x : Point | R < ‖x‖}
  have hi (t : ℝ) (ht : t ∈ s) := (h.1 t ht).choose_spec.l1.1
  suffices ∃ R : ℝ, 0 < R ∧ ∀ t ∈ s, t ∈ s → ∫ x in A R, ‖θ t x‖ ≤ ε by
    obtain ⟨R,hR,hR'⟩ := this
    exact ⟨R,hR,fun t ht => hR' t ht ht⟩
  refine hs.induction_on (p := fun w => ∃ R : ℝ, 0 < R ∧
      ∀ t ∈ w, t ∈ s → ∫ x in A R, ‖θ t x‖ ≤ ε) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro w z hw ⟨R,hR,hR'⟩
    exact ⟨R,hR,fun t ht => hR' t (hw ht)⟩
  · rintro w z ⟨R,hR,hR'⟩ ⟨Q,_,hQ'⟩
    refine ⟨max R Q,lt_max_of_lt_left hR,fun t ht hts => ?_⟩
    have hm {r : ℝ} (hr : r ≤ max R Q) :
        (∫ x in A (max R Q), ‖θ t x‖) ≤ ∫ x in A r, ‖θ t x‖ :=
      setIntegral_mono_set (hi t hts).norm.integrableOn (ae_of_all _ (fun x => norm_nonneg _))
        (ae_of_all _ (fun _ hx => lt_of_le_of_lt hr hx))
    rcases ht with ht | ht
    · exact (hm (le_max_left _ _)).trans (hR' t ht hts)
    · exact (hm (le_max_right _ _)).trans (hQ' t ht hts)
  · intro t ht
    obtain ⟨R,hR,hR'⟩ := TightL1On.const (s := s) (hi t ht) (ε/2) (half_pos hε)
    refine ⟨{r | XBound a (θ r - θ t) (ε/2)}, h.2 t ht _ (half_pos hε), R,hR,
      fun r hr hrs => ?_⟩
    have hd := (show XBound a (θ r - θ t) (ε/2) from hr).l1
    calc
      (∫ x in A R, ‖θ r x‖) ≤ ∫ x in A R, ‖(θ r - θ t) x‖ + ‖θ t x‖ :=
        integral_mono (hi r hrs).norm.integrableOn
          (hd.1.norm.add (hi t ht).norm).integrableOn (fun x => norm_le_norm_sub_add _ _)
      _ = (∫ x in A R, ‖(θ r - θ t) x‖) + ∫ x in A R, ‖θ t x‖ :=
        integral_add hd.1.norm.integrableOn (hi t ht).norm.integrableOn
      _ ≤ ε/2 + ε/2 := add_le_add
        ((setIntegral_le_integral hd.1.norm (ae_of_all _ fun _ => norm_nonneg _)).trans hd.2)
        (hR' t ht)
      _ = ε := add_halves ε

end LogEuler.Plane.Rough
