/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakRate
public import LogEuler.Rough.WeakZero
public import LogEuler.Rough.WeakJoint
public import LogEuler.Rough.WeakSob
public import LogEuler.Rough.WeakApproxLip
public import LogEuler.Rough.WeakEndpoint
public import LogEuler.Rough.RateSlab

/-! Weak uniqueness up to and including the last continuous trace. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {p a T S : ℝ} {f : Field} {θ : History} {u : Wind}

theorem OneCont.lipschitz_on_compact {s : Set ℝ} (hu : OneCont s u) (hs : IsCompact s) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ s, ∀ x y, ‖u t x - u t y‖ ≤ B * ‖x-y‖ := by
  have hd (t : ℝ) (ht : t ∈ s) := (hu.1 t ht).1.differentiable_one
  suffices ∃ b : ℝ, 0 < b ∧ ∀ t ∈ s, t ∈ s → ∀ x, ‖fderiv ℝ (u t) x‖ ≤ b by
    obtain ⟨b,hb,h⟩ := this
    exact ⟨b,hb,fun t ht x y =>
      (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hd t ht z) (fun z _ => h t ht ht z) (mem_univ y) (mem_univ x)⟩
  refine hs.induction_on (p := fun w =>
      ∃ b : ℝ, 0 < b ∧ ∀ t ∈ w, t ∈ s → ∀ x, ‖fderiv ℝ (u t) x‖ ≤ b)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro w z hw ⟨b,hb,h⟩
    exact ⟨b,hb,fun t ht => h t (hw ht)⟩
  · rintro w z ⟨b,hb,h⟩ ⟨c,_,hc⟩
    refine ⟨max b c,lt_max_of_lt_left hb,fun t ht hts x => ?_⟩
    rcases ht with ht|ht
    · exact (h t ht hts x).trans (le_max_left _ _)
    · exact (hc t ht hts x).trans (le_max_right _ _)
  · intro t ht
    obtain ⟨b,hb⟩ := (hu.1 t ht).2
    refine ⟨{r | OneBound (u r-u t) 1},hu.2 t ht 1 one_pos,1+b,
      add_pos_of_pos_of_nonneg one_pos ((norm_nonneg _).trans (hb.1 0)),fun r hr hrs x => ?_⟩
    refine (norm_le_norm_sub_add _ (fderiv ℝ (u t) x)).trans (add_le_add ?_ (hb.2 x))
    rw [← fderiv_sub (hd r hrs x) (hd t ht x)]
    exact (show OneBound (u r-u t) 1 from hr).2 x

namespace Weak

theorem Class.integrable_size {g : Path} (hg : Class p S g) :
    IntegrableOn (fun t => size (g t)) (Icc 0 S) := by
  apply ((integrable_const (μ := volume.restrict (Icc 0 S)) (1:ℝ)).add
    hg.2.2.1.integrable).mono' hg.size_restrict
  refine ae_of_all _ fun t => ?_
  have hn := Low.size_nn (g t)
  rw [Real.norm_of_nonneg hn]
  by_cases h : 1 ≤ size (g t)
  · exact (le_self_pow₀ h (by decide : (3:ℕ) ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (by positivity))

theorem unique_of_lip (hm : good m p) (hs : Solves m a f T θ u)
    (hS : 0 < S) (hST : S ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (hlip : ∀ t ∈ Icc 0 S, ∀ x y, ‖u t x-u t y‖ ≤ b * ‖x-y‖) :
    UniqueTrace m p S f θ := by
  let h : Path := fun t => spec (θ t)
  have hh : Solution m p S f h := (reference_solution hm.1 hm.2 hs).restrict hS hST
  refine ⟨hh,fun g hg => ?_⟩
  have hd := hg.2.1.delta hh.2.1
  obtain ⟨R,hR,hx⟩ := hs.2.2.1.uniform_bound
  obtain ⟨C,D,hC,hD,hbound⟩ := Pairing.rate_bound hm
    (show 0 ≤ (2*π)^2*b by positivity) (show 0 ≤ 2*π*R by positivity)
  let L := fun t => C+D*size ((g-h) t)
  have hL : IntegrableOn L (Icc 0 S) :=
    (integrable_const C).add (hd.integrable_size.integrable.const_mul D)
  have hn (t : ℝ) : 0 ≤ L t :=
    add_nonneg hC (mul_nonneg hD (Low.size_nn _))
  apply same_of_rate hm hg hh (joint_work hm hg hh) hL (ae_of_all _ hn)
  obtain ⟨_,_,hlo⟩ := low_difference hm hg hh
  obtain ⟨z,hz,hg'⟩ := hg.2.1.joint_endpoint
  obtain ⟨w,hw,hh'⟩ := hh.2.1.joint_endpoint
  obtain ⟨r,hr,hd'⟩ := hd.joint_endpoint
  filter_upwards [ae_restrict_mem measurableSet_Icc, hlo, hg', hh', hd', hg.2.1.2.1,
    hh.2.1.2.1, hd.2.1] with t ht hf hu hv ha hg0 hh0 hd0
  have ht' : t ∈ Icc (0:ℝ) T := ⟨ht.1,ht.2.trans hST⟩
  have hstrain := lip_strain hm (hs.2.2.1.1 t ht') (hs.2.2.2.2.1 t ht') (hlip t ht)
  obtain ⟨_,hb1,hb2⟩ := x_spectral (hx t ht')
  exact hbound (show h t + ((g-h) t) = g t by simp) hg0.1 hh0.1 hd0.1 hd0.2
    hf.1 hf.2.1 hz hw hr hu hv ha hstrain hb1 hb2

/-- No bound on the Lipschitz constant at the final time is required. -/
theorem uniqueTrace (hm : good m p) (hs : Solves m a f T θ u)
    (hu : OneCont (Ico 0 T) u) : UniqueTrace m p T f θ := by
  apply uniqueTrace_of_lt hm hs
  intro t ht
  have h := hu.restrict_set (show Icc 0 t ⊆ Ico 0 T from
    fun _ hx => ⟨hx.1,hx.2.trans_lt ht.2⟩)
  obtain ⟨B,hB,hb⟩ := h.lipschitz_on_compact isCompact_Icc
  exact unique_of_lip hm hs ht.1 ht.2.le hB.le hb

end Weak

end LogEuler.Plane.Rough
