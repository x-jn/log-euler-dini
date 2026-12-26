/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Density
public import LogEuler.Rough.Solution

/-! Addition, subtraction and pointwise lower semicontinuity for the Dini component. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {a b c : ℝ} {f g : Field} {u : ℕ → Field}

theorem XBound.nonneg (hf : XBound a f b) : 0 ≤ b := hf.2.1.nonneg

theorem XBound.mono (hf : XBound a f b) (h : b ≤ c) : XBound a f c := by
  obtain ⟨u,hu,hb⟩ := hf.2.2
  exact ⟨hf.1, hf.2.1.mono h, u,hu,fun n => (hb n).mono h⟩

theorem XBound.neg (hf : XBound a f b) : XBound a (-f) b := by
  obtain ⟨u,hu,hb⟩ := hf.2.2
  exact ⟨hf.1.neg, hf.2.1.neg, -u, hu.neg, fun n => (hb n).neg⟩

theorem XBound.add (hf : XBound a f b) (hg : XBound a g c) : XBound a (f+g) (b+c) := by
  obtain ⟨u,hu,hb⟩ := hf.2.2
  obtain ⟨v,hv,hc⟩ := hg.2.2
  exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, u+v, hu.add hv,
    fun n => (hb n).add (hc n) (hu.1 n) (hv.1 n)⟩

theorem XBound.sub (hf : XBound a f b) (hg : XBound a g c) : XBound a (f-g) (b+c) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem XBound.symm (hf : XBound a (f-g) b) : XBound a (g-f) b := by
  simpa only [neg_sub] using hf.neg

theorem XBound.zero (a : ℝ) : XBound a 0 0 := by
  have hr : Rapid 0 := by
    refine ⟨contDiff_const,fun _ _ => ⟨0,fun _ => ?_⟩⟩
    simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero,le_refl]
  apply (xBound_iff_of_rapid hr).mpr
  refine ⟨⟨fun x => by simp, ?_⟩, SobBound.zero⟩
  have hp : parts a 0 = 0 := by
    funext j
    refine le_antisymm ?_ (parts_nonneg _ _ _)
    have h := parts_cap (f := 0) (b := 0) (fun x => by simp) a j
    simpa using h
  rw [hp]
  exact ⟨summable_zero, by simp⟩

theorem XBound.sub_self (a : ℝ) (f : Field) : XBound a (f-f) 0 := by
  rw [_root_.sub_self]
  exact XBound.zero a

theorem XBound.triangle {h : Field} (hf : XBound a (f-g) b) (hg : XBound a (g-h) c) :
    XBound a (f-h) (b+c) := by
  simpa only [sub_add_sub_cancel] using hf.add hg

private theorem lower_part (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hb : ∀ᶠ n in atTop, ModBound a (u n) b) (j : ℕ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, parts a f j ≤ parts a (u n) j + δ := by
  have hw := wt_pos a j
  have hex : ∃ x y : Point, ‖x-y‖ ≤ ((2:ℝ)^j)⁻¹ ∧
      parts a f j - δ < wt a j * |f x - f y| := by
    by_contra! h
    have he : Zoom.osc f j ≤ (parts a f j - δ) / wt a j := by
      refine Zoom.osc_le (fun x y hxy => ?_)
      exact (le_div_iff₀' hw).mpr (h x y hxy)
    have ha := (le_div_iff₀' hw).mp he
    change parts a f j ≤ _ at ha
    linarith
  obtain ⟨x,y,hxy,h⟩ := hex
  have hp := (tendsto_const_nhds (x := wt a j)).mul ((ht x).sub (ht y)).abs
  filter_upwards [hb, hp.eventually (lt_mem_nhds h)] with n hn hn'
  rw [← sub_le_iff_le_add]
  exact hn'.le.trans (mul_le_mul_of_nonneg_left (Zoom.le_osc hn.1 hxy) hw.le)

/-- Pointwise convergence suffices for the closed-ball property of the
weighted modulus. A different near-maximizing pair may be used at each scale. -/
theorem ModBound.of_tendsto (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hb : ∀ᶠ n in atTop, ModBound a (u n) b) : ModBound a f b := by
  have hs (s : Finset ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, (∑ j ∈ s, parts a f j) ≤ (∑ j ∈ s, parts a (u n) j) + δ := by
    induction s using Finset.induction_on generalizing δ with
    | empty => exact Eventually.of_forall fun _ => by simpa using hδ.le
    | @insert i s hi ih =>
      filter_upwards [lower_part ht hb i (δ/2) (half_pos hδ), ih (δ/2) (half_pos hδ)] with n hn hn'
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      linarith
  have he (s : Finset ℕ) : (∑ j ∈ s, parts a f j) ≤ b := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨n,hn,hn'⟩ := (hb.and (hs s δ hδ)).exists
    exact hn'.trans (add_le_add (((hn.2.1.sum_le_tsum s (fun j _ => parts_nonneg _ _ j)).trans
      hn.2.2)) le_rfl)
  exact ⟨fun x => le_of_tendsto (ht x).abs (hb.mono fun n hn => hn.1 x),
    summable_of_sum_le (parts_nonneg _ _) he, Real.tsum_le_of_sum_le (parts_nonneg _ _) he⟩

end LogEuler.Plane.Rough
