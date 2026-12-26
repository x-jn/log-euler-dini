/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Quiet
public import LogEuler.Zoom.FrequencyEnergy
public import LogEuler.Pulse.Stop

/-! Small fields throughout a prescribed slab, with a short interval of large strain. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

/-- Spatial support, amplitude and integral derivatives through order two. -/
def Tiny (ε : ℝ) (g : Field) : Prop :=
  (∀ x, ε ≤ ‖x‖ → g x = 0) ∧ (∀ x, |g x| ≤ ε) ∧
    (∀ b : ℕ, b ≤ 2 → Integrable (iteratedFDeriv ℝ b g) ∧
      (∫ x, ‖iteratedFDeriv ℝ b g x‖) ≤ ε)

/-- A single solution on the prescribed closed interval witnesses the early
increase. Its initial velocity gradient, accumulated strain up to the event,
and squared homogeneous velocity energy of order two up to it are small.
Smallness in W²¹ and uniform smallness of the velocity, curl and modulus persist
over the entire prescribed interval. -/
def Window (m : ℝ → ℝ) : Prop :=
  ∀ S ε B : ℝ, 0 < S → 0 < ε → 0 < B → ∃ f θ u T, Pulse.Shell f ∧
    Closed m f S θ u ∧ T ∈ Ioo 0 S ∧ (B+((2 : ℕ) : ℝ))*T < ε ∧
    (∀ t ∈ Icc 0 S, Tiny ε (θ t) ∧ (∀ x, ‖u t x‖ ≤ ε) ∧
      (∀ x, |curl (u t) x| ≤ ε) ∧ Summable (deltaMod m (θ t)) ∧
      (∑' j, deltaMod m (θ t) j) ≤ ε ∧
      (m = single → Summable (osc (θ t)) ∧ (∑' j, osc (θ t) j) ≤ ε)) ∧
    (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧ Pulse.Cap u T (B+((2 : ℕ) : ℝ)) ∧
    (∀ t ∈ Icc 0 T, GradFinite m (θ t) ∧ gradEnergy m (θ t) ≤ ε) ∧
    ∃ x, B < ‖fderiv ℝ (u T) x‖

variable {S ε B δ : ℝ}

/-- Euler can be continued after the first contact. The time until contact
and the initial energy can be constrained independently. -/
theorem prepare (hS : 0 < S) (he : 0 < ε) (hB : 0 < B) (hd : 0 < δ) :
    ∃ f θ u T, Pulse.Shell f ∧ Closed (doublePower 0) f S θ u ∧
    T ∈ Ioo 0 S ∧ (B+2)*T < min 1 ε ∧ Pulse.initialEnergy f ≤ δ ∧
    (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε/2) ∧ Pulse.Cap u T (B+1) ∧
    ∃ x, B+1 = ‖fderiv ℝ (u T) x‖ := by
  let r := min (min S (min 1 ε/(B+2))) (min (min (ε/2) δ) 1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨f,t,η,v,hf,h,ht,hi,_,hE,hbig⟩ := Pulse.energy_pulse r (B+1) hr (by positivity)
  obtain ⟨⟨hs,hd'⟩,⟨hel,hδ⟩,ho⟩ := (show (r ≤ S ∧ r ≤ min 1 ε/(B+2)) ∧
      (r ≤ ε/2 ∧ r ≤ δ) ∧ r ≤ 1 by simp only [← le_min_iff]; exact le_rfl)
  obtain ⟨T,hT,hc,x,hx⟩ := Pulse.stop hf h (show 0 < B+1 by positivity)
    (fun y => (hi y).trans_le (ho.trans (le_add_of_nonneg_left hB.le))) hbig
  obtain ⟨θ,u,hg⟩ := global_euler _ hf.1
  have hs' := ht.trans_le hs
  have hST := hg S hS
  have hvel (s : ℝ) (hs : s ∈ Icc 0 t) : u s = v s :=
    (Unique.agree euler_theory.1.1 hST h (Icc_subset_Icc_right hs'.le hs) hs).2
  refine ⟨f,θ,u,T,hf,hST,⟨hT.1,hT.2.trans_lt hs'⟩,?_,hE.trans hδ,?_,?_,x,?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < B+2)).mp (hT.2.trans_lt (ht.trans_le hd'))
  · intro y
    rw [hvel 0 ⟨le_rfl,h.1.le⟩]
    exact (hi y).le.trans hel
  · intro s hss
    rw [hvel s (Icc_subset_Icc_right hT.2 hss)]
    exact hc s hss
  · rw [hvel T ⟨hT.1.le,hT.2⟩]
    exact hx

end LogEuler.Plane.Zoom
