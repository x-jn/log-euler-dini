/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
import Solution
import Mathlib.Tactic.NormNum

/-! Independent applications of the compared statements. -/
open MeasureTheory Real Set Filter
open LogEuler LogEuler.Plane LogEuler.Plane.Verified

open LogEuler.Plane.Rough
open scoped Topology

example (f : Field) (hf : Rapid f) :
    ∃ θ u, ∀ T : ℝ, 0 < T →
      Closed (fun r => log (1 + log (1 + r^2))) f T θ u := by
  have e : doublePower 1 = fun r => log (1 + log (1 + r^2)) := by
    funext r
    simp only [doublePower, single, rpow_one]
  rw [← e]
  exact (double_regular zero_le_one le_rfl).2 f hf

example (f : Field) (hf : Rapid f) :
    ∃ θ u, ∀ T : ℝ, 0 < T → Closed (fun _ => 1) f T θ u := by
  have e : doublePower 0 = fun _ => 1 := by
    funext r
    simp only [doublePower,rpow_zero]
  rw [← e]
  exact (double_regular le_rfl zero_le_one).2 f hf

example : Local (logPower (1/99999)) ∧ Continues (logPower (1/99999)) :=
  (local_theory (by norm_num : (0:ℝ) < 1/99999)).1

example : Local (doublePower (7/3)) ∧ Continues (doublePower (7/3)) :=
  (local_theory (by norm_num : (0:ℝ) < 7/3)).2

example : Persists (doublePower 1) 1 := persistence zero_le_one le_rfl le_rfl
example : Persists (doublePower 0) 0 := persistence le_rfl le_rfl zero_le_one

example (f : Field) (h : InX (1/2) f) :
    ∃ θ u, Global (doublePower (1/3)) (1/2) f θ u := by
  obtain ⟨H,V,hg,_⟩ := persistence (p := 1/3) (a := 1/2) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨_,_,hg _ h⟩

example : Loss single 1 1 := Verified.single_loss zero_le_one le_rfl
example : Loss (logPower (1/37)) (1/37) 1 := logarithmic_loss (by norm_num) zero_le_one le_rfl
example : Loss (doublePower (2/3)) (2/3) (1/3) := double_logarithmic_loss (by norm_num) (by norm_num) (by norm_num)
example : Loss (doublePower 2) 2 1 := double_logarithmic_loss (by norm_num) zero_le_one le_rfl

example (T ε : ℝ) (ht : 0 < T) (he : 0 < ε) :
    ∃ θ u, Solves single 1 (θ 0) T θ u ∧ NoHolderAtZero (θ 0) ∧
      (∃ B : ℝ, B < ε ∧ ∀ t ∈ Icc 0 T, XBound 1 (θ t) B) ∧
      Identified single 1 T θ u ∧ Approximated single 1 T θ u ∧
      Tendsto (fun t => (T-t)*peakEuclid (u t)) (𝓝[<] T) (𝓝 (1/2:ℝ)) ∧
      (¬ ∃ B : ℝ, ∀ᶠ x in 𝓝 (0:Point), ‖u T x - u T 0‖ ≤ B * ‖x‖) := by
  obtain ⟨θ,u,hs,_,_,hn,hb,_,_,hp,_,hl,hi,ha⟩ := Verified.single_loss zero_le_one le_rfl T ε ht he
  exact ⟨θ,u,hs,(hn 0 ⟨le_rfl,ht.le⟩).2.2.1,hb,hi,ha,hp,hl⟩

example : Zoom.Shadows (logPower (1/99999)) :=
  (euler_limit (by norm_num : (0:ℝ) < 1/99999)).1

example (ε B : ℝ) (he : 0 < ε) (hB : 0 < B) :
    ∃ f T θ u, Pulse.Shell f ∧ Closed (doublePower 0) f T θ u ∧
      T < ε ∧ Pulse.initialEnergy f ≤ ε ∧ ∃ x, B < ‖fderiv ℝ (u T) x‖ := by
  obtain ⟨f,T,θ,u,hf,h,ht,_,_,hE,hh⟩ := euler_inflation ε B he hB
  exact ⟨f,T,θ,u,hf,h,ht,hE,hh⟩

example : Zoom.Burst (doublePower (1/2)) :=
  (velocity_inflation (by norm_num : (0:ℝ) < 1/2)).2

example : Zoom.Window (doublePower (7/3)) :=
  (early_inflation (by norm_num : (0:ℝ) < 7/3)).2

example : ∃ f θ u T, Rapid f ∧ Closed single f 100 θ u ∧ T ∈ Ioo 0 100 ∧
    1002*T < 1/1000 ∧ (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ 1/1000) ∧
    (∀ t ∈ Icc 0 100, Zoom.Tiny (1/1000) (θ t)) ∧ ∃ x, 1000 < ‖fderiv ℝ (u T) x‖ := by
  have hs : Zoom.Window single := by
    rw [← show logPower 1 = single by funext x; exact rpow_one _]
    exact (early_inflation zero_lt_one).1
  obtain ⟨f,θ,u,T,hf,h,ht,hT,ha,hi,_,_,hb⟩ :=
    hs 100 (1/1000) 1000 (by norm_num) (by norm_num) (by norm_num)
  norm_num only [show (1000:ℝ)+2 = 1002 by norm_num] at hT
  exact ⟨f,θ,u,T,hf.1,h,ht,hT,hi,fun t h' => (ha t h').1,hb⟩

example : Zoom.Strains (logPower (1/65536)) :=
  (directional_strain (by norm_num : (0:ℝ) < 1/65536)).1

example {f : Field} (hf : Rapid f) (hz : ∀ x, 1 < ‖x‖ → f x = 0)
    (hG : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ 1) :
    ∀ᶠ L : ℝ in Filter.atTop,
      |Zoom.gradEnergy (doublePower 2) (Zoom.shrink (doublePower 2) L f) -
        Zoom.gradEnergy (doublePower 0) f| ≤ 1/999 := by
  filter_upwards [energy_convergence (by norm_num : (0:ℝ) < 2)
    (Or.inr rfl) zero_lt_one zero_lt_one (by norm_num : (0:ℝ) < 1/999)] with L h
  exact (h hf hz hG).2.2

example {T : ℝ} {f : Field} {θ ψ : History} {u v : Wind}
    (hs : Solves (logPower 1) 1 f T θ u) (hu : OneCont (Ico 0 T) u)
    (hg : Solves (logPower 1) 0 f T ψ v) :
    ψ T = θ T ∧ v T = u T :=
  physical_uniqueness (p := 1) ⟨zero_le_one,Or.inl rfl⟩ hs hu hg T ⟨hs.1.le,le_rfl⟩

open LogEuler.Plane.Rough.Weak

variable {T : ℝ} {f : Field} {θ : History} {u : Wind}

example (h : Solves (logPower 1) 0 f T θ u) (hu : OneCont (Ico 0 T) u) :
    UniqueTrace (logPower 1) 1 T f θ :=
  weak_uniqueness ⟨zero_le_one, Or.inl rfl⟩ h hu

example (h : Solves (doublePower 2) 1 f T θ u) (hu : OneCont (Ico 0 T) u)
    (g : Weak.Path) (hg : Weak.Solution (doublePower 2) 2 T f g) :
    ∀ᵐ k ∂volume, ∀ t ∈ Icc 0 T, g t k = spec (θ t) k := by
  have ht := weak_uniqueness (p := 2) ⟨by norm_num,Or.inr rfl⟩ h hu
  exact simultaneous_of_same hg ht.1 (ht.2 g hg)

example (hf : InX 0 f) :
    ∃ θ u, Global (doublePower 0) 0 f θ u ∧ ∀ T : ℝ, 0 < T →
      UniqueTrace (doublePower 0) 0 T f θ := by
  obtain ⟨H,V,hg,_⟩ := persistence (p := 0) (a := 0) le_rfl le_rfl zero_le_one
  refine ⟨_,_,hg _ hf,fun t ht => ?_⟩
  obtain ⟨hs,hu⟩ := hg _ hf t ht
  exact weak_uniqueness ⟨le_rfl,Or.inr rfl⟩ hs (hu.restrict_set Ico_subset_Icc_self)

example (f : Field) (hf : Rapid f) (hE : Zoom.GradFinite (logPower 1) f) :
    Integrable (energyDensity (logPower 1) f) := by
  obtain ⟨C,_,h⟩ := inhomogeneous zero_lt_one (Or.inl rfl)
  exact (h f hf hE).1

#print axioms LogEuler.Plane.Verified.local_theory
#print axioms LogEuler.Plane.Verified.double_regular
#print axioms LogEuler.Plane.Verified.persistence
#print axioms LogEuler.Plane.Verified.weak_uniqueness
#print axioms LogEuler.Plane.Verified.physical_uniqueness
#print axioms LogEuler.Plane.Verified.logarithmic_loss
#print axioms LogEuler.Plane.Verified.single_loss
#print axioms LogEuler.Plane.Verified.double_logarithmic_loss
#print axioms LogEuler.Plane.Verified.euler_limit
#print axioms LogEuler.Plane.Verified.euler_inflation
#print axioms LogEuler.Plane.Verified.velocity_inflation
#print axioms LogEuler.Plane.Verified.early_inflation
#print axioms LogEuler.Plane.Verified.directional_strain
#print axioms LogEuler.Plane.Verified.energy_convergence
#print axioms LogEuler.Plane.Verified.inhomogeneous
