/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Window

/-! A large instantaneous compression with small vorticity and small cumulative distortion. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

private theorem matrix_bound {A : Point →L[ℝ] Point} {ε : ℝ} (he : 0 ≤ ε)
    (h₁ : ‖A (1,0)‖ ≤ ε/2) (h₂ : ‖A (0,1)‖ ≤ ε/2) : ‖A‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm he ?_
  intro d hd
  have hd₁ : ‖d.1‖ ≤ 1 := (norm_fst_le d).trans_eq hd
  have hd₂ : ‖d.2‖ ≤ 1 := (norm_snd_le d).trans_eq hd
  have hv : d.1 • ((1,0):Point) + d.2 • ((0,1):Point) = d := by ext <;> simp
  calc
    _ = ‖d.1 • A (1,0) + d.2 • A (0,1)‖ := by rw [← map_smul, ← map_smul, ← map_add, hv]
    _ ≤ ‖d.1 • A (1,0)‖ + ‖d.2 • A (0,1)‖ := norm_add_le _ _
    _ ≤ ε/2 + ε/2 := by
      rw [norm_smul, norm_smul]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hd₁).trans h₁)
        ((mul_le_of_le_one_left (norm_nonneg _) hd₂).trans h₂)
    _ = ε := by ring

theorem negative_direction (D : Point →L[ℝ] Point) {B ε : ℝ} (hB : 0 < B) (he : 0 < ε)
    (hdiv : (D (1,0)).1 + (D (0,1)).2 = 0)
    (hc : |(D (1,0)).2 - (D (0,1)).1| ≤ ε)
    (hd : 2*B+ε < ‖D‖) :
    ∃ y : Point, dot (D y) y < -B * sq y := by
  by_contra! h
  have h₁ := h (1,0)
  have h₂ := h (0,1)
  have hp := h (((1,0):Point)+(0,1))
  have hm := h (((1,0):Point)-(0,1))
  rw [map_add] at hp
  rw [map_sub] at hm
  simp only [dot,sq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,zero_add,
    zero_sub,sub_zero,mul_neg,mul_zero,mul_one,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
    neg_sq,add_zero] at hp hm h₁ h₂
  rw [abs_le] at hc
  apply hd.not_ge
  apply matrix_bound (by positivity)
  all_goals
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
    constructor <;> constructor <;> linarith

/-- The deformation rate is evaluated in an actual direction.
The upper cap before the event makes the time integral small. -/
def Strains (m : ℝ → ℝ) : Prop :=
  ∀ S ε B : ℝ, 0 < S → 0 < ε → 0 < B → ∃ f θ u T A, Pulse.Shell f ∧
    Closed m f S θ u ∧ T ∈ Ioo 0 S ∧ T < ε ∧ A*T < ε ∧ Pulse.Cap u T A ∧
    (∀ t ∈ Icc 0 S, Tiny ε (θ t) ∧ (∀ x, |curl (u t) x| ≤ ε) ∧ ∀ x, ‖u t x‖ ≤ ε) ∧
    (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧
    (∀ t ∈ Icc 0 T, GradFinite m (θ t) ∧ gradEnergy m (θ t) ≤ ε) ∧
    ∃ x y, y ≠ (0:Point) ∧ dot (fderiv ℝ (u T) x y) y < -B * sq y

theorem strains {m : ℝ → ℝ} (hm : SymbolBound m) (hw : Window m) : Strains m := by
  intro S ε B hS he hB
  obtain ⟨f,θ,u,T,hf,h,ht,hT,htiny,hi,hc,hE,x,hx⟩ :=
    hw S ε (2*B+ε+1) hS he (by positivity)
  have hτ : T ∈ Icc 0 S := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨y,hy⟩ := negative_direction _ hB he
    ((h.2.2.2.2.2 T hτ).2.1.divergence_of_bound hm (h.rapid_at hτ).moments x)
    ((htiny T hτ).2.2.1 x) ((lt_add_one _).trans hx)
  have hle : T < ε := (le_mul_of_one_le_left ht.1.le
    (by linarith : 1 ≤ 2*B+ε+1+2)).trans_lt hT
  refine ⟨f,θ,u,T,_,hf,h,ht,hle,hT,hc,?_,hi,hE,x,y,?_,hy⟩
  · intro s hs
    obtain ⟨h₁,h₂,h₃,_⟩ := htiny s hs
    exact ⟨h₁,h₃,h₂⟩
  · rintro rfl
    simp [dot,sq] at hy

end LogEuler.Plane.Zoom
