/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertControl
public import LogEuler.Rough.InsertAction
public import LogEuler.Rough.InsertTemplateScale
public import LogEuler.Rough.InsertPacket
public import LogEuler.Dipole.Pull
public import LogEuler.Rough.Compose

/-! Transport of the angular moment of each new layer. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S a η τ ε R L A D w e : ℝ} {f g F : Field}
  {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {l N j : ℕ}

def Cone (ε η τ : ℝ) : Prop :=
    ∀ {x y : Point} {a H s : ℝ}, 0 ≤ x.1*x.2*a → x.1 ≠ 0 → x.2 ≠ 0 →
    |x.1| ≤ η*|x.2| → 0 ≤ H → 0 ≤ s →
    exp (-H-3*s) ≤ y.1/x.1 → y.1/x.1 ≤ exp (-H+τ) →
    exp (H-τ) ≤ y.2/x.2 → y.2/x.2 ≤ exp (H+3*s) →
    (1-ε)*exp (-24*s)*exp (-4*H)*(a*moment x) ≤ a*moment y ∧
    a*moment y ≤ (1+ε)*exp (-4*H)*(a*moment x)

theorem Template.wedge (h : Template η F) (he : 0 < η) {x : Point}
    (hL : 0 < L) (hx : Insert.produce m F w L x ≠ 0) :
    x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ |x.1| ≤ η * |x.2| := by
  have hn : F (L • x) ≠ 0 := fun h0 => hx (by simp [Insert.produce,scaled,h0])
  obtain ⟨h₁,h₂⟩ := h.2.2.2.1 _ hn
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hL] at h₁ h₂
  refine ⟨fun hx => ?_,fun hx => ?_,?_⟩
  · simp [hx] at h₁
    linarith [h₁.1]
  · norm_num [hx] at h₂
  · apply (mul_le_mul_iff_right₀ hL).mp
    rw [mul_left_comm]
    exact h₁.2.trans (le_mul_of_one_le_right he.le h₂.1)

theorem Trial.transfer (ht : Trial m T f g u U S ψ v Φ)
    (hc : Cone ε η τ) (h : Template η F) (hm : Enhanced m) (hη : η ∈ Ioc 0 1)
    (hw : 0 < w) (hL : 0 < L) (ha : 0 ≤ action u S)
    (hn : ∀ x, Insert.produce m F w L x ≠ 0 → Narrow u S τ x (Φ 0 x S))
    (hi : Integrable (fun x => carry Φ (Insert.produce m F w L) S x * moment x)) :
    (1-ε)*exp (-24*S)*exp (-4*action u S)*cost m w L ≤
      (∫ x, carry Φ (Insert.produce m F w L) S x * moment x) ∧
    (∫ x, carry Φ (Insert.produce m F w L) S x * moment x) ≤
      (1+ε)*exp (-4*action u S)*cost m w L := by
  let G := Insert.produce m F w L
  let b := (1-ε)*exp (-24*S)*exp (-4*action u S)
  let B := (1+ε)*exp (-4*action u S)
  let k : Field := fun x => G x * moment x
  have hg : agrees G := (h.produce hm hη.1 hη.2 hw hL).2.2.1
  have h0 : (0:ℝ) ∈ Icc 0 U := ⟨le_rfl,ht.1.1.le⟩
  have hs := ht.2.2.1
  have hm' := Dipole.pull_meas ht.tracks ht.area h0 hs
  have hk : Integrable k ∧ (∫ x, k x) = cost m w L := h.scaled_moment hL
  have hy (x : Point) : carry Φ G S (Φ 0 x S) = G x := by
    rw [carry,ht.tracks.2.1 _ h0 _ hs _ h0 x,(ht.tracks.1 _ h0 x).2]
  have he (x : Point) :
      b*k x ≤ carry Φ G S (Φ 0 x S)*moment (Φ 0 x S) ∧
      carry Φ G S (Φ 0 x S)*moment (Φ 0 x S) ≤ B*k x := by
    rw [hy]
    by_cases hx : G x = 0
    · simp [k,hx]
    obtain ⟨hx1,hx2,hx3⟩ := h.wedge hη.1 hL hx
    obtain ⟨h1,h2,h3,h4⟩ := hn _ hx
    exact hc (hg x) hx1 hx2 hx3 ha hs.1 h1 h2 h3 h4
  have lo := integral_mono (hk.1.const_mul b) (integrable_comp_mp hm' hi) (fun x => (he x).1)
  have up := integral_mono (integrable_comp_mp hm' hi) (hk.1.const_mul B) (fun x => (he x).2)
  simp only [Function.comp_apply, integral_const_mul, hk.2] at lo up
  rw [← integral_comp_mp hm' hi]
  exact ⟨lo,up⟩

end LogEuler.Plane.Rough.Insert
