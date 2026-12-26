/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PoleStep
import Mathlib.Tactic.FieldSimp

/-! Finite iteration sandwiches a composed resolvent between two rational functions. -/
@[expose] public section
noncomputable section
namespace LogEuler.Plane.Rough.Pole

variable {L M : List (ℝ × ℝ)} {x y z a h k δ q : ℝ}

theorem positive.measureSum_pos (hL : positive L) (hC : 0 < mass L) (hz : 0 < z) :
    0 < measureSum L z := by
  induction L with
  | nil => simp at hC
  | cons p L ih =>
    obtain ⟨⟨hw,hp⟩,hL⟩ := positive_cons.mp hL
    rw [measureSum_cons]
    rcases hw.eq_or_lt with he | hw
    · rw [mass_cons, ← he, zero_add] at hC
      simpa [← he] using ih hL hC
    · exact add_pos_of_pos_of_nonneg (mul_pos hw (sa_pos hp hz)) (hL.measureSum_nonneg hz)

private def ev (h x : ℝ) := x / (1 + h*x)

private theorem ev_nonneg (hh : 0 ≤ h) (hx : 0 ≤ x) : 0 ≤ ev h x := by
  unfold ev
  positivity

private theorem ev_mono (hh : 0 ≤ h) (hx : 0 ≤ x) (hxy : x ≤ y) : ev h x ≤ ev h y := by
  have hy := hx.trans hxy
  unfold ev
  rw [div_le_div_iff₀ (by positivity : 0 < 1+h*x) (by positivity : 0 < 1+h*y)]
  nlinarith

private theorem ev_add (hh : 0 ≤ h) (hk : 0 ≤ k) (hx : 0 ≤ x) :
    ev h (ev k x) = ev (h+k) x := by
  unfold ev
  field_simp
  ring

private theorem bounds (hδ : 0 < δ) (h1 : δ ≤ 1) (hh : 0 ≤ h) (hx : 0 ≤ x)
    (hsmall : 8*(h*x) ≤ δ) :
    ev ((1+2*δ)*h) x ≤ x - (1+δ)*h*x^2 ∧ x-h*x^2 ≤ ev h x := by
  have hp : (1+δ)*(1+2*δ) ≤ 6 := by nlinarith
  have hb : (1+δ)*(1+2*δ)*(h*x) ≤ δ :=
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ h*x)).trans (by nlinarith)
  unfold ev
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < 1+(1+2*δ)*h*x)]
    nlinarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ h*x^2)]
  · rw [le_div_iff₀ (by positivity : 0 < 1+h*x)]
    nlinarith only [show 0 ≤ h^2*x^3 by positivity]

private theorem iterate (hL : positive L) (hC : 0 < mass L)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hh : 0 ≤ h) (hsmall : 8 * (h * mass L) ≤ δ) (n : ℕ) :
    ∃ M, positive M ∧ 0 < mass M ∧ mass M ≤ mass L ∧
      ∀ z : ℝ, 0 < z → ev ((1+2*δ)*(n*h)) (measureSum L z) ≤ measureSum M z ∧
        measureSum M z ≤ ev (n*h) (measureSum L z) := by
  induction n with
  | zero => exact ⟨L,hL,hC,le_rfl,by simp [ev]⟩
  | succ n ih =>
    obtain ⟨M,hM,hm,hml,hv⟩ := ih
    have hsm : 8*(h*mass M) ≤ δ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hml hh) (by norm_num : (0:ℝ) ≤ 8)).trans hsmall
    obtain ⟨N,hN,hn,he⟩ := hM.step hm hδ h1 hh hsm
    refine ⟨N,hN,?_,?_,fun z hz => ?_⟩
    · rw [hn]
      exact mul_pos hm (by linarith)
    · rw [hn]
      exact (mul_le_of_le_one_right hm.le (by nlinarith)).trans hml
    · have hx := hL.measureSum_nonneg hz
      have hy := hM.measureSum_nonneg hz
      have hs : 8*(h*measureSum M z) ≤ δ :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM.measureSum_le hz) hh)
          (by norm_num : (0:ℝ) ≤ 8)).trans hsm
      obtain ⟨hb,hb'⟩ := bounds hδ h1 hh hy hs
      obtain ⟨hu,hu'⟩ := he z hz
      obtain ⟨ht,ht'⟩ := hv z hz
      have hlow := (ev_mono (by positivity : 0 ≤ (1+2*δ)*h)
        (ev_nonneg (by positivity) hx) ht).trans (hb.trans hu)
      have hhigh := (hu'.trans hb').trans (ev_mono hh hy ht')
      rw [ev_add (by positivity) (by positivity) hx] at hlow
      rw [ev_add hh (by positivity) hx] at hhigh
      rw [Nat.cast_succ, show ((n:ℝ)+1)*h = h+n*h by ring, mul_add]
      exact ⟨hlow,hhigh⟩

private theorem ev_rescale (ha : 0 < a) (hx : 0 ≤ x) (hk : 0 < k) :
    a⁻¹ * ev (k * a⁻¹) x = x/(a+k*x) := by
  unfold ev
  field_simp

private theorem ev_rescale_one (ha : 0 < a) (hx : 0 ≤ x) :
    a⁻¹ * ev a⁻¹ x = sa a x := by
  simpa [sa, add_comm] using ev_rescale ha hx (k := 1) (by norm_num)

private theorem atom_pos (hL : positive L) (hC : 0 < mass L)
    (ha : 0 < a) (hq : 1 < q) :
    ∃ M, positive M ∧ ∀ z : ℝ, 0 < z →
      measureSum M z ≤ sa a (measureSum L z) ∧ sa a (measureSum L z) ≤ q * measureSum M z := by
  let δ := min 1 ((q-1)/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have h₁ : δ ≤ 1 := min_le_left _ _
  have h₂ : 1+2*δ ≤ q := by linarith [show δ ≤ (q-1)/2 from min_le_right _ _]
  obtain ⟨n,hn⟩ := exists_nat_gt (8*a⁻¹ * mass L / δ)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let h := a⁻¹ / (n:ℝ)
  have hh : 0 < h := by unfold h; positivity
  have hsmall : 8 * (h * mass L) ≤ δ := by
    unfold h
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hn']
    linarith [(div_lt_iff₀ hδ).mp hn]
  obtain ⟨M,hM,_,_,hv⟩ := iterate hL hC hδ h₁ hh.le hsmall n
  obtain ⟨N,hN,_,he⟩ := hM.scale (inv_pos.mpr ha).le
  refine ⟨N,hN, fun z hz => ?_⟩
  have hx := hL.measureSum_pos hC hz
  have hnh : (n:ℝ)*h = a⁻¹ := by unfold h; field_simp
  obtain ⟨hu,hu'⟩ := hv z hz
  rw [hnh] at hu hu'
  rw [he]
  constructor
  · exact (mul_le_mul_of_nonneg_left hu' (inv_pos.mpr ha).le).trans_eq (ev_rescale_one ha hx.le)
  · have hq' : 0 < q := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (inv_pos.mpr ha).le) hq'.le)
    rw [ev_rescale ha hx.le (by positivity)]
    unfold sa
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : a+(1+2*δ)*measureSum L z ≤ q*(measureSum L z+a) := by
      nlinarith [mul_le_mul_of_nonneg_right h₂ hx.le]
    nlinarith only [mul_le_mul_of_nonneg_left hb hx.le]

theorem positive.atom (hL : positive L) (hC : 0 < mass L)
    (ha : 0 ≤ a) (hq : 1 < q) :
    ∃ M, positive M ∧ ∀ z : ℝ, 0 < z →
      measureSum M z ≤ sa a (measureSum L z) ∧ sa a (measureSum L z) ≤ q * measureSum M z := by
  rcases ha.eq_or_lt with ha | ha
  · subst a
    refine ⟨[(1,0)], by simp, fun z hz => ?_⟩
    have hx := hL.measureSum_pos hC hz
    simpa [sa, hz.ne', hx.ne'] using hq.le
  · exact atom_pos hL hC ha hq

end LogEuler.Plane.Rough.Pole
