/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PoleIterate
import Mathlib.Tactic.FieldSimp

/-! Closure under composition and approximation of the elementary logarithm. -/
@[expose] public section
noncomputable section
open Set
namespace LogEuler.Plane.Rough.Pole

variable {L M : List (ℝ × ℝ)} {x y z a q : ℝ}

theorem positive.comp (hL : positive L) (hC : 0 < mass L) (hM : positive M) (hq : 1 < q) :
    ∃ N, positive N ∧ ∀ z : ℝ, 0 < z → measureSum N z ≤ measureSum M (measureSum L z) ∧
      measureSum M (measureSum L z) ≤ q * measureSum N z := by
  induction M with
  | nil => exact ⟨[], by simp⟩
  | cons p M ih =>
    obtain ⟨⟨hw, hp⟩,hM⟩ := positive_cons.mp hM
    obtain ⟨N,hN,hv⟩ := ih hM
    obtain ⟨A,hA,ha⟩ := hL.atom hC hp hq
    obtain ⟨B,hB,_,hb⟩ := hA.scale hw
    refine ⟨B ++ N,positive_append.mpr ⟨hB,hN⟩,fun z hz => ?_⟩
    obtain ⟨hu,hu'⟩ := hv z hz
    obtain ⟨ht,ht'⟩ := ha z hz
    rw [measureSum_append,hb,measureSum_cons,mul_add]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left ht hw) hu,
      add_le_add (by rw [mul_left_comm q]; exact mul_le_mul_of_nonneg_left ht' hw) hu'⟩

private theorem ratio_sa (ha : 0 ≤ a) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ q*x) (hq : 1 < q) :
    sa a y ≤ q * sa a x := by
  have hy' := hx.trans_le hxy
  have hq' : 0 < q := by linarith
  unfold sa
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right hy (by positivity : 0 ≤ y+a)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_left hxy _))

private theorem ratio (hL : positive L) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ q*x) (hq : 1 < q) :
    measureSum L y ≤ q * measureSum L x := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨⟨hw,hp⟩,hL⟩ := positive_cons.mp hL
    rw [measureSum_cons, measureSum_cons, mul_add, mul_left_comm q]
    exact add_le_add (mul_le_mul_of_nonneg_left (ratio_sa hp hx hxy hy hq) hw) (ih hL)


private theorem choose_ratio (hq : 1 < q) : ∃ r : ℝ, 1 < r ∧ r^3 ≤ q := by
  let t := min 1 ((q-1)/7)
  have ht : 0 < t := lt_min (by norm_num) (by linarith)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (q-1)/7 := min_le_right _ _
  have ht3 : t^2 ≤ t := by nlinarith
  exact ⟨1+t,by linarith, by nlinarith [mul_le_mul_of_nonneg_right ht3 ht.le]⟩

/-- The composition of positive approximable functions is approximable.
Only positivity of the inner function is needed. -/
theorem Approx.comp {F G : ℝ → ℝ} (hF : Approx F) (hG : Approx G)
    (hpos : ∀ z : ℝ, 0 < z → 0 < G z) : Approx (fun z => F (G z)) := by
  intro l u q hl hlu hq
  obtain ⟨r,hr,hq'⟩ := choose_ratio hq
  have hr' : 0 < r := by linarith
  obtain ⟨L,hL,hlow,hhigh⟩ := hG l u r hl hlu hr
  have hl' : 0 < measureSum L l := by
    have hp := (hpos l hl).trans_le (hhigh l ⟨le_rfl,hlu⟩)
    exact pos_of_mul_pos_right hp hr'.le
  have hc := hl'.trans_le (hL.measureSum_le hl)
  have hub : ∀ z ∈ Icc l u, G z ∈ Icc (measureSum L l) (r * mass L) := by
    intro z hz
    have hz' := hl.trans_le hz.1
    exact ⟨(hL.mono hl hz.1).trans (hlow z hz'),
      (hhigh z hz).trans (mul_le_mul_of_nonneg_left (hL.measureSum_le hz') hr'.le)⟩
  obtain ⟨M,hM,hm₁,hm₂⟩ := hF _ _ r hl' (le_trans (hub l ⟨le_rfl,hlu⟩).1
    (hub l ⟨le_rfl,hlu⟩).2) hr
  obtain ⟨N,hN,hn⟩ := hL.comp hc hM hr
  refine ⟨N,hN,fun z hz => ?_,fun z hz => ?_⟩
  · exact (hn z hz).1.trans ((hM.mono (hL.measureSum_pos hc hz) (hlow z hz)).trans
      (hm₁ _ (hpos z hz)))
  · have hz' := hl.trans_le hz.1
    have ht := ratio hM (hL.measureSum_pos hc hz') (hlow z hz') (hhigh z hz) hr
    calc
      F (G z) ≤ r * measureSum M (G z) := hm₂ _ (hub z hz)
      _ ≤ r * (r * measureSum M (measureSum L z)) := mul_le_mul_of_nonneg_left ht hr'.le
      _ ≤ r * (r * (r * measureSum N z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn z hz').2 hr'.le) hr'.le
      _ = r^3 * measureSum N z := by ring
      _ ≤ q * measureSum N z := mul_le_mul_of_nonneg_right hq' (hN.measureSum_nonneg hz')

end LogEuler.Plane.Rough.Pole
