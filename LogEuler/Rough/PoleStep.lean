/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PoleBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A finite positive step for the rational map x ↦ x/(1+h x).
Coincident poles are handled by lowering one of the two poles. -/
@[expose] public section
noncomputable section
namespace LogEuler.Plane.Rough.Pole

variable {L M : List (ℝ × ℝ)} {x y z a b c d r δ s : ℝ}

theorem positive.scale (hL : positive L) (hr : 0 ≤ r) :
    ∃ M, positive M ∧ mass M = r * mass L ∧ ∀ z : ℝ, measureSum M z = r * measureSum L z := by
  induction L with
  | nil => exact ⟨[], positive_nil, by simp⟩
  | cons p L ih =>
    obtain ⟨hp, hL⟩ := positive_cons.mp hL
    obtain ⟨M, hM, hm, hv⟩ := ih hL
    refine ⟨(r * p.1, p.2) :: M, positive_cons.mpr ⟨⟨mul_nonneg hr hp.1, hp.2⟩, hM⟩, ?_, ?_⟩
    · simp [hm, mul_add]
    · intro z
      simp [hv, mul_add, mul_assoc]

private def Mix (C : ℝ) (lo hi : ℝ → ℝ) : Prop :=
  ∃ L, positive L ∧ mass L = C ∧ ∀ z : ℝ, 0 < z → lo z ≤ measureSum L z ∧ measureSum L z ≤ hi z

private theorem Mix.mul {f g : ℝ → ℝ} (h : Mix c f g) (hr : 0 ≤ r) :
    Mix (r*c) (fun z => r * f z) (fun z => r * g z) := by
  obtain ⟨L, hL, rfl, hf⟩ := h
  obtain ⟨M, hM, hm, hv⟩ := hL.scale hr
  refine ⟨M, hM, hm, fun z hz => ?_⟩
  rw [hv]
  exact ⟨mul_le_mul_of_nonneg_left (hf z hz).1 hr, mul_le_mul_of_nonneg_left (hf z hz).2 hr⟩

private theorem Mix.add {f g u v : ℝ → ℝ} (h : Mix c f g) (k : Mix d u v) :
    Mix (c+d) (fun z => f z + u z) (fun z => g z + v z) := by
  obtain ⟨L, hL, rfl, hf⟩ := h
  obtain ⟨M, hM, rfl, hu⟩ := k
  refine ⟨L ++ M, positive_append.mpr ⟨hL,hM⟩, mass_append L M, fun z hz => ?_⟩
  rw [measureSum_append]
  exact ⟨add_le_add (hf z hz).1 (hu z hz).1, add_le_add (hf z hz).2 (hu z hz).2⟩

private theorem Mix.congr {f g u v : ℝ → ℝ} (h : Mix c f g) (hm : c = d)
    (hf : ∀ z : ℝ, f z = u z) (hg : ∀ z : ℝ, g z = v z) : Mix d u v := by
  rwa [← hm, ← funext hf, ← funext hg]

private theorem pair_algebra (hc : 0 < c) (hd : 0 ≤ d) (hdc : d < c) (hz : 0 < z) :
    c / (c-d) * sa c z - d / (c-d) * sa d z = sa c z * sa d z := by
  unfold sa
  have := sub_pos.mpr hdc
  field_simp
  ring

private theorem pair_bounds (ha : 0 ≤ a) (hac : a ≤ c) (hc : 0 < c)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hs : 0 ≤ s) (hsmall : 8*s ≤ δ) :
    Mix (1 - s) (fun z => (sa a z + sa c z)/2 - (1+δ)*s*sa a z*sa c z)
      (fun z => (sa a z + sa c z)/2 - s*sa a z*sa c z) := by
  let d := min a (c / (1+δ))
  have hd : 0 ≤ d := le_min ha (by positivity)
  have hda : d ≤ a := min_le_left _ _
  have hdc' : d * (1+δ) ≤ c := (le_div_iff₀ (by positivity : 0 < 1+δ)).mp (min_le_right _ _)
  have hdc : d < c := (min_le_right _ _).trans_lt (div_lt_self hc (by linarith : 1 < 1+δ))
  have had : a ≤ d * (1+δ) := by
    unfold d
    rcases le_total a (c / (1+δ)) with he | he
    · rw [min_eq_left he]
      nlinarith
    · rw [min_eq_right he, div_mul_cancel₀ _ (by positivity)]
      exact hac
  have hcoef : 0 ≤ 1/2 - s*(c/(c-d)) := by
    rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hdc)]
    have hgap : 2*s*(1+δ) ≤ δ := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hgap hc.le
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+δ)
    nlinarith only [hh, hdc']
  have hcd := sub_pos.mpr hdc
  refine ⟨[(1/2,a), (1/2 - s*(c/(c-d)),c), (s*(d/(c-d)),d)], ?_, ?_, ?_⟩
  · simp only [positive_cons, positive_nil, and_true]
    exact ⟨⟨by norm_num, ha⟩, ⟨hcoef,hc.le⟩, by positivity, hd⟩
  · simp only [mass_cons, mass_nil]
    field_simp
    ring
  · intro z hz
    simp only [measureSum_cons, measureSum_nil]
    have hm : sa d z ≤ (1+δ)*sa a z := by
      unfold sa
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity : 0 < z+d) (by positivity : 0 < z+a)]
      have hx : z + a ≤ (1+δ)*(z+d) := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hx hz.le]
    have hsa : sa a z ≤ sa d z := sa_anti hd hda hz
    have he := pair_algebra hc hd hdc hz
    have hn := mul_nonneg hs (sa_pos hc.le hz).le
    constructor
    · linear_combination (s * sa c z) * hm + s * he
    · linear_combination (s * sa c z) * hsa - s * he

private theorem pair_all (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hs : 0 ≤ s) (hsmall : 8*s ≤ δ) :
    Mix (1 - s) (fun z => (sa a z + sa b z)/2 - (1+δ)*s*sa a z*sa b z)
      (fun z => (sa a z + sa b z)/2 - s*sa a z*sa b z) := by
  by_cases ht : 0 < max a b
  · have h := pair_bounds (le_min ha hb) (min_le_max : min a b ≤ max a b) ht hδ h1 hs hsmall
    rcases le_total a b with hab | hba
    · rwa [min_eq_left hab, max_eq_right hab] at h
    · rw [min_eq_right hba, max_eq_left hba] at h
      exact h.congr rfl (fun z => by ring) (fun z => by ring)
  · have ha0 : a = 0 := le_antisymm ((le_max_left a b).trans (not_lt.mp ht)) ha
    have hb0 : b = 0 := le_antisymm ((le_max_right a b).trans (not_lt.mp ht)) hb
    subst a b
    refine ⟨[(1-s,0)], by simp; linarith, by simp, fun z hz => ?_⟩
    have he : sa 0 z = 1 := by simp [sa, hz.ne']
    simp only [measureSum_cons, he, measureSum_nil]
    constructor <;> nlinarith

private theorem sum_mix (hL : positive L)
    {f g u v : ℝ → ℝ}
    (hp : ∀ a : ℝ, 0 ≤ a → Mix c (fun z => f z + sa a z * u z) (fun z => g z + sa a z * v z)) :
    Mix (mass L * c) (fun z => mass L * f z + measureSum L z * u z)
      (fun z => mass L * g z + measureSum L z * v z) := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons p L ih =>
    obtain ⟨⟨hw,ha⟩,hL⟩ := positive_cons.mp hL
    apply (((hp p.2 ha).mul hw).add (ih hL)).congr
    · rw [mass_cons, add_mul]
    · intro z
      rw [mass_cons, measureSum_cons]
      ring
    · intro z
      rw [mass_cons, measureSum_cons]
      ring

private theorem all_pairs (hL : positive L)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hs : 0 ≤ s) (hsmall : 8*s ≤ δ) :
    Mix (mass L * (mass L * (1 - s)))
      (fun z => mass L * (measureSum L z / 2) + measureSum L z * (mass L/2 - (1+δ)*s*measureSum L z))
      (fun z => mass L * (measureSum L z / 2) + measureSum L z * (mass L/2 - s*measureSum L z)) := by
  apply sum_mix hL
  intro a ha
  have h : Mix (mass L * (1 - s))
      (fun z => mass L * (sa a z/2) + measureSum L z * (1/2 - (1+δ)*s*sa a z))
      (fun z => mass L * (sa a z/2) + measureSum L z * (1/2 - s*sa a z)) := by
    apply sum_mix hL
    intro b hb
    exact (pair_all ha hb hδ h1 hs hsmall).congr rfl (fun z => by ring) (fun z => by ring)
  exact h.congr rfl (fun z => by ring) (fun z => by ring)

theorem positive.step {h : ℝ} (hL : positive L) (hC : 0 < mass L)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hh : 0 ≤ h) (hsmall : 8 * (h * mass L) ≤ δ) :
    ∃ M, positive M ∧ mass M = mass L * (1 - h * mass L) ∧
      ∀ z : ℝ, 0 < z → measureSum L z - (1+δ)*h*(measureSum L z)^2 ≤ measureSum M z ∧
        measureSum M z ≤ measureSum L z - h*(measureSum L z)^2 := by
  have hpair := all_pairs hL hδ h1 (mul_nonneg hh hC.le) hsmall
  exact (hpair.mul (inv_pos.mpr hC).le).congr (by field_simp)
    (fun z => by field_simp; ring) (fun z => by field_simp; ring)

end LogEuler.Plane.Rough.Pole
