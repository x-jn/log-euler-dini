/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Symbol

/-! Positive rational lower approximations on a finite spectral window. -/
@[expose] public section
noncomputable section
open Set
namespace LogEuler.Plane.Rough.Pole

/-- On the positive axis the zero pole gives the constant function one. -/
def sa (a z : ℝ) : ℝ := z / (z + a)

/-- Pairs are recorded in the order (weight, pole). Repeated poles are allowed. -/
def measureSum (L : List (ℝ × ℝ)) (z : ℝ) : ℝ :=
  (L.map fun p => p.1 * sa p.2 z).sum

def positive (L : List (ℝ × ℝ)) : Prop :=
  ∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2

def mass (L : List (ℝ × ℝ)) : ℝ := (L.map Prod.fst).sum

/-- Domination holds on the entire positive axis, precision on the requested window. -/
def Approx (F : ℝ → ℝ) : Prop :=
  ∀ l u q : ℝ, 0 < l → l ≤ u → 1 < q →
    ∃ L : List (ℝ × ℝ), positive L ∧ (∀ z : ℝ, 0 < z → measureSum L z ≤ F z) ∧
      ∀ z ∈ Icc l u, F z ≤ q * measureSum L z

variable {L M : List (ℝ × ℝ)} {p : ℝ × ℝ} {a x y z : ℝ}

@[simp] theorem measureSum_nil (z : ℝ) : measureSum [] z = 0 := by simp [measureSum]

@[simp] theorem measureSum_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) (z : ℝ) :
    measureSum (p :: L) z = p.1 * sa p.2 z + measureSum L z := by simp [measureSum]

@[simp] theorem mass_nil : mass [] = 0 := by simp [mass]

@[simp] theorem mass_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    mass (p :: L) = p.1 + mass L := by simp [mass]

@[simp] theorem positive_nil : positive [] := by simp [positive]

@[simp] theorem positive_cons :
    positive (p :: L) ↔ (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ positive L := by simp [positive]

@[simp] theorem measureSum_append (L M : List (ℝ × ℝ)) (z : ℝ) :
    measureSum (L ++ M) z = measureSum L z + measureSum M z := by simp [measureSum]

@[simp] theorem mass_append (L M : List (ℝ × ℝ)) :
    mass (L ++ M) = mass L + mass M := by simp [mass]

@[simp] theorem positive_append : positive (L ++ M) ↔ positive L ∧ positive M := by
  constructor
  · exact fun h => ⟨fun p hp => h p (List.mem_append.mpr (Or.inl hp)),
      fun p hp => h p (List.mem_append.mpr (Or.inr hp))⟩
  · exact fun ⟨hl, hm⟩ p hp => (List.mem_append.mp hp).elim (hl p) (hm p)

theorem sa_pos (ha : 0 ≤ a) (hz : 0 < z) : 0 < sa a z := by unfold sa; positivity

theorem sa_le_one (ha : 0 ≤ a) (hz : 0 < z) : sa a z ≤ 1 := by
  unfold sa
  exact (div_le_one (by positivity : 0 < z + a)).mpr (by linarith)

theorem sa_mono (ha : 0 ≤ a) (hx : 0 < x) (hxy : x ≤ y) : sa a x ≤ sa a y := by
  unfold sa
  have hy := hx.trans_le hxy
  rw [div_le_div_iff₀ (by positivity : 0 < x + a) (by positivity : 0 < y + a)]
  nlinarith [mul_le_mul_of_nonneg_right hxy ha]

theorem sa_anti {b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hz : 0 < z) : sa b z ≤ sa a z :=
  div_le_div_of_nonneg_left hz.le (by positivity) (by linarith)

theorem positive.mass_nonneg (h : positive L) : 0 ≤ mass L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp, hL⟩ := positive_cons.mp h
    rw [mass_cons]
    exact add_nonneg hp.1 (ih hL)

theorem positive.measureSum_nonneg (h : positive L) (hz : 0 < z) : 0 ≤ measureSum L z := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp, hL⟩ := positive_cons.mp h
    rw [measureSum_cons]
    exact add_nonneg (mul_nonneg hp.1 (sa_pos hp.2 hz).le) (ih hL)

theorem positive.measureSum_le (h : positive L) (hz : 0 < z) : measureSum L z ≤ mass L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp, hL⟩ := positive_cons.mp h
    rw [measureSum_cons, mass_cons]
    exact add_le_add (mul_le_of_le_one_right hp.1 (sa_le_one hp.2 hz)) (ih hL)

theorem positive.mono (h : positive L) (hx : 0 < x) (hxy : x ≤ y) :
    measureSum L x ≤ measureSum L y := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp, hL⟩ := positive_cons.mp h
    rw [measureSum_cons, measureSum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (sa_mono hp.2 hx hxy) hp.1) (ih hL)

end LogEuler.Plane.Rough.Pole
