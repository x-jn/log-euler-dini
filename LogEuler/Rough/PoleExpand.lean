/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PoleExpandBasic

/-! Finite powers of a positive rational symbol, retaining the largest pole of each monomial. -/
@[expose] public section
noncomputable section
open Set
namespace LogEuler.Plane.Rough.Pole

/-- Weight, largest pole and all remaining poles, with multiplicities. -/
abbrev Term := ℝ × ℝ × List ℝ

def project (T : List Term) : List (ℝ × ℝ) :=
  T.map fun u => (u.1, u.2.1)

def factors (P : List ℝ) (z : ℝ) : ℝ :=
  (P.map fun t => sa t z).prod

@[simp] theorem factors_nil (z : ℝ) : factors [] z = 1 := by simp [factors]

@[simp] theorem factors_cons (t : ℝ) (P : List ℝ) (z : ℝ) :
    factors (t :: P) z = sa t z * factors P z := by simp [factors]

/-- The term contributed by a single atom. -/
def singleTerm (p : ℝ × ℝ) : Term := (p.1, p.2, [])

/-- The smaller pole joins the tail. Equal poles retain both occurrences. -/
def attachPole (u : Term) (p : ℝ × ℝ) : Term :=
  (u.1 * p.1, max u.2.1 p.2, min u.2.1 p.2 :: u.2.2)

/-- A positive power is expanded by inserting each new pole at its first
comparison with the current maximum. There is no selected pole at order zero. -/
def expand (L : List (ℝ × ℝ)) : ℕ → List Term
  | 0 => []
  | 1 => L.map singleTerm
  | n+2 => (expand L (n+1)).flatMap fun u => L.map (attachPole u)

variable {L : List (ℝ × ℝ)} {k : ℕ} {z s : ℝ}

theorem expand_succ (L : List (ℝ × ℝ)) (hk : 0 < k) :
    expand L (k+1) = (expand L k).flatMap fun u => L.map (attachPole u) := by
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ n => rw [expand]

private theorem sum_flat (T : List Term) (L : List (ℝ × ℝ)) (f : Term → ℝ)
    (g : ℝ × ℝ → ℝ) (hm : ∀ u p, f (attachPole u p) = f u * g p) :
    ((T.flatMap fun u => L.map (attachPole u)).map f).sum =
      (T.map f).sum * (L.map g).sum := by
  have hi (u : Term) : ((L.map (attachPole u)).map f).sum = f u * (L.map g).sum := by
    induction L with
    | nil => simp
    | cons p L ih => rw [List.map_cons, List.map_cons, List.sum_cons, ih, hm,
        List.map_cons, List.sum_cons, mul_add]
  induction T with
  | nil => simp
  | cons u T ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, hi, ih, List.map_cons,
      List.sum_cons, add_mul]

/-- The initial factor d occurs just once. It is z for evaluation and one
for the mass identities. -/
private theorem power_transfer (L : List (ℝ × ℝ)) (hk : 0 < k) (d : ℝ)
    (f : Term → ℝ) (g : ℝ × ℝ → ℝ)
    (hb : ∀ p, f (singleTerm p) * d = g p)
    (hm : ∀ u p, f (attachPole u p) = f u * g p) :
    ((expand L k).map f).sum * d = (L.map g).sum ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [expand, pow_one]
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, add_mul, hb, ih,
        List.map_cons, List.sum_cons]
  | succ n hn ih =>
    rw [expand_succ L hn, sum_flat _ _ f g hm, pow_succ, ← ih]
    ring

/-- The factor with the largest pole retains its resolvent, while every
other factor retains its bounded transfer function. -/
theorem expand_eval (L : List (ℝ × ℝ)) (hk : 0 < k) (hz : 0 < z) :
    ((expand L k).map fun u => u.1 * (z+u.2.1)⁻¹ * factors u.2.2 z).sum =
      (measureSum L z)^k / z := by
  rw [eq_div_iff hz.ne']
  refine power_transfer L hk z _ (fun p => p.1 * sa p.2 z) ?_ ?_
  · intro p
    simp only [singleTerm, factors_nil, sa, div_eq_mul_inv]
    ring
  · intro u p
    rcases le_total u.2.1 p.2 with h | h
    · simp only [attachPole, max_eq_right h, min_eq_left h, factors_cons, sa, div_eq_mul_inv]
      ring
    · simp only [attachPole, max_eq_left h, min_eq_right h, factors_cons, sa, div_eq_mul_inv]
      ring

/-- Cumulative mass is an exact power at every real threshold, including
thresholds coinciding with repeated poles. -/
theorem cum_project_expand (L : List (ℝ × ℝ)) (hk : 0 < k) (s : ℝ) :
    cum (project (expand L k)) s = (cum L s)^k := by
  unfold cum project
  rw [List.map_map, ← mul_one (((expand L k).map _).sum)]
  refine power_transfer L hk 1 _ (fun p => if p.2 ≤ s then p.1 else 0) ?_ ?_
  · intro p
    simp [singleTerm]
  · intro u p
    by_cases hu : u.2.1 ≤ s <;> by_cases hp : p.2 ≤ s <;>
      simp [attachPole, max_le_iff, hu, hp]

theorem mass_project_expand (L : List (ℝ × ℝ)) (hk : 0 < k) :
    mass (project (expand L k)) = (mass L)^k := by
  unfold mass project
  rw [List.map_map, ← mul_one (((expand L k).map _).sum)]
  exact power_transfer L hk 1 _ Prod.fst (fun p => mul_one _) (fun _ _ => rfl)

/-- Every remaining pole is nonnegative and at most the displayed maximum.
A zero pole is allowed both in the tail and as the maximum. -/
theorem positive.expand_term (hL : positive L) (hk : 0 < k) {u : Term} (hu : u ∈ expand L k) :
    0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ u.2.2.length = k-1 ∧ ∀ t ∈ u.2.2, 0 ≤ t ∧ t ≤ u.2.1 := by
  induction k, hk using Nat.le_induction generalizing u with
  | base =>
    rw [expand] at hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact ⟨(hL p hp).1, (hL p hp).2, rfl, by simp [singleTerm]⟩
  | succ n hn ih =>
    rw [expand_succ L hn] at hu
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hw, ha, hlen, ht⟩ := ih hv
    obtain ⟨hc, hb⟩ := hL p hp
    dsimp only [attachPole]
    refine ⟨mul_nonneg hw hc, ha.trans (le_max_left _ _), ?_, ?_⟩
    · rw [List.length_cons, hlen]
      omega
    · intro t h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨le_min ha hb, (min_le_left _ _).trans (le_max_left _ _)⟩
      · exact ⟨(ht t h).1, (ht t h).2.trans (le_max_left _ _)⟩

theorem positive.project_expand (hL : positive L) (hk : 0 < k) :
    positive (project (expand L k)) := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
  have h := hL.expand_term hk hu
  exact ⟨h.1, h.2.1⟩

theorem factors_bounds {P : List ℝ} (hP : ∀ t ∈ P, 0 ≤ t) (hz : 0 < z) :
    0 < factors P z ∧ factors P z ≤ 1 := by
  induction P with
  | nil => simp
  | cons t P ih =>
    have ht := hP t (List.mem_cons_self ..)
    have h := ih (fun a ha => hP a (List.mem_cons_of_mem _ ha))
    rw [factors_cons]
    exact ⟨mul_pos (sa_pos ht hz) h.1,
      (mul_le_of_le_one_right (sa_pos ht hz).le h.2).trans (sa_le_one ht hz)⟩

/-- Uniform estimate for the cumulative mass under pointwise domination of
the power. The strict positivity of s is needed for a possible zero pole. -/
theorem positive.cum_project_le (hL : positive L) (hk : 0 < k) (hs : 0 < s)
    {B : ℝ} (hB : (measureSum L s)^k ≤ B) :
    cum (project (expand L k)) s ≤ (2:ℝ)^k * B := by
  rw [cum_project_expand L hk]
  refine (pow_le_pow_left₀ (hL.cum_nonneg s) (hL.cum_le_measureSum hs) k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

/-- The full finite expansion with a separate projection for integration of the
largest pole. Only the bounds involving F require a positive threshold. -/
theorem finite_expansion (hL : positive L) (hk : 0 < k)
    {F : ℝ → ℝ} (hF : ∀ s : ℝ, 0 < s → (measureSum L s)^k ≤ F s) :
    ∃ T : List Term, ∃ M : List (ℝ × ℝ),
      M = project T ∧ positive M ∧ mass M = (mass L)^k ∧
      (∀ u ∈ T, 0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ u.2.2.length = k-1 ∧
        ∀ t ∈ u.2.2, 0 ≤ t ∧ t ≤ u.2.1) ∧
      (∀ z : ℝ, 0 < z →
        (T.map fun u => u.1 * (z+u.2.1)⁻¹ * factors u.2.2 z).sum = (measureSum L z)^k / z) ∧
      (∀ s : ℝ, cum M s = (cum L s)^k) ∧
      ∀ s : ℝ, 0 < s → cum M s ≤ (2:ℝ)^k * F s :=
  ⟨expand L k, project (expand L k), rfl, hL.project_expand hk, mass_project_expand L hk,
    fun _ hu => hL.expand_term hk hu, fun _ hz => expand_eval L hk hz, cum_project_expand L hk,
    fun s hs => hL.cum_project_le hk hs (hF s hs)⟩

end LogEuler.Plane.Rough.Pole
