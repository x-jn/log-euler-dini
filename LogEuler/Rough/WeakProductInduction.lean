/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakProductBracket

/-! One resolvent bound controls products, with a loss of one copy of its
constant per factor. The largest pole remains fixed throughout the induction. -/
@[expose] public section
noncomputable section
namespace LogEuler.Plane.Rough.Weak.Product

variable {A f g : Spec} {B l u b t : ℝ} {L : List ℝ}

/-- Fix the band and the advecting field. -/
def ResolventBound (A : Spec) (B l u : ℝ) : Prop :=
  ∀ {f g : Spec} {b : ℝ}, L2 f → L2 g → band l u f → band l u g → 0 ≤ b →
    ‖bracket A (R b) f g‖ ≤ 8*B*Real.sqrt (energy (R b) f)*Real.sqrt (energy (R b) g)

private theorem extra_factor (hR : ResolventBound A B l u) (hA : Strain A B)
    (hf : L2 f) (hg : L2 g) (hl : 0 < l) (hf' : band l u f) (hg' : band l u g)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (htb : t ≤ b) (hL : ∀ s ∈ L, 0 ≤ s ∧ s ≤ b) :
    ‖bracket A (atomWeight t) (mul (productWeight b L) f) g‖ ≤
      8*B*Real.sqrt (energy (R b) f)*Real.sqrt (energy (R b) g) := by
  have hr := l2_product hf hf' hl hb hL
  have hB := hA.1
  rw [atom_bracket hA hr hg hl (hf'.mul _) hg' ht, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left (hR hr hg (hf'.mul _) hg' ht) ht).trans ?_
  calc
    _ = 8*B * (t * Real.sqrt (energy (R t) (mul (productWeight b L) f)) *
        Real.sqrt (energy (R t) g)) := by ring
    _ ≤ 8*B * (Real.sqrt (energy (R b) f) * Real.sqrt (energy (R b) g)) :=
      mul_le_mul_of_nonneg_left (energy_gain hf hg hl hf' hg' hb ht htb hL) (by positivity)
    _ = _ := by ring

theorem bound (hR : ResolventBound A B l u) (hA : Strain A B)
    (hf : L2 f) (hg : L2 g) (hl : 0 < l) (hf' : band l u f) (hg' : band l u g)
    (hb : 0 ≤ b) (hL : ∀ t ∈ L, 0 ≤ t ∧ t ≤ b) :
    ‖bracket A (productWeight b L) f g‖ ≤
      8*((L.length:ℝ)+1)*B*Real.sqrt (energy (R b) f)*Real.sqrt (energy (R b) g) := by
  induction L generalizing g with
  | nil =>
    have hw : productWeight b [] = R b := by funext k; simp [productWeight]
    simpa only [hw,List.length_nil,Nat.cast_zero,zero_add,mul_one] using hR hf hg hf' hg' hb
  | cons t L ih =>
    obtain ⟨ht,htb⟩ := hL t (List.mem_cons_self ..)
    have htail : ∀ s ∈ L, 0 ≤ s ∧ s ≤ b := fun s hs => hL s (List.mem_cons_of_mem _ hs)
    have hB := hA.1
    have hcore := ih (l2_atom hg hg' hl ht) (hg'.mul _) htail
    have hmain := hcore.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (energy_atom hg hg' hl hb ht)) (by positivity))
    have hextra := extra_factor hR hA hf hg hl hf' hg' hb ht htb htail
    rw [product_bracket]
    refine (norm_add_le _ _).trans ((add_le_add hmain hextra).trans_eq ?_)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

end LogEuler.Plane.Rough.Weak.Product
