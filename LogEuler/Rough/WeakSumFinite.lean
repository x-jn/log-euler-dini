/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakSumScalar
public import LogEuler.Rough.WeakSumPair
public import LogEuler.Rough.WeakProductWeight

/-! Summation of the diagonal commutator estimate with signed weights. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace LogEuler.Plane.Rough.Weak.ResolventSum
open Pole

variable {A g : Spec} {B l u : ℝ} {T : List Term} {n : ℕ}

private theorem pair_cons (A g : Spec) (t : Term) (T : List Term) :
    pair A g (value (t :: T)) = fun x =>
      (t.1 : ℂ) * pair A g (productWeight t.2.1 t.2.2) x + pair A g (value T) x := by
  funext x
  simp only [pair, value, productWeight, R, List.map_cons, List.sum_cons,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

private theorem cost_cons {t : Term} (hr : finite (R t.2.1) g) (ht : finite (cost T) g) :
    finite (cost (t :: T)) g ∧
      energy (cost (t :: T)) g = |t.1| * energy (R t.2.1) g + energy (cost T) g := by
  have he : (fun k => cost (t :: T) k * ‖g k‖ ^ 2) =
      fun k => |t.1| * (R t.2.1 k * ‖g k‖ ^ 2) + cost T k * ‖g k‖ ^ 2 := by
    funext k
    simp only [cost, List.map_cons, List.sum_cons, R, add_mul, mul_assoc]
  unfold finite at hr ht
  unfold finite energy
  rw [he]
  exact ⟨(hr.const_mul _).add ht, by rw [integral_add (hr.const_mul _) ht, integral_const_mul]⟩

/-- Summation preserves integrability of both the commutator kernel and the
absolute energy cost. The bound for one product will be supplied by the
resolvent calculation. -/
theorem finite_bound (hA : Strain A B) (hg : L2 g) (hl : 0 < l) (hb : band l u g)
    (hT : Valid n T)
    (hterm : ∀ (b : ℝ) (L : List ℝ), 0 ≤ b → L.length < n →
      (∀ t ∈ L, 0 ≤ t ∧ t ≤ b) →
        ‖trilinear A (mul (productWeight b L) g) g -
          trilinear A g (mul (productWeight b L) g)‖ ≤
          8 * (n : ℝ) * B * energy (R b) g) :
    Integrable (pair A g (value T)) μ ∧ finite (cost T) g ∧
      ‖∫ x, pair A g (value T) x ∂μ‖ ≤ 8 * (n : ℝ) * B * energy (cost T) g := by
  induction T with
  | nil =>
    have he : pair A g (value []) = (fun _ => 0) := by funext x; simp [pair, value]
    simp [he, cost, finite, energy]
  | cons t T ih =>
    obtain ⟨ht, hn, hL⟩ := hT _ (List.mem_cons_self ..)
    obtain ⟨hi,hf,hbound⟩ := ih (fun v hv => hT v (List.mem_cons_of_mem _ hv))
    obtain ⟨hc, henergy⟩ := cost_cons (t := t) (Product.finite_R hg hb hl ht) hf
    obtain ⟨hp, he⟩ := pair_integral hA hg hb (Product.l2_product hg hb hl ht hL)
    rw [pair_cons]
    refine ⟨(hp.const_mul _).add hi, hc, ?_⟩
    rw [integral_add (hp.const_mul _) hi, integral_const_mul, he, henergy]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hterm _ _ ht hn hL) (abs_nonneg _))
      hbound).trans_eq ?_
    ring

end LogEuler.Plane.Rough.Weak.ResolventSum
