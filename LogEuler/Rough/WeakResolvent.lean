/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakResolventLinear

/-! The resolvent commutator as eight terms controlled by the strain. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ComplexConjugate
namespace LogEuler.Plane.Rough.Weak

variable {A f g : Spec} {B l u b : ℝ} {k : Point}

private def coord (i : Bool) : Point → ℝ := if i then Prod.fst else Prod.snd

private theorem coord_cases (i : Bool) : coord i = Prod.fst ∨ coord i = Prod.snd := by
  cases i <;> simp [coord]

private theorem coord_meas (i : Bool) : Measurable (coord i) := by
  cases i
  · exact measurable_snd
  · exact measurable_fst

private theorem coord_abs (i : Bool) (k : Point) : |coord i k| ≤ ‖k‖ := by
  cases i
  · exact norm_snd_le k
  · exact norm_fst_le k

private theorem coord_sq (i : Bool) (k : Point) : (coord i k)^2 ≤ Plane.sq k := by
  cases i
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

private def component (b : ℝ) (i : Bool) (f : Spec) : Spec :=
  mul (fun k => coord i k * R b k) f

private theorem component_l2 (hf : L2 f) (hl : 0 < l) (hf' : band l u f)
    (hb : 0 ≤ b) (i : Bool) : L2 (component b i f) := by
  refine hf.mul_band hf' ((coord_meas i).mul (measurable_R b)) (C := √u * (1/l)) ?_
  intro k hk
  rw [abs_mul]
  exact mul_le_mul (abs_le_sqrt ((coord_sq i k).trans hk.2)) (R_le hl hb hk)
    (abs_nonneg _) (sqrt_nonneg _)

private theorem component_band (hf' : band l u f) (b : ℝ) (i : Bool) :
    band l u (component b i f) := hf'.mul _

private theorem finite_R (hf : L2 f) (hl : 0 < l) (hf' : band l u f)
    (hb : 0 ≤ b) : finite (R b) f := by
  have hm := (measurable_R b).mul (hf.1.norm.pow_const 2)
  refine (hf.2.const_mul (1/l)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with k
  by_cases hk : f k = 0
  · simp [hk]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f k‖)]
  exact mul_le_mul_of_nonneg_right (R_le hl hb (hf' k hk)) (sq_nonneg _)

private theorem component_size (hf : L2 f) (hl : 0 < l) (hf' : band l u f)
    (hb : 0 ≤ b) (i : Bool) : size (component b i f) ≤ √(energy (R b) f) := by
  apply Real.sqrt_le_sqrt
  refine integral_mono (component_l2 hf hl hf' hb i).2 (finite_R hf hl hf' hb) ?_
  intro k
  by_cases hk : f k = 0
  · simp [component, mul, hk]
  have h₀ : 0 < Plane.sq k + b :=
    (hl.trans_le (hf' k hk).1).trans_le (le_add_of_nonneg_right hb)
  have h₁ : (coord i k)^2 * R b k ≤ 1 := by
    rw [R, ← div_eq_mul_inv, div_le_one h₀]
    exact (coord_sq i k).trans (le_add_of_nonneg_right hb)
  have h₂ : (coord i k * R b k)^2 ≤ R b k := by
    rw [mul_pow, pow_two (R b k), ← mul_assoc]
    exact mul_le_of_le_one_left (inv_pos.mpr h₀).le h₁
  change ‖((coord i k * R b k : ℝ) : ℂ) * f k‖^2 ≤ R b k * ‖f k‖^2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

private def strainCoeff (A : Spec) (i j : Bool) : Spec :=
  mul (fun r => coord i r * coord j r) A

private theorem strain_integrable (hA : Strain A B) (hf : L2 f) (hg : L2 g)
    (hf' : band l u f) (hg' : band l u g) (i j : Bool) :
    Integrable (fun p : Point × Point => strainCoeff A i j p.2 *
      f (p.1-p.2) * conj (g p.1)) (volume.prod volume) := by
  refine kernel_integrable hA hf hg (K := fun _ r => strainCoeff A i j r)
    ?_ (show 0 ≤ √u + √u by positivity) ?_
  · have hm : Measurable (strainCoeff A i j) :=
      (Complex.measurable_ofReal.comp ((coord_meas i).mul (coord_meas j))).mul hA.2.1
    exact hm.comp measurable_snd
  intro k r hs hk
  have hr : ‖r‖ ≤ √u + √u := by
    calc
      ‖r‖ = ‖k - (k-r)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hg'.norm_le_sqrt hk) (hf'.norm_le_sqrt hs))
  rw [strainCoeff, mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ((coord_abs i r).trans hr) (coord_abs j r) (abs_nonneg _) (by positivity))
    (norm_nonneg _)

private def atom (A f g : Spec) (b : ℝ) (i j m n : Bool) (p : Point × Point) : ℂ :=
  strainCoeff A i j p.2 * component b m f (p.1-p.2) * conj (component b n g p.1)

private def Cost (U : Point × Point → ℂ) (D : ℝ) : Prop :=
  Integrable U (volume.prod volume) ∧ ‖∫ p, U p ∂volume.prod volume‖ ≤ D

private theorem Cost.add {U V : Point × Point → ℂ} {C D : ℝ} (hu : Cost U C) (hv : Cost V D) :
    Cost (U + V) (C+D) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  simp only [Pi.add_apply, integral_add hu.1 hv.1]
  exact (norm_add_le _ _).trans (add_le_add hu.2 hv.2)

private theorem Cost.sub {U V : Point × Point → ℂ} {C D : ℝ} (hu : Cost U C) (hv : Cost V D) :
    Cost (U - V) (C+D) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  simp only [Pi.sub_apply, integral_sub hu.1 hv.1]
  exact (norm_sub_le _ _).trans (add_le_add hu.2 hv.2)

private theorem atom_cost (hA : Strain A B) (hf : L2 f) (hg : L2 g) (hl : 0 < l)
    (hu : l ≤ u) (hf' : band l u f) (hg' : band l u g) (hb : 0 ≤ b) (i j m n : Bool) :
    Cost (atom A f g b i j m n) (B * √(energy (R b) f) * √(energy (R b) g)) := by
  have h₁ := component_l2 hf hl hf' hb m
  have h₂ := component_l2 hg hl hg' hb n
  have h₃ := component_band hf' b m
  have h₄ := component_band hg' b n
  have hi : Integrable (atom A f g b i j m n) (volume.prod volume) :=
    strain_integrable hA h₁ h₂ h₃ h₄ i j
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  have hC := hA.2.2.2.2 _ _ (coord_cases i) (coord_cases j) _ _ h₁ h₂ l u hl hu h₃ h₄
  refine hC.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (component_size hf hl hf' hb m) hA.1)
    (component_size hg hl hg' hb n) (sqrt_nonneg _) (mul_nonneg hA.1 (sqrt_nonneg _))

/-- For a fixed coordinate of the difference of squares there are two cross
product components, with the coordinate applied on either side. -/
private def block (A f g : Spec) (b : ℝ) (i : Bool) : Point × Point → ℂ :=
  (atom A f g b i true i false - atom A f g b i false i true) +
  (atom A f g b i true false i - atom A f g b i false true i)

private def coeff (b : ℝ) (i j m n : Bool) (k r : Point) : ℝ :=
  (coord i r * coord j r) * (coord m (k-r) * R b (k-r)) * (coord n k * R b k)

private def blockCoeff (b : ℝ) (i : Bool) (k r : Point) : ℝ :=
  (coeff b i true i false k r - coeff b i false i true k r) +
  (coeff b i true false i k r - coeff b i false true i k r)

private theorem block_eq (A f g : Spec) (b : ℝ) (i : Bool) (k r : Point) :
    block A f g b i (k,r) = (blockCoeff b i k r : ℂ) * (A r * f (k-r) * conj (g k)) := by
  have h (i j m n : Bool) :
      atom A f g b i j m n (k,r) = (coeff b i j m n k r : ℂ) *
        (A r * f (k-r) * conj (g k)) := by
    simp only [atom, strainCoeff, component, mul, map_mul, Complex.conj_ofReal,
      coeff, Complex.ofReal_mul]
    ring
  simp only [block, Pi.add_apply, Pi.sub_apply, h, blockCoeff,
    Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul]

/-- In each coordinate i the factor at k-r pairs with cross r k, and the
factor at k pairs with cross r (k-r), equal to cross r k. -/
private theorem block_coeff_eq (b : ℝ) (i : Bool) (k r : Point) :
    blockCoeff b i k r = cross r k * (coord i r * (coord i (k-r) + coord i k)) *
      R b (k-r) * R b k := by
  have hc : cross r (k-r) = cross r k := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring
  calc
    _ = (cross r k * coord i (k-r) + cross r (k-r) * coord i k) *
        coord i r * R b (k-r) * R b k := by
      have h₁ : coord true = (Prod.fst : Point → ℝ) := rfl
      have h₂ : coord false = (Prod.snd : Point → ℝ) := rfl
      simp only [blockCoeff, coeff, h₁, h₂, cross]
      ring
    _ = _ := by rw [hc]; ring

private theorem coeff_identity (hl : 0 < l) (hb : 0 ≤ b) {r : Point}
    (hs : l ≤ Plane.sq (k-r)) (hk : l ≤ Plane.sq k) :
    cross r k * (R b (k-r) - R b k) =
      blockCoeff b true k r + blockCoeff b false k r := by
  have h₁ : 0 < Plane.sq (k-r) + b :=
    (hl.trans_le hs).trans_le (le_add_of_nonneg_right hb)
  have h₂ : 0 < Plane.sq k + b :=
    (hl.trans_le hk).trans_le (le_add_of_nonneg_right hb)
  have he : R b (k-r) - R b k =
      (Plane.sq k - Plane.sq (k-r)) * R b (k-r) * R b k := by
    unfold R
    field_simp
    ring
  rw [he, block_coeff_eq, block_coeff_eq]
  simp [Plane.sq, coord]
  ring

private theorem form_diff (hl : 0 < l) (hf' : band l u f) (hg' : band l u g) (hb : 0 ≤ b)
    (A : Spec) (p : Point × Point) :
    form A (mul (R b) f) g p.1 p.2 - form A f (mul (R b) g) p.1 p.2 =
      (block A f g b true + block A f g b false) p := by
  rcases p with ⟨k,r⟩
  rw [Pi.add_apply, block_eq, block_eq, ← add_mul, ← Complex.ofReal_add]
  by_cases hs : f (k-r) = 0
  · simp [form, mul, hs]
  by_cases hk : g k = 0
  · simp [form, mul, hk]
  rw [← coeff_identity hl hb (hf' _ hs).1 (hg' _ hk).1]
  simp only [form, mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sub]
  ring

/-- The resolvent commutator on a positive spectral band. The pole itself
may equal zero, since neither input uses zero frequency. -/
theorem resolvent_comm (hA : Strain A B) (hf : L2 f) (hg : L2 g) (hl : 0 < l)
    (hu : l ≤ u) (hf' : band l u f) (hg' : band l u g) (hb : 0 ≤ b) :
    ‖trilinear A (mul (R b) f) g - trilinear A f (mul (R b) g)‖ ≤
      8 * B * √(energy (R b) f) * √(energy (R b) g) := by
  have h₁ := hf.mul_band hf' (measurable_R b) (fun _ => R_le hl hb)
  have h₂ := hg.mul_band hg' (measurable_R b) (fun _ => R_le hl hb)
  have i₁ := form_integrable hA h₁ hg hg'
  have i₂ := form_integrable hA hf h₂ (hg'.mul (R b))
  let C := B * √(energy (R b) f) * √(energy (R b) g)
  have H := atom_cost hA hf hg hl hu hf' hg' hb
  have h (i : Bool) : Cost (block A f g b i) ((C+C) + (C+C)) :=
    ((H i true i false).sub (H i false i true)).add
      ((H i true false i).sub (H i false true i))
  rw [trilinear_eq_prod hA h₁ hg hg', trilinear_eq_prod hA hf h₂ (hg'.mul (R b))]
  change ‖(∫ p, Function.uncurry (form A (mul (R b) f) g) p ∂volume.prod volume) -
      (∫ p, Function.uncurry (form A f (mul (R b) g)) p ∂volume.prod volume)‖ ≤ _
  rw [← integral_sub i₁ i₂]
  have he : (fun p => Function.uncurry (form A (mul (R b) f) g) p -
      Function.uncurry (form A f (mul (R b) g)) p) =
        block A f g b true + block A f g b false :=
    funext (form_diff hl hf' hg' hb A)
  rw [he]
  exact ((h true).add (h false)).2.trans_eq (by unfold C; ring)

end LogEuler.Plane.Rough.Weak
