/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Test
public import LogEuler.All.Slow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dyadic weighted Dini control after spatial rescaling

A telescoping sum controls the coarse scales. On the fine scales the
dyadic ratios of a slowly varying symbol are eventually at most 3/2.
Combining this with the halving of the spatial step gives a geometric tail.
-/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace LogEuler.Plane.Zoom

def osc (g : Field) (j : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x y : Point, ‖x-y‖ ≤ (((2:ℕ):ℝ)^j)⁻¹ ∧ r = |g x - g y|}

def deltaMod (m : ℝ → ℝ) (g : Field) (j : ℕ) : ℝ :=
  (m (((2:ℕ):ℝ)^(j+1)) - m (((2:ℕ):ℝ)^j)) * osc g j

variable {m : ℝ → ℝ} {g : Field} {a A b L M ε : ℝ}

theorem osc_nonneg (g : Field) (j : ℕ) : 0 ≤ osc g j := by
  apply Real.sSup_nonneg
  rintro _ ⟨x,y,_,rfl⟩
  exact abs_nonneg _

theorem osc_le {j : ℕ} (h : ∀ x y : Point, ‖x-y‖ ≤ ((2:ℝ)^j)⁻¹ → |g x - g y| ≤ b) :
    osc g j ≤ b := by
  simp only [osc, Nat.cast_ofNat]
  refine csSup_le ⟨0,0,0,by simp,by simp⟩ ?_
  rintro _ ⟨x,y,hxy,rfl⟩
  exact h x y hxy

/-- For bounded fields the supremum is over a nonempty, bounded set. -/
theorem le_osc (hb : ∀ z, |g z| ≤ a) {j : ℕ} {x y : Point}
    (hxy : ‖x-y‖ ≤ ((2:ℝ)^j)⁻¹) : |g x - g y| ≤ osc g j := by
  simp only [osc, Nat.cast_ofNat]
  refine le_csSup ⟨a+a,?_⟩ ⟨x,y,hxy,rfl⟩
  rintro _ ⟨u,v,_,rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hb u) (hb v))

theorem osc_isLUB (hb : ∀ z, |g z| ≤ a) (j : ℕ) :
    IsLUB {r : ℝ | ∃ x y : Point, ‖x-y‖ ≤ ((2:ℝ)^j)⁻¹ ∧ r = |g x - g y|} (osc g j) := by
  constructor
  · rintro _ ⟨x,y,hxy,rfl⟩
    exact le_osc hb hxy
  · intro b hb'
    exact osc_le fun x y hxy => hb' ⟨x,y,hxy,rfl⟩

theorem deltaMod_eq (m : ℝ → ℝ) (g : Field) (j : ℕ) :
    deltaMod m g j = (m (2^(j+1)) - m (2^j)) * osc g j := by
  simp only [deltaMod, Nat.cast_ofNat]

private theorem dyadic_mono (hs : Higher.Slowly m) (j : ℕ) :
    0 ≤ m (2^(j+1)) - m (2^j) :=
  sub_nonneg.mpr (hs.2.1 _ _ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem deltaMod_nonneg (hs : Higher.Slowly m) (g : Field) (j : ℕ) :
    0 ≤ deltaMod m g j := by
  rw [deltaMod_eq]
  exact mul_nonneg (dyadic_mono hs j) (osc_nonneg g j)

private theorem osc_shrink_cap (hL : 0 < m L) (hb : ∀ z, |g z| ≤ a) (j : ℕ) :
    osc (shrink m L g) j ≤ 2*a / m L := by
  apply osc_le
  intro x y _
  rw [shrink,shrink,← sub_div,abs_div,abs_of_pos hL,two_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb _) (hb _))) hL.le

private theorem osc_shrink_lip (hL : 0 < L) (hm : 0 < m L) (hg : Rapid g)
    (hb : ∀ z, ‖fderiv ℝ g z‖ ≤ A) (j : ℕ) :
    osc (shrink m L g) j ≤ A * L * ((2:ℝ)^j)⁻¹ / m L := by
  have hA := (norm_nonneg _).trans (hb 0)
  apply osc_le
  intro x y hxy
  rw [shrink,shrink,← sub_div,abs_div,abs_of_pos hm,← Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ hm.le
  refine ((convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg.1.differentiable (by simp) z) (fun z _ => hb z)
    (mem_univ (L • y)) (mem_univ (L • x))).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hL.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hxy (mul_nonneg hA hL.le)

private theorem low_mod (hs : Higher.Slowly m) (hL : 0 < L) (ha : 0 < a)
    (hb : ∀ z, |g z| ≤ a) (J : ℕ) :
    (∑ j ∈ Finset.range J, deltaMod m (shrink m L g) j) ≤ 2*a*(m (2^J)/m L) := by
  have hm := hs.1 L hL
  calc
    _ ≤ ∑ j ∈ Finset.range J, (m (2^(j+1)) - m (2^j)) * (2*a / m L) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [deltaMod_eq]
      exact mul_le_mul_of_nonneg_left (osc_shrink_cap hm hb j) (dyadic_mono hs j)
    _ = (m (2^J) - m 1) * (2*a / m L) := by
      rw [← Finset.sum_mul, Finset.sum_range_sub (fun j => m (2^j)), pow_zero]
    _ ≤ m (2^J) * (2*a / m L) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (hs.1 1 zero_lt_one).le) (by positivity)
    _ = _ := by ring

private theorem step_bound (hs : Higher.Slowly m) :
    ∀ᶠ L : ℝ in atTop, ∀ x ≥ L, m (x*2) ≤ (3/2)*m x := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and
    ((Slowly.ratio hs (by norm_num : (0:ℝ) < 2)).eventually
      (gt_mem_nhds (by norm_num : (1:ℝ) < 3/2))))
  filter_upwards [eventually_ge_atTop L] with y hy x hx
  obtain ⟨hx',hr⟩ := hL x (hy.trans hx)
  exact ((div_lt_iff₀ (hs.1 x hx')).mp hr).le

/-- The dyadic cutoff is chosen between `M L` and `2 M L`. The normalized
symbol is bounded by two there. -/
private theorem high_mod (hs : Higher.Slowly m) (hL : 0 < L) (hA : 0 < A)
    (hg : Rapid g) (hb : ∀ z, ‖fderiv ℝ g z‖ ≤ A)
    (hstep : ∀ x ≥ L, m (x*2) ≤ (3/2)*m x)
    (hM : 1 ≤ M) {J : ℕ} (hcut : L*M ≤ 2^J) (hJ : m (2^J) / m L ≤ 2) :
    Summable (fun k => deltaMod m (shrink m L g) (k+J)) ∧
    (∑' k, deltaMod m (shrink m L g) (k+J)) ≤ 4*A/M := by
  have hm := hs.1 L hL
  have hM' := zero_lt_one.trans_le hM
  have hstep' (k : ℕ) : m (2^(k+J+1)) ≤ (3/2) * m (2^(k+J)) := by
    rw [pow_succ]
    exact hstep _ (((le_mul_of_one_le_right hL.le hM).trans hcut).trans
      (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hu (k : ℕ) : m (2^(k+J)) ≤ (3/2)^k * (2 * m L) := by
    induction k with
    | zero => simpa using (div_le_iff₀ hm).mp hJ
    | succ k ih =>
      rw [show k+1+J = k+J+1 by omega, pow_succ' (3/2:ℝ),mul_assoc]
      exact (hstep' k).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have ht (k : ℕ) :
      deltaMod m (shrink m L g) (k+J) ≤ (A/M) * (3/4:ℝ)^k := by
    have hd : m (2^(k+J+1)) - m (2^(k+J)) ≤ (3/2)^k * m L := by
      linarith only [hstep' k, hu k]
    rw [deltaMod_eq]
    refine (mul_le_mul hd (osc_shrink_lip hL hm hg hb _) (osc_nonneg _ _) (by positivity)).trans ?_
    rw [pow_add,show (3/4:ℝ) = (3/2)/2 by norm_num,div_pow (3/2:ℝ) 2 k]
    field_simp
    exact hcut
  have hgeo : Summable (fun k : ℕ => (A/M) * (3/4:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3/4:ℝ) < 1)).mul_left _
  have hi := Summable.of_nonneg_of_le (fun k => deltaMod_nonneg hs _ (k+J)) ht hgeo
  refine ⟨hi,(hi.tsum_le_tsum ht hgeo).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- Uniform over the entire bounded Lipschitz family. For every additive
error the cutoff factor is fixed independently of the dilation and the field. -/
theorem small_mod_add (hs : Higher.Slowly m) (ha : 0 < a) (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Field}, Rapid g → (∀ x, |g x| ≤ a) →
      (∀ x, ‖fderiv ℝ g x‖ ≤ A) → Summable (deltaMod m (shrink m L g)) ∧
      (∑' j, deltaMod m (shrink m L g) j) ≤ 2*a + ε := by
  let M := max 1 (8*A/ε)
  have hM : 1 ≤ M := le_max_left _ _
  have hM' := zero_lt_one.trans_le hM
  have hsmall : 4*A/M ≤ ε/2 := by
    have hb : 8*A ≤ M*ε := (div_le_iff₀ he).mp (le_max_right _ _)
    exact (div_le_iff₀ hM').mpr (by linarith)
  have hh : 1 < min (2:ℝ) (1+ε/(4*a)) := lt_min one_lt_two
    (lt_add_of_pos_right _ (by positivity))
  have ht := (Slowly.ratio hs (by positivity : 0 < M*2)).eventually (gt_mem_nhds hh)
  filter_upwards [eventually_ge_atTop (1:ℝ), step_bound hs, ht] with L hL hstep hu
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hL hM)
    (by norm_num : (1:ℝ) < 2)
  have hj'' : (2:ℝ)^(j+1) ≤ L*(M*2) := by
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hj (by norm_num)
  have hcut : m (2^(j+1)) / m L ≤ min (2:ℝ) (1+ε/(4*a)) :=
    (div_le_div_of_nonneg_right (hs.2.1 _ _ (by positivity) hj'') (hs.1 L hL').le).trans hu.le
  intro g hg hg₀ hg₁
  obtain ⟨hi,hhi⟩ := high_mod hs hL' hA hg hg₁ hstep hM hj'.le (hcut.trans (min_le_left _ _))
  have hl := (low_mod hs hL' ha hg₀ (j+1)).trans (mul_le_mul_of_nonneg_left
    (hcut.trans (min_le_right _ _)) (by positivity))
  have hh' : 2*a*(1+ε/(4*a)) = 2*a+ε/2 := by field_simp; ring
  have hsum := (summable_nat_add_iff (j+1)).mp hi
  refine ⟨hsum,?_⟩
  rw [← hsum.sum_add_tsum_nat_add (j+1)]
  exact (add_le_add (hl.trans_eq hh') (hhi.trans hsmall)).trans_eq (by ring)

theorem small_mod {m : ℝ → ℝ} (hs : Higher.Slowly m) {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Field}, Rapid g → (∀ x, |g x| ≤ a) →
      (∀ x, ‖fderiv ℝ g x‖ ≤ A) → Summable (deltaMod m (shrink m L g)) ∧
      (∑' j, deltaMod m (shrink m L g) j) ≤ 10*a := by
  have h := small_mod_add hs ha hA (by positivity : 0 < 8*a)
  rwa [show 2*a+8*a = 10*a by ring] at h

/-- At every dyadic scale the single logarithm gives a weight between
one half and two, including the first frequency interval. -/
theorem single_delta_bounds (g : Field) (j : ℕ) :
    (1/2:ℝ)*osc g j ≤ deltaMod single g j ∧ deltaMod single g j ≤ 2 * osc g j := by
  have hq : 1 ≤ ((2:ℝ)^j)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hd : 0 < 1 + ((2:ℝ)^j)^2 := by positivity
  have hh : (2:ℝ) ≤ (1 + ((2:ℝ)^(j+1))^2) / (1 + ((2:ℝ)^j)^2) := by
    rw [le_div_iff₀ hd,pow_succ (2:ℝ) j]
    linarith
  have hu : (1 + ((2:ℝ)^(j+1))^2) / (1 + ((2:ℝ)^j)^2) ≤ 4 := by
    rw [div_le_iff₀ hd,pow_succ (2:ℝ) j]
    linarith
  have h2 : (1/2:ℝ) ≤ log 2 := by
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [deltaMod_eq,single,single,← log_div (by positivity) hd.ne']
  exact ⟨mul_le_mul_of_nonneg_right (h2.trans (log_le_log (by norm_num) hh)) (osc_nonneg g j),
    mul_le_mul_of_nonneg_right ((log_le_log (by positivity) hu).trans h4) (osc_nonneg g j)⟩

theorem single_dini (g : Field) (hs : Summable (deltaMod single g)) :
    Summable (osc g) ∧ (∑' j, osc g j) ≤ 2 * ∑' j, deltaMod single g j := by
  have h (j : ℕ) : osc g j ≤ 2 * deltaMod single g j := by
    linarith only [(single_delta_bounds g j).1]
  have hg := hs.mul_left 2
  have hi := Summable.of_nonneg_of_le (osc_nonneg g) h hg
  exact ⟨hi,(hi.tsum_le_tsum h hg).trans_eq tsum_mul_left⟩

theorem single_dini_iff (g : Field) : Summable (deltaMod single g) ↔ Summable (osc g) := by
  refine ⟨fun h => (single_dini g h).1,fun h => ?_⟩
  exact Summable.of_nonneg_of_le (deltaMod_nonneg Higher.single_slow g)
    (fun j => (single_delta_bounds g j).2) (h.mul_left 2)

/-- Ordinary dyadic Dini sum in the exact single-logarithmic case. -/
theorem small_dini (ha : 0 < a) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Field}, Rapid g → (∀ x, |g x| ≤ a) →
      (∀ x, ‖fderiv ℝ g x‖ ≤ A) → Summable (osc (shrink single L g)) ∧
      (∑' j, osc (shrink single L g) j) ≤ 5*a := by
  filter_upwards [small_mod_add Higher.single_slow ha hA (by positivity : 0 < a/2)]
    with L hL
  intro g hg hg₀ hg₁
  obtain ⟨hs,hb⟩ := hL hg hg₀ hg₁
  obtain ⟨hi,hu⟩ := single_dini _ hs
  exact ⟨hi,by linarith⟩

/-- The dilation threshold is common to all times on the slab and does
not depend on its length or on the equation for the unscaled history. -/
theorem small_mod_slab (hs : Higher.Slowly m) (ha : 0 < a) (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {m₀ f θ u T}, Closed m₀ f T θ u →
      (∀ x, |f x| ≤ a) → (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ A) →
      ∀ t ∈ Icc 0 T, Summable (deltaMod m (shrink m L (θ t))) ∧
        (∑' j, deltaMod m (shrink m L (θ t)) j) ≤ 2*a + ε := by
  filter_upwards [small_mod_add hs ha hA he] with L hL
  intro m₀ f θ u T h hf hb t ht
  exact hL (h.rapid_at ht) ((h.bound_iff ht ha.le).mpr hf) (hb t ht)

theorem small_dini_slab (ha : 0 < a) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ {m₀ f θ u T}, Closed m₀ f T θ u →
      (∀ x, |f x| ≤ a) → (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ A) →
      ∀ t ∈ Icc 0 T, Summable (osc (shrink single L (θ t))) ∧
        (∑' j, osc (shrink single L (θ t)) j) ≤ 5*a := by
  filter_upwards [small_dini ha hA] with L hL
  intro m₀ f θ u T h hf hb t ht
  exact hL (h.rapid_at ht) ((h.bound_iff ht ha.le).mpr hf) (hb t ht)

end LogEuler.Plane.Zoom
