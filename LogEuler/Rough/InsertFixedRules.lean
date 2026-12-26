/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertFixedGap
public import LogEuler.Rough.InsertFixedSupport
import LogEuler.Rough.InsertSpeed
import all LogEuler.Rough.EvolveEquation
import all LogEuler.Rough.EvolveMaterial
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.Nat.Choose.Sum

/-! Local velocity and source control at fixed physical scale. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert.Fixed

variable {m : ℝ → ℝ} {T U S t a C R D ρ A η ε δ : ℝ} {k l N : ℕ}
  {f F g : Field} {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {K : Set Point}

def Speed (m : ℝ → ℝ) (R C : ℝ) : Prop :=
  ∀ {f : Field} {A : ℝ} {k : ℕ}, 0 < A → Rapid f →
    (∀ x, R < ‖x‖ → f x = 0) → Jets k 1 A f → Jets k 1 (C*A) (wind m f)

theorem speed (hm : Enhanced m) (hR : 1 ≤ R) : ∃ C : ℝ, 0 < C ∧ Speed m R C := by
  obtain ⟨C,hC,h⟩ := hm.fixed_jets hR
  exact ⟨C,hC,fun hA hf hs => h hA hf hs (wind_velocity hm hf)⟩

theorem uniform (h : Closed m f T θ u) (k : ℕ) :
    ∃ H : ℝ, 0 < H ∧ ∀ s ∈ Icc 0 T, Jets k 1 H (θ s) := by
  choose M hM using h.2.2.2.2.1 0
  obtain ⟨i,_,hi⟩ := (Finset.range (k+1)).exists_max_image M (by simp)
  refine ⟨max 1 (M i),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro s hs j hj x
  simpa using (hM j s hs x).trans ((hi j (Finset.mem_range_succ_iff.mpr hj)).trans
    (le_max_right 1 _))

theorem jet_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : Point → E} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (i : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ i (p+q) x‖ ≤ ‖iteratedFDeriv ℝ i p x‖ + ‖iteratedFDeriv ℝ i q x‖ := by
  rw [iteratedFDeriv_add (hp.of_le (by simp)) (hq.of_le (by simp)),Pi.add_apply]
  exact norm_add_le _ _

private theorem error_material (he : Closed m f T θ u) (h : Trial m T f g u U S ψ v Φ)
    (hp : piece (f+g) f) (ht : t ∈ Ioo 0 S) :
    material (error f θ Φ) v t = -(fun x => fderiv ℝ (θ t) x ((v t - u t) x)) := by
  have hu : t ∈ Ioo 0 U := ⟨ht.1,ht.2.trans_le h.2.2.1.2⟩
  have ht' : t ∈ Ioo 0 T := ⟨ht.1,hu.2.trans_le h.2.1⟩
  obtain ⟨hc,hm⟩ := carry_smooth h.1 h.tracks hp
  funext x
  have hc' := (hc.contDiffAt (x := (t,x))
    (prod_mem_nhds (Icc_mem_nhds hu.1 hu.2) univ_mem)).differentiableAt (by simp)
  have hd' := (he.2.2.1.contDiffAt (x := (t,x))
    (prod_mem_nhds (Icc_mem_nhds ht'.1 ht'.2) univ_mem)).differentiableAt (by simp)
  have ha := congrFun (hm t hu) x
  have hb := material_scalar he ht' x
  let D := fderiv ℝ (Function.uncurry θ) (t,x)
  have hd : fderiv ℝ (θ t) x ((v t - u t) x) = D (1, v t x) := by
    rw [space_eq he.2.2.1 ht' x]
    change D (0,v t x - u t x) = _
    rw [show ((0:ℝ),v t x - u t x) = ((1:ℝ),v t x) - (1,u t x) by
      simp [Prod.mk_sub_mk], map_sub, show D (1,u t x) = 0 from hb, sub_zero]
  unfold material
  rw [show Function.uncurry (error f θ Φ) =
      Function.uncurry (carry Φ f) - Function.uncurry θ by rfl,
    fderiv_sub hc' hd', Pi.neg_apply,hd]
  exact congrArg (fun z : ℝ => z - D (1,v t x)) ha |>.trans (zero_sub _)

private theorem product_jet {H : ℝ} {W : VectorField} (hf : ContDiff ℝ ∞ f)
    (hw : ContDiff ℝ ∞ W) (x : Point) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hj : Jets (k+1) 1 H f) (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i W x‖ ≤ A)
    (i : ℕ) (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ f y (W y)) x‖ ≤ 2^k * H * A := by
  let L := ContinuousLinearMap.id ℝ (Point →L[ℝ] ℝ)
  have hl : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  refine (L.norm_iteratedFDeriv_le_of_bilinear_of_le_one hd hw x (n := i)
    (by simp) hl).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) * (H * A) := by
      refine Finset.sum_le_sum fun j hj' => ?_
      have hjk := (Finset.mem_range_succ_iff.mp hj').trans hi
      rw [norm_iteratedFDeriv_fderiv]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (jets_le hj (Nat.succ_le_succ hjk) x)
        (by positivity)) (hb _ ((Nat.sub_le _ _).trans hi))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = 2^i * H * A := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      ring
    _ ≤ _ := by
      have hpow : (2:ℝ)^i ≤ 2^k := pow_le_pow_right₀ (by norm_num) hi
      gcongr

/-- A common constant controls the local velocity as long as the error
jets stay below one. The local forcing is linear in the current jets and
the far-field size, with the same constant. -/
theorem controls (he : Closed m f T θ u) (hm : Enhanced m) (hC : 0 < C)
    (hsp : Speed m R C) (hz : ∀ s ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ s x = 0) (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {l N : ℕ} {F : Field} {U S : ℝ} {ψ : History} {v : Wind}
      {Φ : Saddle.Flow} {t δ A : ℝ} {x : Point},
      Trial m T f (packet m F l N) u U S ψ v Φ → piece (f+packet m F l N) f →
      t ∈ Ioo 0 S → Rapid (error f θ Φ t) → (∀ y, R < ‖y‖ → error f θ Φ t y = 0) →
      Rapid (group m F l N Φ t) → δ ∈ Ioc (0:ℝ) 1 →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i (wind m (group m F l N Φ t)) x‖ ≤ δ) →
      Jets k 1 1 (error f θ Φ t) → 0 ≤ A → Jets k 1 A (error f θ Φ t) →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i (v t) x‖ ≤ B) ∧
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i (material (error f θ Φ) v t) x‖ ≤ B*δ+B*A := by
  obtain ⟨H,hH,hj⟩ := uniform he (k+1)
  let Q := C*H + (C + 1)
  let P := 2^k * H * (C + 1)
  have hQ : 0 < Q := by unfold Q; positivity
  have hP : 0 < P := by unfold P; positivity
  refine ⟨Q + P,add_pos hQ hP,?_⟩
  intro l N F U S ψ v Φ t δ A x h hp ht hr hout hg hd hfar hsmall hA hjet
  have hs := Ioo_subset_Icc_self ht
  have ht' := h.hT hs
  have hu := (he.2.2.2.2.2 t ht').2.1
  have hv := (h.1.2.2.2.2.2 t (h.hU hs)).2.1
  have hθ := he.rapid_at ht'
  have hu' := hsp hH hθ (hz t ht') (hj t ht')
  rw [wind_eq hu] at hu'
  have hw : v t - u t = wind m (error f θ Φ t) + wind m (group m F l N Φ t) := by
    rw [← wind_add hm hr hg,← h.split_sub hs,wind_sub hm (h.1.rapid_at (h.hU hs)) hθ,
      wind_eq hv,wind_eq hu]
  have jump {D : ℝ} (hD : 0 < D) (hdj : Jets k 1 D (error f θ Φ t))
      (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i (v t - u t) x‖ ≤ C*D + δ := by
    rw [hw]
    exact (jet_add (wind_smooth hm hr) (wind_smooth hm hg) i x).trans
      (add_le_add (jets_le (hsp hD hr hout hdj) hi x) (hfar i hi))
  have hdu := smooth_time_slice he.2.2.2.1 ht'
  have hdv := smooth_time_slice h.1.2.2.2.1 (h.hU hs)
  constructor
  · intro i hi
    have hsum := jet_add (q := v t - u t) hdu (hdv.sub hdu) i x
    rw [add_sub_cancel] at hsum
    have hv' := jump zero_lt_one hsmall i hi
    rw [mul_one] at hv'
    exact hsum.trans ((add_le_add (jets_le hu' (Nat.le_succ_of_le hi) x)
      (hv'.trans (add_le_add_right hd.2 _))).trans (le_add_of_nonneg_right hP.le))
  · intro i hi
    rw [error_material he h hp ht,iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
    have ha : 0 < A+δ := add_pos_of_nonneg_of_pos hA hd.1
    have hb (j : ℕ) (hj : j ≤ k) :
        ‖iteratedFDeriv ℝ j (v t - u t) x‖ ≤ (C+1)*(A+δ) := by
      rw [add_mul,one_mul]
      exact (jump ha (jets_mono hjet le_rfl (le_add_of_nonneg_right hd.1.le)) j hj).trans
        (add_le_add_right (le_add_of_nonneg_left hA) _)
    refine (product_jet hθ.1 (hdv.sub hdu) x hH.le (by positivity) (hj t ht') hb i hi).trans ?_
    calc
      _ = P * (A+δ) := by unfold P; ring
      _ ≤ (Q+P)*(A+δ) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ.le) ha.le
      _ = _ := by ring

end LogEuler.Plane.Rough.Insert.Fixed
