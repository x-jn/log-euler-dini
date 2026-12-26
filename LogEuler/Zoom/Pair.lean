/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.MassCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A two-trajectory estimate for transport by nearby velocity fields. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m m₀ : ℝ → ℝ} {f : Field} {T S A δ k t : ℝ} {θ η : History}
  {u v : ℝ → Point → Point}

/-- Subtract a primitive before comparing on the closed time interval.
Only ordinary derivatives at interior times are used. -/
private theorem exp_upper {g d : ℝ → ℝ} {M : ℝ} (hk : 0 < k)
    (hc : ContinuousOn g (Icc 0 S)) (h0 : g 0 = 0)
    (hder : ∀ s ∈ Ioo 0 S, HasDerivAt g (d s) s)
    (hb : ∀ s ∈ Ioo 0 S, d s ≤ M * (δ * exp (k*s))) (ht : t ∈ Icc 0 S) :
    g t ≤ M / k * (δ * (exp (k*t) - 1)) := by
  let E := fun s : ℝ => M / k * (δ * (exp (k*s) - 1))
  have hE (s : ℝ) : HasDerivAt E (M * (δ * exp (k*s))) s := by
    have h := ((((hasDerivAt_id' s).const_mul k).exp.sub_const 1).const_mul δ).const_mul (M/k)
    convert h using 1
    field_simp
  have hm : MonotoneOn (fun s => E s - g s) (Icc 0 S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((show Continuous E by
      unfold E; fun_prop).continuousOn.sub hc)
    · rw [interior_Icc]
      exact fun s hs => ((hE s).sub (hder s hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [((hE s).sub (hder s hs)).deriv]
      exact sub_nonneg.mpr (hb s hs)
  have hh := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  apply sub_nonneg.mp
  simpa [h0,E] using hh

private theorem exp_control {g d : ℝ → ℝ} {M : ℝ} (hk : 0 < k)
    (hc : ContinuousOn g (Icc 0 S)) (h0 : g 0 = 0)
    (hder : ∀ s ∈ Ioo 0 S, HasDerivAt g (d s) s)
    (hb : ∀ s ∈ Ioo 0 S, ‖d s‖ ≤ M * (δ * exp (k*s))) (ht : t ∈ Icc 0 S) :
    ‖g t‖ ≤ M / k * (δ * (exp (k*t) - 1)) := by
  simp only [Real.norm_eq_abs] at hb ⊢
  apply abs_le.mpr
  refine ⟨?_,exp_upper hk hc h0 hder (fun s hs => (le_abs_self _).trans (hb s hs)) ht⟩
  have hm := exp_upper (g := -g) (d := -d) (δ := δ) (M := M) hk hc.neg (by simp [h0])
    (fun s hs => (hder s hs).neg) (fun s hs => (neg_le_abs _).trans (hb s hs)) ht
  exact neg_le.mp hm

private theorem velocity_diff (h : Closed m f S η v) (ht : t ∈ Icc 0 S) :
    Differentiable ℝ (v t) := by
  have hh : ContDiffOn ℝ ∞ (v t) univ := h.2.2.2.1.comp
    ((contDiffOn_const (c := t)).prodMk contDiffOn_id) (fun _ _ => ⟨ht,mem_univ _⟩)
  exact (contDiffOn_univ.mp hh).differentiable (by simp)

private theorem velocity_increment (href : Closed m₀ f S θ u) (h : Closed m f S η v)
    (ht : t ∈ Icc 0 S) {a : ℝ} (hv : Close (v t) (u t) a) (x y : Point) :
    ‖(v t x - u t x) - (v t y - u t y)‖ ≤ a * ‖x-y‖ := by
  have hd := velocity_diff h ht
  have hd' := velocity_diff href ht
  exact (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (f := v t - u t) (fun z _ => (hd z).sub (hd' z))
    (fun z _ => by rw [fderiv_sub (hd z) (hd' z)]; exact (hv z).2)
    (mem_univ y) (mem_univ x)

private def source (θ : History) (u v : ℝ → Point → Point) (t : ℝ) (x : Point) : ℝ :=
  fderiv ℝ (θ t) x (v t x - u t x)

/-- The source uses only the derivative of the smooth reference. -/
private theorem along_deriv (href : Closed m₀ f S θ u) (h : Closed m f S η v)
    {X : ℝ → Point} (hx : Characteristic v S X) (ht : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => θ s (X s) - η s (X s)) (source θ u v t (X t)) t := by
  let D := fderiv ℝ (Function.uncurry θ) (t, X t)
  have hN := Icc_mem_nhds ht.1 ht.2
  have hD : HasFDerivAt (Function.uncurry θ) D (t, X t) :=
    ((href.2.2.1.contDiffAt (prod_mem_nhds hN univ_mem)).differentiableAt (by simp)).hasFDerivAt
  have hslice := href.2.2.2.2.2 t (Ioo_subset_Icc_self ht)
  have htime : D (1, 0) = -fderiv ℝ (θ t) (X t) (u t (X t)) :=
    (hD.comp_hasDerivAt (l := Function.uncurry θ) (l' := D) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (X t)))).unique
      ((hslice.2.2 (X t)).hasDerivAt hN)
  have hspace : D (0, v t (X t)) = fderiv ℝ (θ t) (X t) (v t (X t)) := by
    have hc := hD.comp (g := Function.uncurry θ) (g' := D) (X t)
      ((hasFDerivAt_const (𝕜 := ℝ) t (X t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (X t)))
    exact DFunLike.congr_fun (hc.unique ((hslice.1.differentiable (by simp)) (X t)).hasFDerivAt)
      (v t (X t))
  have hθ : HasDerivAt (fun s => θ s (X s)) (source θ u v t (X t)) t := by
    have he : D (1,v t (X t)) = source θ u v t (X t) := by
      rw [show ((1:ℝ), v t (X t)) = (1,0) + (0,v t (X t)) by simp, map_add,
        htime, hspace, source, map_sub]
      abel
    rw [← he]
    exact hD.comp_hasDerivAt (l := Function.uncurry θ) (l' := D) t
      ((hasDerivAt_id' t).prodMk (hx.2 t ht))
  have hs := hθ.sub (h.material_derivative ht (hx.2 t ht))
  rw [sub_zero] at hs
  exact hs

private theorem source_increment (href : Closed m₀ f S θ u) (h : Closed m f S η v)
    (hr : Reference θ u S A) (hA : 0 ≤ A) (ht : t ∈ Icc 0 S) {a : ℝ}
    (hv : Close (v t) (u t) a) (x y : Point) :
    ‖source θ u v t x - source θ u v t y‖ ≤ 2*A*a*‖x-y‖ := by
  let D := fderiv ℝ (θ t)
  let V := v t - u t
  have he : source θ u v t x - source θ u v t y =
      (D x - D y) (V x) + D y (V x - V y) := by
    change D x (V x) - D y (V y) = (D x (V x) - D y (V x)) + D y (V x - V y)
    rw [map_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hb₁ := ((D x - D y).le_opNorm (V x)).trans
    (mul_le_mul ((hr t ht).2.1 x y) (hv x).1 (norm_nonneg _) (by positivity))
  have hb₂ := ((D y).le_opNorm (V x - V y)).trans
    (mul_le_mul ((hr t ht).1 y) (velocity_increment href h ht hv x y) (norm_nonneg _) hA)
  exact (add_le_add hb₁ hb₂).trans_eq (by ring)

/-- A transport estimate valid for arbitrary symbols in the closed-slab
formulation. The error vanishes at the initial time and the Grönwall
constant uses only the elapsed time. -/
theorem transport_bound (href : Closed m₀ f S θ u) (h : Closed m f S η v)
    (hA : 0 ≤ A) (hr : Reference θ u S A) (hd : 0 ≤ δ) (hk : 0 < k)
    (hsmall : δ * exp (k*S) ≤ 1)
    (hv : ∀ s ∈ Icc 0 S, Close (v s) (u s) (δ * exp (k*s)))
    (t : ℝ) (ht : t ∈ Icc 0 S) :
    Close (η t) (θ t) ((2*A*exp ((A+1)*t) / k) * (δ * (exp (k*t) - 1))) := by
  have hL : 0 ≤ A+1 := by positivity
  have hvl (s : ℝ) (hs : s ∈ Icc 0 S) (x y : Point) :
      ‖v s x - v s y‖ ≤ (A+1) * ‖x-y‖ := by
    have he : δ * exp (k*s) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hk.le))
        hd).trans hsmall
    have hu := velocity_increment href h hs (hv s hs) x y
    rw [show v s x - v s y = (u s x - u s y) +
      ((v s x - u s x) - (v s y - u s y)) by abel, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hr s hs).2.2 x y)
      (hu.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))))
  obtain ⟨Φ,hΦ,_,hbi⟩ := h.bilipschitz_flow hL hvl
  let X := Φ t
  let w := fun (x : Point) (s : ℝ) => θ s (X x s) - η s (X x s)
  let d := fun (x : Point) (s : ℝ) => source θ u v s (X x s)
  have hx (x : Point) : Characteristic v S (X x) ∧ X x t = x := hΦ t ht x
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hint : Ioo (0:ℝ) t ⊆ Ioo 0 S := Ioo_subset_Ioo_right ht.2
  have hcont (x : Point) : ContinuousOn (w x) (Icc 0 t) := by
    have hpair : ContinuousOn (fun s => (s, X x s)) (Icc 0 t) :=
      continuousOn_id.prodMk ((hx x).1.1.mono hsub)
    have hmap : MapsTo (fun s => (s, X x s)) (Icc 0 t) (Icc 0 S ×ˢ (univ : Set Point)) :=
      fun _ hs => ⟨hsub hs, mem_univ _⟩
    exact (href.2.2.1.continuousOn.comp hpair hmap).sub (h.2.2.1.continuousOn.comp hpair hmap)
  have h0 (x : Point) : w x 0 = 0 := by simp only [w, href.2.1, h.2.1, sub_self]
  have hend (x : Point) : w x t = θ t x - η t x := by simp only [w, (hx x).2]
  have hder (x : Point) (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (w x) (d x s) s :=
    along_deriv href h (hx x).1 (hint hs)
  let B := 2*A*exp ((A+1)*t)
  have hab : A ≤ B := (show A ≤ 2*A by linarith).trans
    (le_mul_of_one_le_right (by positivity) (one_le_exp (mul_nonneg hL ht.1)))
  have hB := hA.trans hab
  have hE : 0 ≤ exp (k*t) - 1 := sub_nonneg.mpr (one_le_exp (mul_nonneg hk.le ht.1))
  have hsep (x y : Point) {s : ℝ} (hs : s ∈ Ioo 0 t) :
      ‖X x s - X y s‖ ≤ exp ((A+1)*t) * ‖x-y‖ := by
    have habs : |s-t| ≤ t := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2,ht.1]⟩
    exact (hbi t ht s (hsub (Ioo_subset_Icc_self hs)) x y).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hL))
        (norm_nonneg _))
  have hinc (x y : Point) : ‖(θ t x - η t x) - (θ t y - η t y)‖ ≤
      B/k * (δ * (exp (k*t) - 1)) * ‖x-y‖ := by
    have hb (s : ℝ) (hs : s ∈ Ioo 0 t) :
        ‖d x s - d y s‖ ≤ (B * ‖x-y‖) * (δ * exp (k*s)) := by
      have hs' := hsub (Ioo_subset_Icc_self hs)
      refine (source_increment href h hr hA hs' (hv s hs') (X x s) (X y s)).trans ?_
      refine (mul_le_mul_of_nonneg_left (hsep x y hs) (by positivity :
        0 ≤ 2*A*(δ * exp (k*s)))).trans_eq ?_
      unfold B
      ring
    have hg := exp_control (g := w x - w y) (d := d x - d y)
      (M := B * ‖x-y‖) (δ := δ) hk ((hcont x).sub (hcont y))
      (by simp only [Pi.sub_apply, h0, sub_self]) (fun s hs => (hder x s hs).sub (hder y s hs))
      hb (right_mem_Icc.mpr ht.1)
    rw [Pi.sub_apply,hend,hend] at hg
    exact hg.trans_eq (by ring)
  intro x
  constructor
  · have hb (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖d x s‖ ≤ B * (δ * exp (k*s)) := by
      have hs' := hsub (Ioo_subset_Icc_self hs)
      exact ((fderiv ℝ (θ s) (X x s)).le_opNorm (v s (X x s) - u s (X x s))).trans
        (mul_le_mul (((hr s hs').1 _).trans hab) (hv s hs' _).1 (norm_nonneg _) hB)
    have hg := exp_control hk (hcont x) (h0 x) (hder x) hb (right_mem_Icc.mpr ht.1)
    rw [hend,norm_sub_rev] at hg
    exact hg
  · rw [norm_sub_rev]
    have hg := ((href.2.2.2.2.2 t ht).1.differentiable (by simp) x).hasFDerivAt.sub
      ((h.2.2.2.2.2 t ht).1.differentiable (by simp) x).hasFDerivAt
    exact hg.le_of_lip' (by positivity : 0 ≤ B/k * (δ * (exp (k*t) - 1)))
      (Eventually.of_forall fun y => hinc y x)

theorem pair_bound (href : Closed (doublePower 0) f T θ u) (h : Closed m f S η v)
    (hST : S ≤ T) (hA : 1 ≤ A) (hr : Reference θ u T A) (hd : 0 < δ) (hk : 0 < k)
    (hsmall : δ * exp (k * T) ≤ 1)
    (hv : ∀ t ∈ Icc 0 S, Close (v t) (u t) (δ * exp (k*t))) (t : ℝ) (ht : t ∈ Icc 0 S) :
    Close (η t) (θ t) ((2*A*exp ((A+1)*T) / k) * (δ * exp (k*t))) := by
  have hA' := zero_le_one.trans hA
  have hr' : Reference θ u S A := fun s hs => hr s ⟨hs.1,hs.2.trans hST⟩
  have hsmall' : δ * exp (k*S) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hST hk.le))
      hd.le).trans hsmall
  have hh := transport_bound (href.restrict h.1 hST) h hA' hr' hd.le hk hsmall' hv t ht
  have hb : (2*A*exp ((A+1)*t) / k) * (δ * (exp (k*t) - 1)) ≤
      (2*A*exp ((A+1)*T) / k) * (δ * exp (k*t)) := by
    exact mul_le_mul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hST) (by positivity)))
        (by positivity)) hk.le)
      (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hd.le)
      (mul_nonneg hd.le (sub_nonneg.mpr (one_le_exp (mul_nonneg hk.le ht.1)))) (by positivity)
  exact fun x => ⟨(hh x).1.trans hb, (hh x).2.trans hb⟩

end LogEuler.Plane.Zoom
