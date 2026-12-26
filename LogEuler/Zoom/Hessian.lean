/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.Pair
public import LogEuler.Zoom.One
import LogEuler.Translation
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

/-!
# Uniform transport of the second spatial derivative

Compare a translated scalar increment along two particles. Its source
has a Lipschitz bound linear in the Hessian bound. A geometric improvement
of any initial bound on the compact time interval removes that bound
from the final estimate.
-/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Zoom

variable {m : ℝ → ℝ} {f : Field} {R C A B D T k t : ℝ} {θ : History}
  {u : ℝ → Point → Point} {v : Point → Point} {a : Point}

private def inc {E : Type} [NormedAddCommGroup E] (g : Point → E) (a x : Point) : E :=
  g (a+x) - g x

private theorem inc_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Point → E} (hg : Differentiable ℝ g) (a x : Point) :
    HasFDerivAt (inc g a) (fderiv ℝ g (a+x) - fderiv ℝ g x) x := by
  have hd : HasFDerivAt (fun z => g (a+z)) (fderiv ℝ g (a+x)) x :=
    (hg (a+x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_add a)
  exact hd.sub (hg x).hasFDerivAt

private theorem lip_of_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Point → E} (hg : Differentiable ℝ g) (hb : ∀ z, ‖fderiv ℝ g z‖ ≤ B)
    (x y : Point) : ‖g x - g y‖ ≤ B * ‖x-y‖ :=
  (convex_univ : Convex ℝ (univ : Set Point)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg z) (fun z _ => hb z) (mem_univ y) (mem_univ x)

private theorem inc_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Point → E} (hg : Differentiable ℝ g) (a : Point)
    (hb : ∀ z, ‖fderiv ℝ g (a+z) - fderiv ℝ g z‖ ≤ B) (x y : Point) :
    ‖inc g a x - inc g a y‖ ≤ B * ‖x-y‖ :=
  lip_of_diff (fun z => (inc_deriv hg a z).differentiableAt)
    (fun z => (congrArg norm (inc_deriv hg a z).fderiv).trans_le (hb z)) x y

private theorem hess_lip (hf : Rapid f) (hb : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B)
    (x y : Point) : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B*‖x-y‖ := by
  refine lip_of_diff ((hf.1.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero)
    (fun z => ?_) x y
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact hb z

private theorem initial_inc (hf : Rapid f) (hb : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B)
    (a x y : Point) : ‖inc f a x - inc f a y‖ ≤ B*‖a‖*‖x-y‖ :=
  inc_lip (hf.1.differentiable (by simp)) a
    (fun z => by simpa using hess_lip hf hb (a+z) z) x y

/-- Only increments by vectors of length at most one are needed. -/
private theorem hess_of_inc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (h : ∀ a : Point, ‖a‖ ≤ 1 → ∀ x y, ‖inc f a x - inc f a y‖ ≤ B*‖a‖*‖x-y‖)
    (x : Point) : ‖iteratedFDeriv ℝ 2 f x‖ ≤ B := by
  have hd := ((hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
  have h1 : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := by
    apply hd.hasFDerivAt.le_of_lip' hB
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hb := (inc_deriv (hf.differentiable (by simp)) (y-x) x).le_of_lip'
      (mul_nonneg hB (norm_nonneg (y-x))) (Eventually.of_forall fun z => h _ hy.le z x)
    rwa [sub_add_cancel] at hb
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at h1
  exact h1

private theorem velocity_inc (hm : SymbolBound m) (hS : SpeedAt m (R+2) C)
    (hC : 0 < C) (hB : 0 < B) (hf : Rapid f) (hv : Velocity m f v)
    (hz : ∀ z, R < ‖z‖ → f z = 0) (hb : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B)
    (hvd : Differentiable ℝ v) (ha : ‖a‖ ≤ 1) (x y : Point) :
    ‖inc v a x - inc v a y‖ ≤ C * (B * ‖a‖) * ‖x-y‖ := by
  by_cases ha0 : a = 0
  · simp [ha0,inc]
  have ha' := norm_pos_iff.mpr ha0
  refine inc_lip hvd a (fun z => ?_) x y
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro d hd
  let g := fun z => fderiv ℝ f z d
  have hg : Rapid g := rapid_direction hf d
  have hv' := velocity_direction hv hf hm d
  have gz (z : Point) (h : R < ‖z‖) : g z = 0 := by
    have he : f =ᶠ[𝓝 z] Function.const Point (0:ℝ) :=
      (continuousAt_const.eventually_lt continuous_norm.continuousAt h).mono
        (fun w hw => hz w hw)
    unfold g
    rw [he.fderiv_eq, fderiv_const]
    rfl
  refine hS ((hv'.translate hg a).sub hv') ((hg.translate a).sub hg) ?_
    (B*‖a‖) (by positivity) ?_ z
  · intro w hw
    have hl : ‖w‖ ≤ ‖a+w‖ + ‖a‖ := by simpa using norm_sub_le (a+w) a
    change g (a+w) - g w = 0
    rw [gz _ (by linarith),gz _ (by linarith),sub_self]
  · intro w
    change ‖(fderiv ℝ f (a+w) - fderiv ℝ f w) d‖ ≤ B*‖a‖
    refine ((fderiv ℝ f (a+w) - fderiv ℝ f w).le_opNorm d).trans ?_
    rw [hd,mul_one]
    simpa using hess_lip hf hb (a+w) w

/-- The speed constant alone also controls the second velocity derivative.
The support enlargement permits local spatial translations. -/
theorem velocity_hessian (hm : SymbolBound m) (hS : SpeedAt m (R+2) C)
    (hC : 0 < C) (hf : Rapid f) (hv : Velocity m f v)
    (hz : ∀ z, R < ‖z‖ → f z = 0) (hB : 0 < B)
    (hb : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B) (x : Point) :
    ‖iteratedFDeriv ℝ 2 v x‖ ≤ C * B := by
  have hc := hv.smooth_of_bound hm hf.moments
  refine hess_of_inc hc (by positivity) (fun a ha y z => ?_) x
  rw [mul_assoc C B]
  exact velocity_inc hm hS hC hB hf hv hz hb (hc.differentiable (by simp)) ha y z

private def incSource (f : Field) (v : Point → Point) (a x : Point) : ℝ :=
  -fderiv ℝ f (a+x) (inc v a x)

private theorem incSource_lip (hm : SymbolBound m) (hS : SpeedAt m (R+2) C)
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 < B) (hf : Rapid f) (hv : Velocity m f v)
    (hz : ∀ z, R < ‖z‖ → f z = 0) (hb : ∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B)
    (hvd : Differentiable ℝ v)
    (hg : ∀ z, ‖fderiv ℝ f z‖ ≤ A ∧ ‖fderiv ℝ v z‖ ≤ A)
    (ha : ‖a‖ ≤ 1) (x y : Point) :
    ‖incSource f v a x - incSource f v a y‖ ≤ (C+1)*A*B*‖a‖*‖x-y‖ := by
  let F := fderiv ℝ f
  let V := inc v a
  have he : incSource f v a x - incSource f v a y =
      -((F (a+x) - F (a+y)) (V x) + F (a+y) (V x - V y)) := by
    change -F (a+x) (V x) - -F (a+y) (V y) =
      -((F (a+x) (V x) - F (a+y) (V x)) + F (a+y) (V x - V y))
    rw [map_sub]
    abel
  have h1 : ‖F (a+x) - F (a+y)‖ ≤ B*‖x-y‖ := by simpa using hess_lip hf hb (a+x) (a+y)
  have h2 : ‖V x‖ ≤ A*‖a‖ := by
    simpa [V,inc] using lip_of_diff hvd (fun z => (hg z).2) (a+x) x
  have hb₁ := ((F (a+x) - F (a+y)).le_opNorm (V x)).trans
    (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hb₂ := ((F (a+y)).le_opNorm (V x - V y)).trans
    (mul_le_mul (hg _).1 (velocity_inc hm hS hC hB hf hv hz hb hvd ha x y) (norm_nonneg _) hA)
  rw [he,norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add hb₁ hb₂).trans_eq (by ring))

private theorem vel_diff (h : Closed m f T θ u) (ht : t ∈ Icc 0 T) :
    Differentiable ℝ (u t) := by
  have hh : ContDiffOn ℝ ∞ (u t) univ := h.2.2.2.1.comp
    ((contDiffOn_const (c := t)).prodMk contDiffOn_id) (fun _ _ => ⟨ht,mem_univ _⟩)
  exact (contDiffOn_univ.mp hh).differentiable (by simp)

/-- The increment along a single trajectory is driven by the product
of the shifted gradient and the velocity difference. -/
private theorem inc_material (h : Closed m f T θ u) (a : Point)
    {X : ℝ → Point} (hx : Characteristic u T X) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => inc (θ s) a (X s)) (incSource (θ t) (u t) a (X t)) t := by
  let z := a + X t
  let D := fderiv ℝ (Function.uncurry θ) (t,z)
  have hN := Icc_mem_nhds ht.1 ht.2
  have hD : HasFDerivAt (Function.uncurry θ) D (t,z) :=
    ((h.2.2.1.contDiffAt (prod_mem_nhds hN univ_mem)).differentiableAt (by simp)).hasFDerivAt
  have hslice := h.2.2.2.2.2 t (Ioo_subset_Icc_self ht)
  have htime : D (1,0) = -fderiv ℝ (θ t) z (u t z) :=
    (hD.comp_hasDerivAt (l := Function.uncurry θ) (l' := D) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))).unique
      ((hslice.2.2 z).hasDerivAt hN)
  have hspace : D (0,u t (X t)) = fderiv ℝ (θ t) z (u t (X t)) := by
    have hc := hD.comp (g := Function.uncurry θ) (g' := D) z
      ((hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    exact DFunLike.congr_fun (hc.unique ((hslice.1.differentiable (by simp)) z).hasFDerivAt)
      (u t (X t))
  have hθ : HasDerivAt (fun s => θ s (a + X s)) (incSource (θ t) (u t) a (X t)) t := by
    have he : D (1,u t (X t)) = incSource (θ t) (u t) a (X t) := by
      change D (1,u t (X t)) = -fderiv ℝ (θ t) z (u t z - u t (X t))
      rw [show ((1:ℝ), u t (X t)) = (1,0) + (0,u t (X t)) by simp, map_add,
        htime, hspace, map_sub]
      abel
    rw [← he]
    exact hD.comp_hasDerivAt (l := Function.uncurry θ) (l' := D) t
      ((hasDerivAt_id' t).prodMk ((hx.2 t ht).const_add a))
  have hs := hθ.sub (h.material_derivative ht (hx.2 t ht))
  rw [sub_zero] at hs
  exact hs

private theorem exp_upper_inc {g d : ℝ → ℝ} {M : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn g (Icc 0 t)) (h0 : g 0 ≤ M)
    (hder : ∀ s ∈ Ioo 0 t, HasDerivAt g (d s) s)
    (hb : ∀ s ∈ Ioo 0 t, d s ≤ k*M*exp (k*s)) : g t ≤ M * exp (k*t) := by
  let E := fun s : ℝ => M * exp (k*s)
  have hE (s : ℝ) : HasDerivAt E (k*M*exp (k*s)) s := by
    convert ((hasDerivAt_id' s).const_mul k).exp.const_mul M using 1
    ring
  have hm : MonotoneOn (fun s => E s - g s) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((show Continuous E by
      unfold E; fun_prop).continuousOn.sub hc)
    · rw [interior_Icc]
      exact fun s hs => ((hE s).sub (hder s hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [((hE s).sub (hder s hs)).deriv]
      exact sub_nonneg.mpr (hb s hs)
  have hh := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have he : 0 ≤ E 0 - g 0 := by simpa [E] using sub_nonneg.mpr h0
  exact sub_nonneg.mp (he.trans hh)

private theorem exp_control_inc {g d : ℝ → ℝ} {M : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn g (Icc 0 t)) (h0 : ‖g 0‖ ≤ M)
    (hder : ∀ s ∈ Ioo 0 t, HasDerivAt g (d s) s)
    (hb : ∀ s ∈ Ioo 0 t, ‖d s‖ ≤ k*M*exp (k*s)) : ‖g t‖ ≤ M * exp (k*t) := by
  simp only [Real.norm_eq_abs] at h0 hb ⊢
  apply abs_le.mpr
  refine ⟨?_,exp_upper_inc ht hc ((le_abs_self _).trans h0) hder
    (fun s hs => (le_abs_self _).trans (hb s hs))⟩
  have hm := exp_upper_inc (g := -g) (d := -d) (k := k) ht hc.neg
    ((neg_le_abs _).trans h0) (fun s hs => (hder s hs).neg)
    (fun s hs => (neg_le_abs _).trans (hb s hs))
  exact neg_le.mp hm

private theorem improve_bound {P : ℝ → Prop} {r : ℝ}
    (hd : 0 < D) (hr : 0 ≤ r) (hr' : r < 1)
    (h0 : ∃ B ≥ D, P B) (step : ∀ B ≥ D, P B → P (max D (r*B))) : P D := by
  obtain ⟨B,hB,hb⟩ := h0
  by_contra hn
  have hi (n : ℕ) : D ≤ r^n * B ∧ P (r^n * B) := by
    induction n with
    | zero => simpa using And.intro hB hb
    | succ n ih =>
      have hp := step _ ih.1 ih.2
      rw [pow_succ',mul_assoc]
      rcases le_total D (r * (r^n * B)) with h | h
      · rw [max_eq_right h] at hp
        exact ⟨h,hp⟩
      · rw [max_eq_left h] at hp
        exact (hn hp).elim
  have ht : Tendsto (fun n : ℕ => r^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const B
  exact hd.not_ge (ge_of_tendsto ht (Eventually.of_forall fun n => (hi n).1))

/-- Improve a preliminary exponential envelope for the Hessian by following
two particles backward from the observation time. One factor `exp(A*(t-s))`
accounts for the spatial separation at the source time. -/
private theorem hess_step (hm : SymbolBound m) (hS : SpeedAt m (R+2) C)
    (hC : 0 < C) (hA : 0 ≤ A) (hf : Rapid f) (h : Closed m f T θ u)
    (hz : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ t x = 0)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ A ∧ ‖fderiv ℝ (u t) x‖ ≤ A)
    (hB : 0 < B) {H : ℝ} (hH : 0 ≤ H) (hD : D ≤ H) (hr : (C+1)*A*B ≤ k*H)
    (hi : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ D)
    (hpre : ∀ s ∈ Icc 0 T, ∀ z, ‖iteratedFDeriv ℝ 2 (θ s) z‖ ≤ B * exp ((k+A)*s))
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : Point) :
    ‖iteratedFDeriv ℝ 2 (θ t) z‖ ≤ H * exp ((k+A)*t) := by
  have hul (s : ℝ) (hs : s ∈ Icc 0 T) (x y : Point) : ‖u s x - u s y‖ ≤ A*‖x-y‖ :=
    lip_of_diff (vel_diff h hs) (fun w => (hb s hs w).2) x y
  obtain ⟨Φ,hΦ,_,hbi⟩ := h.bilipschitz_flow hA hul
  let X := Φ t
  have hx (x : Point) : Characteristic u T (X x) ∧ X x t = x := hΦ t ht x
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsep (x y : Point) {s : ℝ} (hs : s ∈ Icc 0 t) :
      ‖X x s - X y s‖ ≤ exp (A*(t-s)) * ‖x-y‖ := by
    simpa only [abs_of_nonpos (sub_nonpos.mpr hs.2),neg_sub] using hbi t ht s (hsub hs) x y
  apply hess_of_inc (h.rapid_at ht).1 (by positivity)
  intro a ha x y
  let w := fun (x : Point) (s : ℝ) => inc (θ s) a (X x s)
  let d := fun (x : Point) (s : ℝ) => incSource (θ s) (u s) a (X x s)
  let M := H * exp (A*t) * ‖a‖ * ‖x-y‖
  have hcont (x : Point) : ContinuousOn (w x) (Icc 0 t) := by
    have hpair : ContinuousOn (fun s => (s,X x s)) (Icc 0 t) :=
      continuousOn_id.prodMk ((hx x).1.1.mono hsub)
    have hmap : MapsTo (fun s => (s,X x s)) (Icc 0 t) (Icc 0 T ×ˢ (univ : Set Point)) :=
      fun _ hs => ⟨hsub hs,mem_univ _⟩
    exact ((h.translate a).2.2.1.continuousOn.comp hpair hmap).sub
      (h.2.2.1.continuousOn.comp hpair hmap)
  have hder (x : Point) (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt (w x) (d x s) s :=
    inc_material h a (hx x).1 ⟨hs.1,hs.2.trans_le ht.2⟩
  have h0 : ‖w x 0 - w y 0‖ ≤ M := by
    unfold w
    rw [h.2.1]
    refine (initial_inc hf hi a (X x 0) (X y 0)).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hD (norm_nonneg a))
      (hsep x y (left_mem_Icc.mpr ht.1)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [sub_zero]
    unfold M
    ring
  have hforce (s : ℝ) (hs : s ∈ Ioo 0 t) : ‖d x s - d y s‖ ≤ k*M*exp (k*s) := by
    have hs' := hsub (Ioo_subset_Icc_self hs)
    have hsrc := incSource_lip hm hS hC hA (by positivity : 0 < B * exp ((k+A)*s))
      (h.rapid_at hs') (h.2.2.2.2.2 s hs').2.1 (hz s hs') (hpre s hs')
      (vel_diff h hs') (hb s hs') ha (X x s) (X y s)
    refine hsrc.trans ?_
    refine (mul_le_mul_of_nonneg_left (hsep x y (Ioo_subset_Icc_self hs))
      (by positivity : 0 ≤ (C+1)*A*(B*exp ((k+A)*s))*‖a‖)).trans ?_
    have hsplit : exp ((k+A)*s) * exp (A*(t-s)) = exp (A*t) * exp (k*s) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    calc
      _ = (C+1)*A*B * (exp ((k+A)*s) * exp (A*(t-s))) * ‖a‖ * ‖x-y‖ := by ring
      _ = (C+1)*A*B * (exp (A*t)*‖a‖*‖x-y‖*exp (k*s)) := by rw [hsplit]; ring
      _ ≤ k*H * (exp (A*t)*‖a‖*‖x-y‖*exp (k*s)) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by unfold M; ring
  have hend := exp_control_inc (g := w x - w y) (d := d x - d y) (k := k) ht.1
    ((hcont x).sub (hcont y)) h0 (fun s hs => (hder x s hs).sub (hder y s hs)) hforce
  simp only [Pi.sub_apply, w, (hx x).2, (hx y).2] at hend
  refine hend.trans_eq ?_
  unfold M
  rw [add_mul, exp_add]
  ring

private theorem hess_envelope (hm : SymbolBound m) (hS : SpeedAt m (R+2) C)
    (hC : 0 < C) (hA : 0 ≤ A) (hf : Rapid f) (h : Closed m f T θ u)
    (hz : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ t x = 0)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ A ∧ ‖fderiv ℝ (u t) x‖ ≤ A)
    (hd : 0 < D) (hi : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ D)
    (hk : (C+1)*A < k) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 2 (θ t) x‖ ≤ D * exp ((k+A)*t) := by
  let P := fun B : ℝ => ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 2 (θ t) x‖ ≤
    B * exp ((k+A)*t)
  have hk' := lt_of_le_of_lt (show 0 ≤ (C+1)*A by positivity) hk
  let r := (C+1)*A/k
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one hk').mpr hk
  apply improve_bound (P := P) hd hr hr'
  · obtain ⟨B,hB⟩ := h.2.2.2.2.1 0 2
    refine ⟨max D B,le_max_left _ _,fun t ht x => ?_⟩
    have hh := hB t ht x
    rw [pow_zero,one_mul] at hh
    exact (hh.trans (le_max_right D B)).trans (le_mul_of_one_le_right
      (hd.le.trans (le_max_left _ _)) (one_le_exp (mul_nonneg (by positivity) ht.1)))
  · intro B hB hpre
    have hh : (C+1)*A*B ≤ k * max D (r*B) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right D (r*B)) hk'.le)
      unfold r
      field_simp
    exact hess_step hm hS hC hA hf h hz hb (hd.trans_le hB)
      (hd.le.trans (le_max_left _ _)) (le_max_left _ _) hh hi hpre

/-- Pointwise estimate with dependence only on elapsed time and the three
uniform constants. No derivative of the multiplier is used. -/
theorem hessian_at (hm : SymbolBound m) (hS : SpeedAt m (R+2) C)
    (hC : 0 < C) (hA : 0 ≤ A) (hf : Rapid f) (h : Closed m f T θ u)
    (hz : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ t x = 0)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ A ∧ ‖fderiv ℝ (u t) x‖ ≤ A)
    (hd : 0 < D) (hi : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ D) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 2 (θ t) x‖ ≤ D * exp ((C+2)*A*t) := by
  intro t ht x
  have hc : Continuous (fun k : ℝ => D * exp ((k+A)*t)) := by fun_prop
  have hl : Tendsto (fun k : ℝ => D * exp ((k+A)*t)) (𝓝[>] ((C+1)*A))
      (𝓝 (D * exp (((C+1)*A+A)*t))) := hc.continuousWithinAt
  rw [show (C+2)*A = (C+1)*A+A by ring]
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact hess_envelope hm hS hC hA hf h hz hb hd hi hk t ht x

theorem velocity_hessian_at (hm : SymbolBound m) (hS : SpeedAt m (R+2) C)
    (hC : 0 < C) (hA : 0 ≤ A) (hf : Rapid f) (h : Closed m f T θ u)
    (hz : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ t x = 0)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ A ∧ ‖fderiv ℝ (u t) x‖ ≤ A)
    (hd : 0 < D) (hi : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ D) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 2 (u t) x‖ ≤ C * D * exp ((C+2)*A*t) := by
  intro t ht x
  rw [mul_assoc C D]
  exact velocity_hessian hm hS hC (h.rapid_at ht) (h.2.2.2.2.2 t ht).2.1 (hz t ht)
    (by positivity) (hessian_at hm hS hC hA hf h hz hb hd hi t ht) x

theorem hessian {m : ℝ → ℝ} {f : Field} {R C A T : ℝ}
    (hm : SymbolBound m) (hS : SpeedAt m (R+2) C)
    (hC : 0 < C) (hA : 1 ≤ A) (hf : Rapid f) {θ : History} {u : ℝ → Point → Point}
    (h : Closed m f T θ u)
    (hz : ∀ t ∈ Icc 0 T, ∀ x, R < ‖x‖ → θ t x = 0)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ A ∧ ‖fderiv ℝ (u t) x‖ ≤ A)
    {D : ℝ} (hd : 1 ≤ D) (hi : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ D) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 2 (θ t) x‖ ≤ D * exp ((C+3)*A*T) := by
  intro t ht x
  have ha := zero_le_one.trans hA
  refine (hessian_at hm hS hC ha hf h hz hb (zero_lt_one.trans_le hd) hi t ht x).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul
    (mul_le_mul_of_nonneg_right (by linarith) ha) ht.2 ht.1 (by positivity)))
    (zero_le_one.trans hd)

end LogEuler.Plane.Zoom
