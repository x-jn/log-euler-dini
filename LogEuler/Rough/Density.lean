/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.DensitySmooth
public import LogEuler.Rough.ModBasic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth density in planar weighted Dini–Sobolev spaces

At a fixed radius the Lipschitz bound of the mollifier turns a small L¹
difference into a small Dini norm. On the rough datum itself, mollification
contracts every dyadic oscillation, so a single summable series controls the
limit. Diagonalization then gives smooth approximants in the full space.
The proof allows any fixed real exponent of the logarithmic weight.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough
namespace Density

variable {a b : ℝ} {f g : Field} {u : ℕ → Field}

/-- Compactly supported averaging decreases each dyadic increment. -/
theorem smooth_part (n : ℕ) (hc : Continuous f) (hf : ModBound a f b) (j : ℕ) :
    parts a (smooth n f) j ≤ parts a f j := by
  refine mul_le_mul_of_nonneg_left (Zoom.osc_le ?_) (wt_pos _ _).le
  intro x z hxz
  rw [← Real.norm_eq_abs]
  exact smooth_increment n hc x z fun y => by
    rw [Real.norm_eq_abs]
    exact Zoom.le_osc hf.1 (by simpa only [sub_sub_sub_cancel_right] using hxz)

theorem smooth_mod (n : ℕ) (hc : Continuous f) (hf : ModBound a f b) :
    ModBound a (smooth n f) b := by
  have hs := Summable.of_nonneg_of_le (parts_nonneg _ _) (smooth_part n hc hf) hf.2.1
  refine ⟨fun x => ?_, hs, (hs.tsum_le_tsum (smooth_part n hc hf) hf.2.1).trans hf.2.2⟩
  rw [← Real.norm_eq_abs]
  exact smooth_cap n f x (fun y _ => hf.1 _)

/-- Uniform convergence to zero plus domination by a fixed summable series
on the dyadic scales gives convergence in the weighted modulus. -/
theorem mod_vanish {d : ℕ → ℝ}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |u n x| ≤ ε)
    (hd : Summable d) (hb : ∀ᶠ n in atTop, ∀ j, parts a (u n) j ≤ d j)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ModBound a (u n) ε := by
  have ht (j : ℕ) : Tendsto (fun n => parts a (u n) j) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun n =>
      hr.trans_le (parts_nonneg _ _ _), ?_⟩
    intro δ hδ
    have hw := wt_pos a j
    filter_upwards [hu (δ/(4*wt a j)) (by positivity)] with n hn
    refine (parts_cap hn a j).trans_lt ?_
    field_simp
    linarith
  have hs : Tendsto (fun n => ∑' j, parts a (u n) j) atTop (𝓝 0) := by
    have he := tendsto_tsum_of_dominated_convergence (f := fun n j => parts a (u n) j)
      (g := fun _ => (0:ℝ)) hd ht (hb.mono fun n hn j => by
        rw [Real.norm_eq_abs, abs_of_nonneg (parts_nonneg _ _ _)]
        exact hn j)
    simpa using he
  filter_upwards [hu ε hε, hb, hs.eventually (gt_mem_nhds hε)] with n hn hn' hn''
  exact ⟨hn, Summable.of_nonneg_of_le (parts_nonneg _ _) hn' hd, hn''.le⟩

theorem smooth_mod_limit (hc : UniformContinuous f) (hf : ModBound a f b)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ModBound a (smooth n f - f) ε := by
  refine mod_vanish (u := fun n => smooth n f - f) ?_ (hf.2.1.add hf.2.1) ?_ ε hε
  · intro δ hδ
    obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp hc δ hδ
    filter_upwards [radius_small.eventually (gt_mem_nhds hr)] with n hn x
    rw [Pi.sub_apply, ← Real.norm_eq_abs]
    refine smooth_error n hc.continuous x (fun y hy => ?_)
    rw [← dist_eq_norm]
    exact (h (by simpa [dist_eq_norm] using hy.trans hn : dist (x-y) x < r)).le
  · exact Eventually.of_forall fun n j =>
      ((smooth_mod n hc.continuous hf).parts_sub_le hf j).trans
        (add_le_add (smooth_part n hc.continuous hf j) le_rfl)

theorem wt_summable_geom (a : ℝ) : Summable (fun j : ℕ => wt a j * ((2:ℝ)^j)⁻¹) := by
  let m := ⌈a⌉₊
  have hr : ‖(2:ℝ)⁻¹‖ < 1 := by norm_num
  have hs : Summable (fun j : ℕ => (1+(j:ℝ)^m) * ((2:ℝ)⁻¹)^j) := by
    simpa only [add_mul, one_mul] using
      (summable_geometric_of_norm_lt_one hr).add (summable_pow_mul_geometric_of_norm_lt_one m hr)
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (wt_pos a j).le (by positivity))
    _ (hs.mul_left ((exp 1+1)^m))
  intro j
  rw [← mul_assoc, inv_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hL : 1 ≤ log (exp 1 + (j:ℝ)) := log_weight_ge_one hj
  have hw : wt a j ≤ (exp 1 + (j:ℝ))^m := by
    refine (Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil a)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans hL)
      ((Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)) m
  refine hw.trans ?_
  have hx : exp 1 + (j:ℝ) ≤ (exp 1 + 1) * max 1 (j:ℝ) := by
    rw [add_mul, one_mul]
    exact add_le_add (le_mul_of_one_le_right (exp_pos _).le (le_max_left _ _)) (le_max_right _ _)
  refine (pow_le_pow_left₀ (by positivity) hx m).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (j:ℝ) 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_right h]
  exact le_add_of_nonneg_left zero_le_one

/-- A fixed compact kernel takes small L¹ errors to small amplitude and slope. -/
theorem smooth_lip_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Field, Continuous g → Integrable g →
      (∀ x, |smooth n g x| ≤ C * ∫ z, ‖g z‖) ∧
      (∀ x y, |smooth n g x - smooth n g y| ≤ (C * ∫ z, ‖g z‖) * ‖x-y‖) := by
  obtain ⟨B,hB⟩ := (kernel_cpt n).exists_bound_of_continuous (kernel_cont n)
  obtain ⟨D,hD⟩ := ((kernel_cpt n).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((kernel_diff n).continuous_fderiv (by simp))
  let C := max 1 (max B D)
  have hc : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h₀ (z : Point) : ‖kernel n z‖ ≤ C :=
    (hB z).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₁ (x y : Point) : ‖kernel n x - kernel n y‖ ≤ C * ‖x-y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (kernel_diff n).differentiable (by simp) z)
      (fun z _ => (hD z).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (mem_univ y) (mem_univ x)
  refine ⟨C,hc,fun g hg hi => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · rw [smooth_eq_swap, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.norm.const_mul C) ?_).trans_eq (integral_const_mul C _)
    filter_upwards with z
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (h₀ _) (norm_nonneg _)
  · have hm (x : Point) : Integrable (fun z => kernel n (x-z) • g z) := by
      refine (hi.norm.const_mul C).mono' ?_ ?_
      · exact (((kernel_cont n).comp (continuous_const.sub continuous_id)).smul
          hg).aestronglyMeasurable
      filter_upwards with z
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (h₀ _) (norm_nonneg _)
    rw [smooth_eq_swap, smooth_eq_swap, ← integral_sub (hm x) (hm y), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi.norm.const_mul (C*‖x-y‖)) ?_).trans_eq ?_
    · filter_upwards with z
      rw [← sub_smul, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa only [sub_sub_sub_cancel_right] using h₁ (x-z) (y-z)
    · rw [integral_const_mul, mul_right_comm]

theorem fixed_mod_limit (n : ℕ) (hu : ApproxSob f u) (a ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ModBound a (smooth n (u m) - smooth n f) ε := by
  obtain ⟨C,hC,h⟩ := smooth_lip_bound n
  let B (m : ℕ) := C * ∫ z, ‖u m z - f z‖
  have ht : Tendsto B atTop (𝓝 0) := by
    simpa only [B,mul_zero] using (tendsto_const_nhds (x := C)).mul hu.l1
  have hm (m : ℕ) := h (u m - f) ((hu.1 m).1.continuous.sub hu.continuous)
    ((hu.1 m).integrable.sub hu.integrable)
  refine mod_vanish (u := fun m => smooth n (u m) - smooth n f) ?_
    (wt_summable_geom a) ?_ ε hε
  · intro δ hδ
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with m hm' x
    rw [← smooth_sub n (hu.1 m).1.continuous hu.continuous]
    exact ((hm m).1 x).trans hm'.le
  · filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with m hm' j
    rw [← smooth_sub n (hu.1 m).1.continuous hu.continuous]
    refine mul_le_mul_of_nonneg_left (Zoom.osc_le ?_) (wt_pos _ _).le
    intro x y hxy
    exact ((hm m).2 x y).trans ((mul_le_of_le_one_left (norm_nonneg _) hm'.le).trans hxy)

theorem uniform_of_approx (hu : ApproxSob f u) : UniformContinuous f := by
  refine hu.uniform.uniformContinuous (Eventually.frequently (Eventually.of_forall fun n => ?_))
  obtain ⟨C,hC⟩ := (hu.1 n).2 0 1
  have hd (x : Point) : ‖fderiv ℝ (u n) x‖ ≤ C := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_one] using hC x
  refine Metric.uniformContinuous_iff.mpr ?_
  intro ε hε
  have h₀ := (norm_nonneg _).trans (hd 0)
  refine ⟨ε/(1+C), by positivity, fun x y hxy => ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  have hi := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hu.1 n).1.differentiable (by simp) z) (fun z _ => hd z)
    (mem_univ y) (mem_univ x)
  exact hi.trans_lt ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (norm_nonneg _)).trans_lt ((lt_div_iff₀' (by positivity)).mp hxy))

/-- The smooth approximants need not have any initial control on their Dini
tails. At each smoothing radius choose a late approximant in L¹. -/
theorem diagonal (hu : ApproxSob f u) (hf : ModBound a f b) :
    ∃ v, ApproxSob f v ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ModBound a (v n - f) ε := by
  have hex (n : ℕ) : ∃ m ≥ n, ModBound a (smooth n (u m) - smooth n f) (radius n) :=
    ((eventually_ge_atTop n).and (fixed_mod_limit n hu a _ (radius_pos n))).exists
  choose k hk hk' using hex
  have hs := smooth_approx (hu.reindex (tendsto_atTop_mono hk tendsto_id))
  refine ⟨fun n => smooth n (u (k n)), hs, fun ε hε => eventually_atTop.mp ?_⟩
  filter_upwards [radius_small.eventually (gt_mem_nhds (half_pos hε)),
    smooth_mod_limit (uniform_of_approx hu) hf _ (half_pos hε)] with n hr hm
  have h := ((hk' n).mono hr.le).add hm
  rwa [sub_add_sub_cancel, add_halves] at h

end Density

variable {a b : ℝ} {f : Field} {u : ℕ → Field}

/-- Smooth density in the Sobolev and weighted Dini components simultaneously.
The logarithmic weight admits every fixed real exponent. -/
theorem InX.density_all (hf : InX a f) :
    ∃ g, ApproxSob f g ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ModBound a (g n - f) ε := by
  obtain ⟨_, _, hm, _, hu, _⟩ := hf
  exact Density.diagonal hu hm

theorem InX.density (hf : InX a f) (_ha : 0 ≤ a) (_ha' : a ≤ 1) :
    ∃ g, ApproxSob f g ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ModBound a (g n - f) ε :=
  hf.density_all

/-- The error is small in the full space, witnessed by a shifted tail of
the same approximating sequence. -/
theorem ApproxSob.toXError (hu : ApproxSob f u)
    (hm : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ModBound a (u n - f) ε)
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, XBound a (u n - f) ε := by
  obtain ⟨N, hN⟩ := hm ε hε
  obtain ⟨M, hM⟩ := hu.2.2 ε hε
  refine ⟨max N M, fun n hn => ?_⟩
  have h := (approxSob_const (hu.1 n)).sub (hu.shift M)
  exact ⟨h.continuous, hN n (le_of_max_le_left hn), _, h,
    fun m => hM n (le_of_max_le_right hn) (m+M) (Nat.le_add_left _ _)⟩

theorem InX.density_X (hf : InX a f) :
    ∃ g, ApproxSob f g ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, XBound a (g n - f) ε := by
  obtain ⟨g, hg, hm⟩ := hf.density_all
  exact ⟨g, hg, hg.toXError hm⟩

section Ball

private theorem rapid_scale (h : Rapid f) (r : ℝ) : Rapid (r • f) := by
  refine ⟨h.1.const_smul r, fun i j => ?_⟩
  obtain ⟨A, hA⟩ := h.2 i j
  refine ⟨‖r‖ * A, fun x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (h.1.contDiffAt.of_le (by simp)), norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)

private theorem mod_scale (hf : ModBound a f b) {r : ℝ} (hr : 0 ≤ r) :
    ModBound a (r • f) (r * b) := by
  have he (j : ℕ) : parts a (r • f) j ≤ r * parts a f j := by
    unfold parts
    rw [mul_left_comm r]
    refine mul_le_mul_of_nonneg_left (Zoom.osc_le ?_) (wt_pos _ _).le
    intro x y hxy
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (Zoom.le_osc hf.1 hxy) hr
  have ht := hf.2.1.mul_left r
  have hs := Summable.of_nonneg_of_le (parts_nonneg _ _) he ht
  refine ⟨fun x => ?_, hs, (hs.tsum_le_tsum he ht).trans ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hf.1 x) hr
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hf.2.2 hr

/-- No enlargement of the target ball is needed. Rescale a diagonal
subsequence by a positive-denominator factor, including at bound zero. -/
theorem XBound.density_ball (hf : XBound a f b) :
    ∃ g, ApproxSob f g ∧ (∀ n, XBound a (g n) b) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, XBound a (g n - f) ε := by
  obtain ⟨u,hu,hm⟩ := InX.density_all (a := a) (f := f) ⟨b,hf⟩
  let δ := Density.radius
  have hp (n : ℕ) : 0 < δ n := Density.radius_pos n
  have hd (n : ℕ) : 0 < b + δ n := add_pos_of_nonneg_of_pos hf.2.1.nonneg (hp n)
  have hex (n : ℕ) : ∃ k ≥ n, SobBound (u k) (b+δ n) ∧ ModBound a (u k - f) (δ n) :=
    ((eventually_ge_atTop n).and ((hf.approx_sob hu _ (hp n)).and
      (eventually_atTop.2 (hm _ (hp n))))).exists
  choose k hk hk' using hex
  let v := u ∘ k
  have hv : ApproxSob f v := hu.reindex (tendsto_atTop_mono hk tendsto_id)
  have hs (n : ℕ) : SobBound (v n) (b+δ n) := (hk' n).1
  have hm' (n : ℕ) : ModBound a (v n) (b+δ n) := by
    have he := hf.2.1.add (hk' n).2
    rwa [add_sub_cancel] at he
  let r (n : ℕ) := δ n / (b + δ n)
  have hr (n : ℕ) : 0 ≤ r n := div_nonneg (hp n).le (hd n).le
  have he (n : ℕ) : r n * (b+δ n) = δ n := div_mul_cancel₀ _ (hd n).ne'
  let z (n : ℕ) := r n • v n
  have hz' (n : ℕ) : ModBound a (z n) (δ n) := by
    have h := mod_scale (hm' n) (hr n)
    rwa [he] at h
  have hz : ApproxSob 0 z := by
    apply (approxSob_zero_iff (fun n => rapid_scale (hv.1 n) (r n))).mpr
    intro ε hε
    filter_upwards [Density.radius_small.eventually (gt_mem_nhds hε)] with n hn
    refine ((hs n).smul (hv.1 n) (r n)).mono ?_
    rw [abs_of_nonneg (hr n), he]
    exact hn.le
  have hw : ApproxSob f (v-z) := by simpa only [sub_zero] using hv.sub hz
  refine ⟨v-z, hw, fun n => ?_, hw.toXError ?_⟩
  · have hl : r n ≤ 1 := (div_le_one (hd n)).mpr (le_add_of_nonneg_left hf.2.1.nonneg)
    have he' : (1 - r n) * (b+δ n) = b := by
      rw [sub_mul, one_mul, he, add_sub_cancel_right]
    apply (xBound_iff_of_rapid (hw.1 n)).mpr
    rw [show (v-z) n = (1 - r n) • v n from by rw [sub_smul, one_smul]; rfl]
    have hm₁ := mod_scale (hm' n) (sub_nonneg.mpr hl)
    have hs₁ := (hs n).smul (hv.1 n) (1 - r n)
    rw [abs_of_nonneg (sub_nonneg.mpr hl), he'] at hs₁
    rw [he'] at hm₁
    exact ⟨hm₁,hs₁⟩
  · intro ε hε
    apply eventually_atTop.mp
    filter_upwards [Density.radius_small.eventually (gt_mem_nhds (half_pos hε))] with n hn
    have hm₂ : ModBound a (v n - f) (δ n) := (hk' n).2
    have h := (hm₂.mono hn.le).sub ((hz' n).mono hn.le)
    rwa [add_halves, sub_right_comm, ← Pi.sub_apply] at h

end Ball

end LogEuler.Plane.Rough
