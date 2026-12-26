/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.RateTrajectory
public import LogEuler.Rough.RateOdd
public import LogEuler.Rough.RateControl
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Transfer of a single sequence of spatial witnesses. A label used at one
precision stays fixed as the smooth approximation index tends to infinity.
The final marker may depend on both the observation time and the precision. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a T : ℝ} {p : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}
  {f : ℕ → Field} {g : ℕ → History} {v : ℕ → Wind} {θ : History}

/-- Unbounded Hölder quotients of every positive order, witnessed in every
punctured ball. The limit need not exist along all directions. -/
def NoHolderAtZero (F : Field) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ M : ℝ, 0 < M → ∀ r : ℝ, 0 < r →
    ∃ x : Point, 0 < ‖x‖ ∧ ‖x‖ < r ∧ M * ‖x‖^α < |F x - F 0|

/-- Arbitrarily bad quotients at labels retained by all later finite data. -/
def SeedQuotients (f : ℕ → Field) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ M : ℝ, 0 < M → ∀ r : ℝ, 0 < r →
    ∃ x : Point, 0 < ‖x‖ ∧ ‖x‖ < r ∧ ∀ᶠ n in atTop, M * ‖x‖^α < |f n x|

theorem SeedQuotients.of_limit {F : Field} (h0 : F 0 = 0) (h : NoHolderAtZero F)
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    SeedQuotients f := by
  intro α hα M hM r hr
  obtain ⟨x,hx,hx',hu⟩ := h α hα M hM r hr
  rw [h0,sub_zero] at hu
  exact ⟨x,hx,hx',(hl x).abs.eventually_const_lt hu⟩

/-- A countable family of labels suffices. The order, spatial radius and
threshold need only be checked at a single scale for each label. -/
theorem SeedQuotients.of_diagonal
    (h : ∀ n : ℕ, ∃ x : Point, 0 < ‖x‖ ∧ ‖x‖ < 1/((n:ℝ)+1) ∧
      ∀ k ≥ n+1, ((n:ℝ)+1) * ‖x‖^(1/((n:ℝ)+1)) < |f k x|) :
    SeedQuotients f := by
  intro α hα M hM r hr
  obtain ⟨n,hn⟩ := exists_nat_gt (max M (max (1/r) (1/α)))
  obtain ⟨x,hx,hx',hh⟩ := h n
  have hn' : 0 < (n:ℝ)+1 := by positivity
  have hM' : M ≤ (n:ℝ)+1 := by linarith [(max_lt_iff.mp hn).1]
  have hα' : 1/((n:ℝ)+1) ≤ α := by
    rw [div_le_iff₀ hn',mul_comm]
    exact (div_le_iff₀ hα).mp (by linarith [(max_lt_iff.mp (max_lt_iff.mp hn).2).2])
  have hr' : 1/((n:ℝ)+1) ≤ r := by
    rw [div_le_iff₀ hn',mul_comm]
    exact (div_le_iff₀ hr).mp (by linarith [(max_lt_iff.mp (max_lt_iff.mp hn).2).1])
  have hx1 := hx'.le.trans ((div_le_one hn').mpr (by simp))
  refine ⟨x,hx,hx'.trans_le hr',?_⟩
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  exact lt_of_le_of_lt (mul_le_mul hM' (rpow_le_rpow_of_exponent_ge hx hx1 hα')
    (by positivity) hn'.le) (hh k hk)

/-- The Euclidean formulation of unbounded quotients in the punctured filter.
This is the assertion that the upper limit of the quotients is positive infinity. -/
theorem NoHolderAtZero.frequently_euclidean {F : Field} (h : NoHolderAtZero F)
    {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ∃ᶠ x in 𝓝[≠] (0 : Point), M < |F x - F 0| / (√(Plane.sq x))^α := by
  intro hbad
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhdsWithin_iff.mp hbad
  have hm : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨x,hx,hx',hx''⟩ := h α hα (max M 1 * (2:ℝ)^α) (by positivity) r hr
  have h₁ : |x.1| ≤ ‖x‖ := by simpa using norm_fst_le x
  have h₂ : |x.2| ≤ ‖x‖ := by simpa using norm_snd_le x
  have hl : ‖x‖ ≤ √(Plane.sq x) := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    exact ⟨Real.le_sqrt_of_sq_le (by rw [sq_abs,Plane.sq]; exact le_add_of_nonneg_right (sq_nonneg _)),
      Real.le_sqrt_of_sq_le (by rw [sq_abs,Plane.sq]; exact le_add_of_nonneg_left (sq_nonneg _))⟩
  have hu : √(Plane.sq x) ≤ 2 * ‖x‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h1 := (sq_le_sq₀ (abs_nonneg _) hx.le).mpr h₁
    have h2 := (sq_le_sq₀ (abs_nonneg _) hx.le).mpr h₂
    rw [sq_abs] at h1 h2
    unfold Plane.sq
    nlinarith [sq_nonneg ‖x‖]
  apply hball (show x ∈ Metric.ball (0 : Point) r ∩ ({0} : Set Point)ᶜ from ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hx',
    by simpa using (norm_pos_iff.mp hx)⟩)
  refine (lt_div_iff₀ (rpow_pos_of_pos (hx.trans_le hl) _)).mpr ?_
  calc
    M * (√(Plane.sq x))^α ≤ max M 1 * (2 * ‖x‖)^α :=
      mul_le_mul (le_max_left _ _) (rpow_le_rpow (sqrt_nonneg _) hu hα.le)
        (rpow_nonneg (sqrt_nonneg _) _) hm.le
    _ = max M 1 * (2:ℝ)^α * ‖x‖^α := by rw [mul_rpow (by norm_num) hx.le,mul_assoc]
    _ < _ := hx''

private theorem small_radius {K r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Ioo 0 d, K * y^(1/4:ℝ) < r := by
  have hc : Continuous (fun y : ℝ => K * y^(1/4:ℝ)) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by norm_num)))
  have ht : Tendsto (fun y : ℝ => K * y^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_rpow (by norm_num : (1/4:ℝ) ≠ 0), mul_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0)
  obtain ⟨d,hd,hd'⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp (ht.eventually_lt_const hr)
  exact ⟨d,hd,fun _ hy => hd' hy⟩

theorem tendsto_reversed_scalar
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (-g n (T-t) - θ t) ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Point) :
    Tendsto (fun n => -g n (T-t) x) atTop (𝓝 (θ t x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hl _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq]
  exact ((hN n hn t ht).2.1.1 x).trans_lt (half_lt_self hε)

theorem odd_of_reversed_approx
    (ho : ∀ n, ∀ s ∈ Icc 0 T, OddOdd (g n s))
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (-g n (T-t) - θ t) ε) :
    ∀ t ∈ Icc 0 T, OddOdd (θ t) := by
  intro t ht
  have hs : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine OddOdd.of_tendsto (g := fun n => -g n (T-t)) (fun n => (ho n _ hs).neg) ?_
  exact tendsto_reversed_scalar hl ht

/-- A single sequence of witnesses at the singular time suffices for all
times, including the initial time of the reversed solution. -/
theorem Increments.no_holder_of_steps (h : Increments p T)
    (hm : ∃ r : ℝ, 0 ≤ r ∧ (m = logPower r ∨ m = doublePower r))
    (hs : ∀ n, Closed m (f n) T (g n) (v n)) (hf : f 0 = 0)
    (hx : ∀ n, ∀ s ∈ Icc 0 T, XBound a (g (n+1) s-g n s) (δ n))
    (hu : ∀ n, ∀ s ∈ Ioc 0 T,
      OneBound (v (n+1) s-v n s) (p (n+1) s-p n s+δ n))
    (hδ : Summable δ)
    (ho : ∀ n, ∀ s ∈ Icc 0 T, OddOdd (g n s))
    (hseed : SeedQuotients f)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (-g n (T-t) - θ t) ε) :
    ∀ t ∈ Icc 0 T, NoHolderAtZero (θ t) := by
  obtain ⟨B,C,hB,hC,hv,hL⟩ := h.speed_and_strain hm hs hf hx hu hδ
  let K := Trajectory.modulusConstant B C T
  have hK : 0 < K := Trajectory.modulusConstant_pos hB C T
  have hz (n : ℕ) (s : ℝ) (h : s ∈ Ioo 0 T) : v n s 0 = 0 :=
    ((hs n).2.2.2.2.2 s (Ioo_subset_Icc_self h)).2.1.stagnation_of_odd
      (ho n s (Ioo_subset_Icc_self h))
  have hL' (n : ℕ) (s : ℝ) (h : s ∈ Ioo 0 T) (x : Point) :
      ‖v n s x‖ ≤ (C+(3/4)/s) * ‖x‖ := by
    simpa only [hz n s h,sub_zero] using hL n s ⟨h.1,h.2.le⟩ x 0
  intro t ht α hα M hM r hr
  have h0 : θ t 0 = 0 := (odd_of_reversed_approx ho hl t ht).vanish (by simp)
  have ht' : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  obtain ⟨d,hd,hdr⟩ := small_radius (K := K) hr
  obtain ⟨x,hx₀,hxd,hlarge⟩ := hseed (α/4) (by positivity)
    (2 * (M * K^α)) (by positivity) (min d 1) (by positivity)
  let η := M * K^α * ‖x‖^(α/4)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN⟩ := hl _ hη
  obtain ⟨n,hn,hamp⟩ := ((eventually_ge_atTop N).and hlarge).exists
  rw [mul_assoc 2] at hamp
  change 2 * η < |f n x| at hamp
  have hne : g n 0 x ≠ 0 := by
    rw [(hs n).2.1]
    exact abs_pos.mp ((by positivity : 0 < 2 * η).trans hamp)
  obtain ⟨X,hX,hXi⟩ := (hs n).characteristic_nonzero ⟨le_rfl,ht.1.trans ht.2⟩ hne
  let z := X (T-t)
  have hz' : ‖z‖ ≤ K * ‖x‖^(1/4:ℝ) := by
    have hb := Trajectory.modulus hX hB hC (hz n)
      (fun s ht => hv n s (Ioo_subset_Icc_self ht)) (hL' n)
      (by rw [hXi]; exact hx₀) (by rw [hXi]; exact (lt_min_iff.mp hxd).2.le) ht'
    rw [hXi] at hb
    exact hb
  have hvalue : g n (T-t) z = f n x := ((hs n).conserved hX ht').trans (congrArg (f n) hXi)
  have he : |-(g n (T-t) z) - θ t z| ≤ η := (hN n hn t ht).2.1.1 z
  rw [hvalue] at he
  have hbig : η < |θ t z| := by
    have hh := abs_add_le (-(f n x) - θ t z) (θ t z)
    rw [sub_add_cancel,abs_neg] at hh
    linarith only [hamp,he,hh]
  have hzp : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro hzz
    rw [hzz,h0,abs_zero] at hbig
    exact (hη.trans hbig).false
  refine ⟨z,hzp,hz'.trans_lt (hdr _ ⟨hx₀,(lt_min_iff.mp hxd).1⟩),?_⟩
  rw [h0,sub_zero]
  refine lt_of_le_of_lt ?_ hbig
  calc
    M * ‖z‖^α ≤ M * (K * ‖x‖^(1/4:ℝ))^α :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) hz' hα.le) hM.le
    _ = η := by
      rw [mul_rpow hK.le (by positivity),← rpow_mul hx₀.le,
        show (1/4:ℝ)*α = α/4 by ring,← mul_assoc]

end LogEuler.Plane.Rough
