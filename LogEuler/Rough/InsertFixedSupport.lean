/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertDistort
public import LogEuler.Rough.InsertPieces
public import LogEuler.Rough.InsertWind
import LogEuler.Rough.InsertFar
import LogEuler.Plateau

/-! A single exterior annulus for all distortions and arbitrarily small
far-field jets from the transported interior packet. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert.Fixed

variable {m : ℝ → ℝ} {T U S t a C R D ρ A η ε δ : ℝ} {k l N : ℕ}
  {f F g : Field} {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {K : Set Point}

private theorem transport_support (hT : 0 < T) (hΦ : Saddle.Tracks v T Φ)
    (hst : S ≤ T) (hd : Distort Φ S D) (hD : 1 ≤ D)
    {r M : ℝ} (hz : Dead r f) (hb : ∀ x, f x ≠ 0 → ‖x‖ ≤ M)
    (ht : t ∈ Icc 0 S) {x : Point} (hx : carry Φ f t x ≠ 0) :
    r / D ≤ ‖x‖ ∧ ‖x‖ ≤ D*M := by
  have hd' := zero_lt_one.trans_le hD
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,ht.1.trans ht.2⟩
  have ht' := Icc_subset_Icc_right hst ht
  have he := hΦ.2.1 t ht' 0 ⟨le_rfl,hT.le⟩ t ht' x
  rw [(hΦ.1 t ht' x).2] at he
  have ho := hd 0 h0 t ht (Φ t x 0)
  rw [he] at ho
  refine ⟨?_,ho.trans (mul_le_mul_of_nonneg_left (hb _ hx) hd'.le)⟩
  rw [div_le_iff₀ hd',mul_comm]
  exact (le_of_not_ge (fun h => hx (hz _ h))).trans (hd t ht 0 h0 x)

/-- Apply the same distortion bound to the unperturbed trial, so that
the reference and the moving exterior have a common compact annulus. -/
theorem annulus (he : Exterior m T f θ u) (hm : Enhanced m) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ R : ℝ, 1 ≤ R ∧
    ∃ K : Set Point, IsCompact K ∧ (∀ x ∈ K, ρ ≤ ‖x‖ ∧ ‖x‖ ≤ R) ∧
      (∀ s ∈ Icc 0 T, ∀ x ∉ K, θ s x = 0) ∧
      ∀ {g U S ψ v Φ}, Trial m T f g u U S ψ v Φ → OddOdd g →
        Distort Φ S D ∧ ∀ s ∈ Icc 0 S, ∀ x ∉ K, carry Φ f s x = 0 := by
  obtain ⟨D,hD,hd⟩ := he.distortion hm
  obtain ⟨r,hr,hz⟩ := he.dead
  obtain ⟨M,hM⟩ := he.2.1.isCompact.isBounded.exists_norm_le
  have hb (x : Point) (hx : f x ≠ 0) := hM x (subset_tsupport f hx)
  let R := max 1 (D*M)
  let K := {x : Point | r/D ≤ ‖x‖} ∩ Metric.closedBall 0 R
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  have ho {g U S ψ v Φ} (h : Trial m T f g u U S ψ v Φ) (hg : OddOdd g)
      (s : ℝ) (hs : s ∈ Icc 0 S) (x : Point) (hx : x ∉ K) : carry Φ f s x = 0 := by
    by_contra hn
    have h' := transport_support h.1.1 h.tracks h.2.2.1.2 (hd h hg) hD hz hb hs hn
    exact hx ⟨h'.1,Metric.mem_closedBall.mpr ((dist_zero_right x).trans_le
      (h'.2.trans (le_max_right _ _)))⟩
  refine ⟨D,hD,r/D,div_pos hr (zero_lt_one.trans_le hD),R,le_max_left _ _,K,hk,
    fun x hx => ⟨hx.1,by simpa using Metric.mem_closedBall.mp hx.2⟩,?_,
    fun h hg => ⟨hd h hg,ho h hg⟩⟩
  obtain ⟨Φ,hΦ,ha⟩ := tracks_area hm he.1
  have ht : Trial m T f 0 u T T θ u Φ := by
    refine ⟨by simpa using he.1,le_rfl,⟨he.1.1.le,le_rfl⟩,hΦ,ha,?_⟩
    intro s _
    simp [OneBound,ZeroBound]
  intro s hs x hx
  rw [← carry_full he.1 hΦ s hs]
  exact ho ht (by intro y z; simp) s hs x hx

theorem rapid_slice
    (hg : ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 U ×ˢ univ))
    (hK : IsCompact K) (hz : ∀ x ∉ K, θ t x = 0) (ht : t ∈ Icc 0 U) : Rapid (θ t) := by
  refine rapid_of_smooth_compact (smooth_time_slice hg ht)
    (HasCompactSupport.of_support_subset_isCompact hK ?_)
  intro x hx
  exact by_contra (fun h => hx (hz x h))

private theorem mass {M : ℝ} (hM : 0 < M) (hf : Rapid f)
    (hs : ∀ y, f y ≠ 0 → M*‖y‖ ≤ R) (ha : ∀ y, |f y| ≤ A) :
    (∫ y, |f y|) ≤ volume.real (Metric.closedBall (0 : Point) R) * A / M^2 := by
  let D := Metric.closedBall (0 : Point) R
  have hD : IsCompact D := isCompact_closedBall _ _
  have hz (y : Point) (hy : y ∉ D) : |f (M⁻¹ • y)| = 0 := by
    apply abs_eq_zero.mpr
    by_contra h
    apply hy
    have h' := hs _ h
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hM).le, mul_inv_cancel_left₀ hM.ne'] at h'
    exact Metric.mem_closedBall.mpr ((dist_zero_right y).trans_le h')
  have hi : IntegrableOn (fun y : Point => |f (M⁻¹ • y)|) D :=
    ((Zoom.integrable_scale (inv_pos.mpr hM) (fun y => |f y|)).mpr
      hf.integrable.abs).integrableOn
  have hc : IntegrableOn (fun _ : Point => A) D := integrableOn_const hD.measure_ne_top
  rw [le_div_iff₀ (by positivity), mul_comm _ (M^2)]
  calc
    _ = ∫ y : Point, |f (M⁻¹ • y)| := by
      rw [Zoom.int_scale (inv_pos.mpr hM) (fun y => |f y|), inv_pow, inv_inv, smul_eq_mul]
    _ = ∫ y in D, |f (M⁻¹ • y)| := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ _ in D, A := setIntegral_mono_on hi hc hD.measurableSet (fun _ _ => ha _)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

private theorem far (hm : Enhanced m) (hρ : 0 < ρ) (hε : 0 < ε) (R A : ℝ) (k : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ i ∈ Finset.range (k+1), ∀ {g : Field},
      Rapid g → (∀ y, g y ≠ 0 → M * ‖y‖ ≤ R) → (∀ y, |g y| ≤ A) →
      ∀ x : Point, ρ ≤ ‖x‖ → ‖iteratedFDeriv ℝ i (wind m g) x‖ ≤ ε := by
  apply (Finset.eventually_all _).mpr
  intro i _
  obtain ⟨C,hC,hc⟩ := hm.far i
  obtain ⟨L,hL,hl,hlarge⟩ := (hc.and ((eventually_gt_atTop (0:ℝ)).and
    (eventually_ge_atTop (4/ρ)))).exists
  have hLρ : 4 ≤ L*ρ := (div_le_iff₀ hρ).mp hlarge
  let B := C * m L * L^(1+i)
  have hB : 0 ≤ B := by have := hm.slow.1 L hl; unfold B; positivity
  let W := volume.real (Metric.closedBall (0:Point) R) * A
  have he : Tendsto (fun M : ℝ => B * (W / M^2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop (n := 2) (by decide) (α := ℝ)).const_div_atTop W).const_mul B
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (L*R),
    he.eventually (gt_mem_nhds hε)] with M hM hm' hsmall
  intro g hg hs ha x hx
  have hsep (y : Point) (hy : g y ≠ 0) : 2 ≤ L * ‖x-y‖ := by
    have hxy := norm_add_le (x-y) y
    rw [sub_add_cancel] at hxy
    have hly : L*‖y‖ ≤ 1 := by
      apply (mul_le_mul_iff_right₀ hM).mp
      rw [mul_one,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (hs _ hy) hl.le).trans hm'
    linarith only [hly,hLρ,mul_le_mul_of_nonneg_left (hx.trans hxy) hl.le]
  exact (hL hg (wind_velocity hm hg) hsep).trans
    ((mul_le_mul_of_nonneg_left (mass hM hg hs ha) hB).trans (le_of_lt hsmall))

private theorem packet_amplitude (hm : Enhanced m) (ht : Template η F) :
    ∃ A : ℝ, ∀ {l N : ℕ}, 0 < N → ∀ x, |packet m F l N x| ≤ A := by
  obtain ⟨M,hM⟩ := ht.1.2 0 0
  have hF (x : Point) : |F x| ≤ M := by simpa using hM x
  have h1 := hm.slow.1 1 zero_lt_one
  refine ⟨M / m 1,?_⟩
  intro l N hN x
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [packet,Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range N, (N:ℝ)⁻¹ * (M / m 1) := by
      apply Finset.sum_le_sum
      intro j _
      let L := scale l N j
      have hl : 1 ≤ L := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      have hm' := hm.slow.2.1 1 L zero_lt_one hl
      change |cost m (N:ℝ)⁻¹ L * F (L • x)| ≤ _
      rw [abs_mul,abs_of_pos (cost_pos hm (inv_pos.mpr hN') (scale_pos l N j))]
      exact (mul_le_mul (div_le_div_of_nonneg_left (by positivity) h1 hm') (hF _)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_inv_cancel_left₀ hN'.ne']

/-- The mass of the complete packet at any time is small because its
radius shrinks. This does not require derivative estimates on the layers. -/
theorem packet_far (hm : Enhanced m) (ht : Template η F) (hη : η ∈ Ioc 0 1)
    (hρ : 0 < ρ) (hD : 1 ≤ D) (hε : 0 < ε) (hl : 0 < l) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
      Trial m T f (packet m F l N) u U S ψ v Φ → Distort Φ S D →
      ∀ t ∈ Icc 0 S, Rapid (group m F l N Φ t) →
      ∀ x : Point, ρ ≤ ‖x‖ → ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (wind m (group m F l N Φ t)) x‖ ≤ ε := by
  obtain ⟨A,hA⟩ := packet_amplitude hm ht
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (scale_tendsto hl).eventually (far hm hρ hε (D*2) A k)] with N hN hf
  intro U S ψ v Φ h hd t ht' hg x hx i hi
  rw [group_eq] at hg ⊢
  refine hf i (Finset.mem_range_succ_iff.mpr hi) hg ?_ (fun y => hA hN _) x hx
  intro y hy
  have h0 : (0:ℝ) ∈ Icc 0 S := left_mem_Icc.mpr h.2.2.1.1
  have hy' := hd 0 h0 t ht' (Φ t y 0)
  rw [h.tracks.2.1 t (h.hU ht') 0 (h.hU h0) t (h.hU ht') y,
    (h.tracks.1 t (h.hU ht') y).2] at hy'
  refine (mul_le_mul_of_nonneg_left hy' (scale_pos l N 0).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht.packet_bounds hη _ hy).2 (zero_le_one.trans hD)

end LogEuler.Plane.Rough.Insert.Fixed
