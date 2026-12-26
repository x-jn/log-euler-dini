/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertTrial
public import LogEuler.Rough.InsertCarry
public import LogEuler.Rough.InsertPacket
public import LogEuler.Rough.InsertScale

/-! Local decomposition of a separated packet and transport by a common flow. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S s η : ℝ} {f g d F : Field} {θ ψ : History}
  {u v : Wind} {Φ : Saddle.Flow} {l N : ℕ}

/-- The absolute value of a local piece never exceeds the full amplitude. -/
theorem piece.abs_le (h : piece f g) (x : Point) : |g x| ≤ |f x| := by
  rcases h x with hz | he
  · rw [hz.eq_of_nhds, Pi.zero_apply, abs_zero]
    exact abs_nonneg _
  exact (congrArg abs he.eq_of_nhds).le

theorem piece.trans (hg : piece f g) (hd : piece g d) : piece f d := by
  intro x
  rcases hd x with hz | he
  · exact Or.inl hz
  exact (hg x).imp (fun h => he.trans h) (fun h => he.trans h)

private theorem ring_off {R L : ℝ} (h : Ring R L f) {x : Point} (hx : ¬ ringAt R L x) :
    f =ᶠ[𝓝 x] 0 := by
  have hc : IsClosed {y | ringAt R L y} :=
    (isClosed_Icc (a := R⁻¹) (b := R)).preimage
      (show Continuous (fun y : Point => L * ‖y‖) from continuous_const.mul continuous_norm)
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
  exact by_contra fun hn => hy (h y hn)

/-- The disjointness concerns the closed annuli. Pointwise separation
of the nonzero sets alone would not justify a local identity. -/
theorem Template.patch_piece (h : Template η F) (hη : η ∈ Ioc 0 1)
    (hgap : 4 < (2:ℝ)^l) {j : ℕ} (hj : j < N) :
    piece (Insert.packet m F l N) (patch m F l N j) := by
  have hr (k : ℕ) : Ring 2 (scale l N k) (patch m F l N k) :=
    h.produce_ring hη (scale_pos l N k)
  intro x
  by_cases hx : ringAt 2 (scale l N j) x
  · right
    have ho : ∀ᶠ y in 𝓝 x, ∀ k ∈ (Finset.range N).erase j, patch m F l N k y = 0 := by
      refine (eventually_all_finset _).mpr ?_
      intro k hk
      have hne := (Finset.mem_erase.mp hk).1.symm
      have hd := ringAt_disjoint (N := N) (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num; exact hgap : (2 : ℝ)^2 < (2 : ℝ)^l) hne
      exact ring_off (hr k) (Set.disjoint_left.mp hd hx)
    filter_upwards [ho] with y hy
    rw [Insert.packet, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)
      (fun k hk hkj => hy k (Finset.mem_erase.mpr ⟨hkj,hk⟩))]
  exact Or.inl (ring_off (hr j) hx)

/-- The moving first scale places the whole packet strictly inside the
exterior's dead ball, independently of separation between its layers. -/
theorem Exterior.packet_pair (he : Exterior m T f θ u) (h : Template η F)
    (hη : η ∈ Ioc 0 1) (hl : 0 < l) :
    ∀ᶠ N : ℕ in atTop, piece (f + packet m F l N) f ∧
      piece (f + packet m F l N) (packet m F l N) := by
  obtain ⟨r,hr,hz⟩ := he.dead
  filter_upwards [(scale_tendsto hl).eventually (eventually_gt_atTop (2/r))] with N hN
  have hlarge : 2 < scale l N 0 * r := (div_lt_iff₀ hr).mp hN
  have hs (x : Point) : f =ᶠ[𝓝 x] 0 ∨ packet m F l N =ᶠ[𝓝 x] 0 := by
    rcases lt_or_ge ‖x‖ r with hx | hx
    · left
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hx] with y hy
      exact hz y hy.le
    right
    have hout := hlarge.trans_le (mul_le_mul_of_nonneg_left hx (scale_pos l N 0).le)
    have hc : Continuous (fun y : Point => scale l N 0 * ‖y‖) :=
      continuous_const.mul continuous_norm
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hout] with y hy
    exact by_contra fun hn => hy.not_ge (h.packet_bounds hη y hn).2
  constructor
  · intro x
    rcases hs x with hf | hp
    · exact Or.inl hf
    right
    filter_upwards [hp] with y hy
    rw [Pi.add_apply, hy, Pi.zero_apply, add_zero]
  · intro x
    rcases hs x with hf | hp
    · right
      filter_upwards [hf] with y hy
      rw [Pi.add_apply, hy, Pi.zero_apply, zero_add]
    exact Or.inl hp

/-- Local identities for the exterior and every inserted layer, with
the same threshold for the full finite family. -/
theorem Exterior.pieces (he : Exterior m T f θ u) (h : Template η F) (hη : η ∈ Ioc 0 1)
    {l : ℕ} (hl : 0 < l) (hgap : 4 < (2:ℝ)^l) :
    ∀ᶠ N : ℕ in atTop, piece (f + packet m F l N) f ∧
      (∀ j < N, piece (f + packet m F l N) (patch m F l N j)) ∧
      (∀ x, |f x| ≤ |(f + packet m F l N) x|) := by
  filter_upwards [he.packet_pair h hη hl] with N hp
  exact ⟨hp.1, fun _ hj => hp.2.trans (h.patch_piece hη hgap hj), hp.1.abs_le⟩

/-- Pullback distributes over the finite sum for any map of labels. -/
theorem group_eq (m : ℝ → ℝ) (F : Field) (l N : ℕ) (Φ : Saddle.Flow) (s : ℝ) :
    group m F l N Φ s = carry Φ (packet m F l N) s := by
  funext x
  simp only [group, band, packet, carry, Finset.sum_apply]

theorem Trial.split (ht : Trial m T f (packet m F l N) u U S ψ v Φ)
    (hs : s ∈ Icc 0 S) : ψ s = carry Φ f s + group m F l N Φ s := by
  rw [← carry_full ht.1 ht.tracks s (ht.hU hs), group_eq]
  rfl

theorem Trial.split_sub (ht : Trial m T f (packet m F l N) u U S ψ v Φ)
    (hs : s ∈ Icc 0 S) : ψ s - θ s = error f θ Φ s + group m F l N Φ s := by
  rw [ht.split hs, error]
  exact add_sub_right_comm _ _ _

end LogEuler.Plane.Rough.Insert

