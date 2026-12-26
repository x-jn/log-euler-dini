/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertCore
public import LogEuler.Rough.EvolveMaterial

/-! Smooth transport of initial pieces that agree locally with the full datum or zero. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T : ℝ} {f g : Field} {θ : History}
  {u : Saddle.Wind} {Φ : Saddle.Flow}

/-- The label at a fixed time depends continuously on the observation point and time,
including at either endpoint. -/
theorem carry_label_continuous (ht : Saddle.Tracks u T Φ) {r : ℝ} (hr : r ∈ Icc 0 T) :
    ContinuousOn (fun z : ℝ × Point => Φ z.1 z.2 r) (Icc 0 T ×ˢ univ) := by
  obtain ⟨L,_,hl⟩ := ht.2.2
  rintro ⟨t,x⟩ hp
  have hc : ContinuousOn (fun z : ℝ × Point => Φ t x z.1) (Icc 0 T ×ˢ univ) :=
    (ht.1 t hp.1 x).1.1.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hb : ContinuousOn (fun z : ℝ × Point => L * ‖z.2 - Φ t x z.1‖) (Icc 0 T ×ˢ univ) :=
    continuousOn_const.mul (continuous_snd.continuousOn.sub hc).norm
  have hz := (hb (t,x) hp).tendsto
  simp only [(ht.1 t hp.1 x).2, sub_self, norm_zero, mul_zero] at hz
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hz)
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [self_mem_nhdsWithin] with z hs
  have hd := hl z.1 hs.1 r hr z.2 (Φ t x z.1)
  rw [ht.2.1 t hp.1 z.1 hs.1 r hr x] at hd
  exact hd

/-- Every transported field starts at the given datum. -/
theorem carry_zero (ht : Saddle.Tracks u T Φ) (hT : 0 < T) (g : Field) :
    carry Φ g 0 = g := by
  funext x
  exact congrArg g (ht.1 0 ⟨le_rfl,hT.le⟩ x).2

/-- Transport of the whole datum reproduces the smooth scalar. -/
theorem carry_full (h : Closed m f T θ u) (ht : Saddle.Tracks u T Φ) :
    ∀ t ∈ Icc 0 T, carry Φ f t = θ t := by
  intro t hs
  funext x
  obtain ⟨hX,hx⟩ := ht.1 t hs x
  have he := h.conserved hX hs
  rw [hx] at he
  exact he.symm

/-- A local choice of zero or the full datum remains such a choice on the whole slab. -/
theorem carry_local (h : Closed m f T θ u) (ht : Saddle.Tracks u T Φ)
    (hg : ∀ x : Point, (g =ᶠ[𝓝 x] 0) ∨ (g =ᶠ[𝓝 x] f))
    (p : ℝ × Point) (hp : p ∈ Icc 0 T ×ˢ univ) :
    (Function.uncurry (carry Φ g) =ᶠ[𝓝[Icc 0 T ×ˢ univ] p] 0) ∨
    (Function.uncurry (carry Φ g) =ᶠ[𝓝[Icc 0 T ×ˢ univ] p] Function.uncurry θ) := by
  have hc := (carry_label_continuous ht (r := 0) ⟨le_rfl,h.1.le⟩ p hp).tendsto
  rcases hg (Φ p.1 p.2 0) with he | he
  · exact Or.inl (he.comp_tendsto hc)
  right
  filter_upwards [he.comp_tendsto hc, self_mem_nhdsWithin] with z hz hs
  exact hz.trans (congrFun (carry_full h ht z.1 hs.1) z.2)

/-- The local decomposition gives joint smoothness up to the two time faces.
On each trajectory the transported piece is constant by the flow identity. -/
theorem carry_smooth (h : Closed m f T θ u) (ht : Saddle.Tracks u T Φ)
    (hg : ∀ x : Point, (g =ᶠ[𝓝 x] 0) ∨ (g =ᶠ[𝓝 x] f)) :
    ContDiffOn ℝ ∞ (Function.uncurry (carry Φ g)) (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Ioo 0 T, material (carry Φ g) u t = 0 := by
  have hh : ContDiffOn ℝ ∞ (Function.uncurry (carry Φ g)) (Icc 0 T ×ˢ univ) := by
    intro p hp
    rcases carry_local h ht hg p hp with he | he
    · exact (contDiffWithinAt_const (c := (0:ℝ))).congr_of_eventuallyEq_of_mem he hp
    exact (h.2.2.1 p hp).congr_of_eventuallyEq_of_mem he hp
  refine ⟨hh, ?_⟩
  intro t hi
  funext x
  have hs := Ioo_subset_Icc_self hi
  obtain ⟨hX,hx⟩ := ht.1 t hs x
  have hd := material_path hh hX hi
  rw [hx] at hd
  apply hd.unique
  apply (hasDerivAt_const t (g (Φ t x 0))).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hi.1 hi.2] with s hs'
  exact congrArg g (ht.2.1 t hs s hs' 0 ⟨le_rfl,h.1.le⟩ x)

end LogEuler.Plane.Rough.Insert
