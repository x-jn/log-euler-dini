/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakForm

/-! Removing both spectral cutoffs from the diagonal pairing. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Weak

open scoped ComplexConjugate

namespace Window

def lower (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
def upper (n : ℕ) : ℝ := (n:ℝ)+1
def interval (n : ℕ) : Set Point := {k | Plane.sq k ∈ Icc (lower n) (upper n)}
def part (g : Spec) (n : ℕ) : Spec := (interval n).indicator g

theorem pos (n : ℕ) : 0 < lower n := by unfold lower; positivity

theorem ordered (n : ℕ) : lower n ≤ upper n := by
  have h : (1:ℝ) ≤ (n:ℝ)+1 := by simp
  exact (inv_le_one_of_one_le₀ h).trans h

theorem measurable (n : ℕ) : MeasurableSet (interval n) :=
  measurableSet_Icc.preimage (by unfold Plane.sq; fun_prop : Measurable (Plane.sq))

theorem support (g : Spec) (n : ℕ) : band (lower n) (upper n) (part g n) := by
  intro k hk
  by_contra h
  exact hk (indicator_of_notMem (s := interval n) h g)

theorem l2 {g : Spec} (hg : L2 g) (n : ℕ) : L2 (part g n) := by
  refine ⟨hg.1.indicator (measurable n), ?_⟩
  convert hg.2.indicator (measurable n) using 1
  ext k
  by_cases h : k ∈ interval n <;> simp [part,indicator,h]

theorem enter {k : Point} (hk : k ≠ 0) : ∀ᶠ n in atTop, k ∈ interval n := by
  have hp : 0 < Plane.sq k := by
    by_contra! he
    unfold Plane.sq at he
    exact hk (Prod.ext (by change k.1 = 0; nlinarith [sq_nonneg k.2])
      (by change k.2 = 0; nlinarith [sq_nonneg k.1]))
  obtain ⟨n,hn⟩ := exists_nat_gt (max (Plane.sq k) (Plane.sq k)⁻¹)
  filter_upwards [eventually_ge_atTop n] with i hi
  have h := hn.trans_le ((Nat.cast_le (α := ℝ)).mpr hi)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  exact ⟨(inv_le_comm₀ (by positivity) hp).mpr (by linarith), by unfold upper; linarith⟩

variable {A g : Spec} {w : Field}

theorem energy_le (hw : ∀ k, 0 ≤ w k) (hi : finite w g) (n : ℕ) :
    energy w (part g n) ≤ energy w g := by
  have e : (fun k => w k * ‖part g n k‖^2) =
      (interval n).indicator (fun k => w k * ‖g k‖^2) := by
    ext k
    by_cases h : k ∈ interval n <;> simp [part,indicator,h]
  unfold energy
  rw [e]
  refine integral_mono (Integrable.indicator hi (measurable n)) hi ?_
  intro k
  by_cases h : k ∈ interval n
  · exact le_of_eq (indicator_of_mem h _)
  rw [indicator_of_notMem h]
  exact mul_nonneg (hw k) (sq_nonneg _)

def both (n : ℕ) : Set (Point × Point) := {z | z.1 ∈ interval n ∧ z.1 - z.2 ∈ interval n}

theorem measurable_both (n : ℕ) : MeasurableSet (both n) :=
  ((measurable n).preimage measurable_fst).inter
    ((measurable n).preimage (measurable_fst.sub measurable_snd))

theorem restrict_form (A g : Spec) (w : Field) (n : ℕ) :
    Function.uncurry (form A (part g n) (mul w (part g n))) =
      (both n).indicator (Function.uncurry (form A g (mul w g))) := by
  funext ⟨k,l⟩
  by_cases h : k ∈ interval n <;> by_cases e : k-l ∈ interval n <;>
    simp [form, mul, both, part, indicator, h, e]

theorem keep (z : Point × Point) (A g : Spec) (w : Field) :
    ∀ᶠ n in atTop, (both n).indicator (Function.uncurry (form A g (mul w g))) z =
      Function.uncurry (form A g (mul w g)) z := by
  obtain ⟨k,l⟩ := z
  by_cases h : k = 0
  · subst k
    exact Eventually.of_forall fun n => by simp [indicator, form, cross]
  by_cases e : k-l = 0
  · have hkl := sub_eq_zero.mp e
    subst k
    exact Eventually.of_forall fun n => by simp [indicator, form, cross, mul_comm l.1 l.2]
  filter_upwards [enter h, enter e] with n hn en
  exact indicator_of_mem (s := both n) ⟨hn,en⟩ _

theorem form_limit
    (hi : Integrable (Function.uncurry (form A g (mul w g))) (volume.prod volume)) :
    Tendsto (fun n => trilinear A (part g n) (mul w (part g n))) atTop
      (𝓝 (trilinear A g (mul w g))) := by
  let G := Function.uncurry (form A g (mul w g))
  let μ := (volume : Measure Point).prod (volume : Measure Point)
  have hm (n : ℕ) : Integrable ((both n).indicator G) μ :=
    hi.indicator (measurable_both n)
  have he (n : ℕ) : trilinear A (part g n) (mul w (part g n)) =
      ∫ z, (both n).indicator G z ∂μ := by
    rw [show (both n).indicator G = _ from (restrict_form A g w n).symm]
    have hp : Integrable (Function.uncurry (form A (part g n) (mul w (part g n))))
        (volume.prod volume) := by rw [restrict_form]; exact hm n
    exact (integral_prod _ hp).symm
  simp_rw [he]
  rw [show trilinear A g (mul w g) = ∫ z, G z ∂μ from (integral_prod _ hi).symm]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖G z‖)
    (Eventually.of_forall fun n => (hm n).1) ?_ hi.norm ?_
  · exact Eventually.of_forall fun n => ae_of_all _ fun z => by
      by_cases hd : z ∈ both n <;> simp [indicator, hd]
  · exact ae_of_all _ fun z => tendsto_const_nhds.congr' ((keep z A g w).mono fun _ e => e.symm)

end Window

end LogEuler.Plane.Rough.Weak
