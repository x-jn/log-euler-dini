/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Core
public import LogEuler.Stability.Speed
public import LogEuler.Zoom.DilationCalculus
public import LogEuler.Zoom.DilationFourier

/-! The cost of the insertion in the square of the critical scalar
gradient norm. Separate compact supports avoid all cross terms, even
for the operator norm induced by the maximum norm on the plane. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

def initialEnergy (f : Field) : ℝ := ∫ x, ‖fderiv ℝ f x‖^2

theorem Shell.energyIntegrable {f : Field} (hf : Shell f) :
    Integrable (fun x => ‖fderiv ℝ f x‖^2) := by
  apply ((hf.1.1.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
  exact (hf.2.2.1.fderiv ℝ).mono (fun _ hx he => hx (by simp [he]))

private theorem separated {f F : Field} (hf : Shell f) (hF : Shell F) :
    ∀ᶠ L : ℝ in atTop, ∀ x : Point, x ∉ tsupport f ∨ L • x ∉ tsupport F := by
  obtain ⟨r,hr,h⟩ := hf.2.2.2
  obtain ⟨R,hR⟩ := hF.2.2.1.isCompact.exists_bound_of_continuousOn continuousOn_id
  have hsub : tsupport f ⊆ {z | r ≤ ‖z‖} :=
    closure_minimal (fun z hne => le_of_not_gt fun ht => hne (h z ht.le))
      (isClosed_le continuous_const continuous_norm)
  filter_upwards [eventually_gt_atTop (R/r), eventually_gt_atTop (0:ℝ)] with L hL hL'
  intro x
  by_cases hx : x ∈ tsupport f
  · right
    intro hmem
    have hb : ‖L • x‖ ≤ R := hR _ hmem
    rw [norm_smul, Real.norm_of_nonneg hL'.le] at hb
    exact ((div_lt_iff₀ hr).mp hL).not_ge
      ((mul_le_mul_of_nonneg_left (hsub hx) hL'.le).trans hb)
  exact Or.inl hx

/-- At every sufficiently fine length the exact energy increment is
quadratic in the amplitude and independent of the chosen length. -/
theorem initialEnergy_addShell {f F : Field} (hf : Shell f) (hF : Shell F) (c : ℝ) :
    ∀ᶠ L : ℝ in atTop, initialEnergy (addShell f F c L) =
      initialEnergy f + c^2 * initialEnergy F := by
  filter_upwards [separated hf hF, eventually_gt_atTop (0:ℝ)] with L hsep hL
  let W := fun z : Point => ‖fderiv ℝ F z‖^2
  have hi := (Zoom.integrable_scale hL W).mpr hF.energyIntegrable
  have hs : (∫ z : Point, W (L • z)) = (L^2)⁻¹ * initialEnergy F :=
    Zoom.int_scale hL W
  have he : (fun z => ‖fderiv ℝ (addShell f F c L) z‖^2) =
      fun z => ‖fderiv ℝ f z‖^2 + (c*L)^2 * W (L • z) := by
    funext z
    change ‖fderiv ℝ (f + fun y => c • F (L • y)) z‖^2 =
      ‖fderiv ℝ f z‖^2 + (c*L)^2 * ‖fderiv ℝ F (L • z)‖^2
    rw [fderiv_add (hf.1.1.differentiable (by simp) z)
        ((Zoom.smooth_rescale c L hF.1.1).differentiable (by simp) z),
      Zoom.deriv_rescale c L (hF.1.1.differentiable (by simp))]
    rcases hsep z with hz | hz
    · rw [fderiv_of_notMem_tsupport ℝ hz, zero_add, norm_zero, zero_pow (by decide : 2 ≠ 0),
        zero_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    · simp [fderiv_of_notMem_tsupport ℝ hz]
  unfold initialEnergy
  rw [he, integral_add hf.energyIntegrable (hi.const_mul _), integral_const_mul, hs]
  unfold initialEnergy
  field_simp

/-- This integral is always finite on a shell by `Shell.energyIntegrable`. -/
theorem initialEnergy_nonneg (f : Field) : 0 ≤ initialEnergy f :=
  integral_nonneg fun _ => sq_nonneg _

theorem initialEnergy_smul {f : Field} (hf : Shell f) (c : ℝ) :
    initialEnergy (c • f) = c^2 * initialEnergy f := by
  have he : (fun z => ‖fderiv ℝ (c • f) z‖^2) =
      fun z => c^2 * ‖fderiv ℝ f z‖^2 := by
    funext z
    rw [fderiv_const_smul (hf.1.1.differentiable (by simp) z), norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  unfold initialEnergy
  rw [he, integral_const_mul]

/-- Lowering the amplitude preserves the sign of the initial compression and
permits an independently prescribed bound on the squared gradient norm. -/
theorem lower_seed {f : Field} {θ : History} {u : ℝ → Point → Point} {ε : ℝ}
    (hf : Shell f) (h : Closed (doublePower 0) f 1 θ u)
    (hu : ∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε) (hp : 0 < rate (u 0))
    (a : ℝ) (ha : 0 < a) :
    ∃ g η v, Shell g ∧ Closed (doublePower 0) g 1 η v ∧
      (∀ x, ‖fderiv ℝ (v 0) x‖ ≤ ε) ∧ 0 < rate (v 0) ∧ initialEnergy g ≤ a := by
  have hE := initialEnergy_nonneg f
  let c := min 1 (a / (1 + initialEnergy f))
  have hc : 0 < c := lt_min zero_lt_one (div_pos ha (by positivity))
  have hc' : c ≤ 1 := min_le_left _ _
  have hcE : c * (1 + initialEnergy f) ≤ a :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hg : Shell (c • f) := by
    obtain ⟨hg,ho,hK,r,hr,hz⟩ := hf
    refine ⟨hg.const_smul c, ?_, ?_, r, hr, ?_⟩
    · intro x y
      simp only [Pi.smul_apply, (ho x y).1, (ho x y).2, smul_neg, and_self]
    · exact hK.mono (fun x hx he => hx (by simp [he]))
    · intro x hx
      simp [hz x hx]
  obtain ⟨η,v,hη⟩ := global_euler (c • f) hg.1
  have hv := hη 1 zero_lt_one
  have h₀ : Velocity (doublePower 0) f (u 0) := by
    simpa only [h.2.1] using (h.2.2.2.2.2 0 ⟨le_rfl, h.1.le⟩).2.1
  have hv₀ : Velocity (doublePower 0) (c • f) (v 0) := by
    simpa only [hv.2.1] using (hv.2.2.2.2.2 0 ⟨le_rfl, hv.1.le⟩).2.1
  have heq : v 0 = c • (u 0) :=
    funext fun x => (hv₀.2.2 x).2.trans ((h₀.const_smul c).2.2 x).2.symm
  have hd (x : Point) : fderiv ℝ (v 0) x = c • fderiv ℝ (u 0) x := by
    have hu' := h₀.smooth_of_bound (SymbolBound.doublePower_bound (le_refl _)) hf.1.moments
    rw [heq, fderiv_const_smul (hu'.differentiable (by simp) x)]
  refine ⟨c • f,η,v,hg,hv,fun x => ?_,?_,?_⟩
  · rw [hd, norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc').trans (hu x)
  · have he : rate (v 0) = c * rate (u 0) := by
      unfold rate
      rw [hd]
      change -(c * (fderiv ℝ (u 0) 0 (1,0)).1) = _
      rw [mul_neg]
    rw [he]
    exact mul_pos hc hp
  · rw [initialEnergy_smul hf]
    have hs : c^2 ≤ c := by nlinarith
    exact (mul_le_mul hs (le_add_of_nonneg_left zero_le_one) hE hc.le).trans hcE

end LogEuler.Plane.Pulse
