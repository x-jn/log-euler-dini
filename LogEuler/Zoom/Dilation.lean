/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Zoom.DilationFourier
public import LogEuler.Zoom.DilationCalculus

/-! The exact dilation of solutions and the induced local and continuation
theory. The time interval and the time variable are unchanged. -/
@[expose] public section
noncomputable section
open Set
open scoped ContDiff
namespace LogEuler.Plane.Zoom

variable {m p : ℝ → ℝ} {L c : ℝ} {f : Field} {T : ℝ}
  {η : History} {v : ℝ → Point → Point}

/-- Amplitude and spatial scale are independent. The relation of the symbols
is imposed at all radii, including zero. -/
theorem rescale_closed (hL : 0 < L) (hm : ∀ r, p r = c * m (L*r))
    (h : Closed p f T η v) :
    Closed m (fun x => c • f (L • x)) T (fun t x => c • η t (L • x))
      (fun t => reduceV L (v t)) := by
  let S : ℝ × Point → ℝ × Point := fun z => (z.1, L • z.2)
  have hd : ContDiff ℝ ∞ S := contDiff_fst.prodMk (contDiff_snd.const_smul L)
  have hs : MapsTo S (Icc 0 T ×ˢ (univ : Set Point)) (Icc 0 T ×ˢ univ) :=
    fun _ hz => ⟨hz.1, mem_univ _⟩
  refine ⟨h.1, congrArg (fun g : Field => fun x => c • g (L • x)) h.2.1,
    (h.2.2.1.comp hd.contDiffOn hs).const_smul c,
    (h.2.2.2.1.comp hd.contDiffOn hs).const_smul L⁻¹, ?_, ?_⟩
  · intro a b
    obtain ⟨C, hC⟩ := h.2.2.2.2.1 a b
    refine ⟨((1 + L⁻¹)^a * ‖c * L^b‖) * C, fun t ht x => ?_⟩
    exact (rescale_bound hL c (h.2.2.2.2.2 t ht).1 a b x).trans
      (mul_le_mul_of_nonneg_left (hC t ht _) (by positivity))
  · intro t ht
    obtain ⟨hη, hv, hp⟩ := h.2.2.2.2.2 t ht
    refine ⟨smooth_rescale _ _ hη, velocity_rescale hL hm hv, fun x => ?_⟩
    unfold reduceV
    rw [rescale_material hL c (hη.differentiable (by simp)), ← smul_neg]
    exact (hp (L • x)).const_smul c

private def unshrink (m : ℝ → ℝ) (L : ℝ) (f : Field) : Field :=
  fun x => m L • f (L⁻¹ • x)

private theorem unshrink_shrink (hL : 0 < L) (hm : 0 < m L) (f : Field) :
    unshrink m L (shrink m L f) = f := by
  funext x
  rw [shrink_eq]
  unfold unshrink
  exact (congrArg (fun y => m L • (m L)⁻¹ • f y) (smul_inv_smul₀ hL.ne' x)).trans
    (smul_inv_smul₀ hm.ne' _)

private theorem reduceV_inv (hL : 0 < L) (v : Point → Point) :
    reduceV L⁻¹ (reduceV L v) = v := by
  funext x
  simp only [reduceV, inv_inv, smul_inv_smul₀ hL.ne']

private theorem unshrink_closed (hL : 0 < L) (hm : 0 < m L) (h : Closed m f T η v) :
    Closed (normalized m L) (unshrink m L f) T
      (fun t => unshrink m L (η t)) (fun t => reduceV L⁻¹ (v t)) := by
  apply rescale_closed (inv_pos.mpr hL) _ h
  intro r
  rw [normalized, mul_inv_cancel_left₀ hL.ne', mul_div_cancel₀ _ hm.ne']

/-- Space and amplitude dilation is an equivalence of solutions in the
original real Fourier formulation, with no frequency cutoff. -/
theorem dilation (hL : 0 < L) (hm : 0 < m L)
    {f : Field} {T : ℝ} {η : History} {v : ℝ → Point → Point} :
    Closed m (shrink m L f) T (fun t => shrink m L (η t)) (fun t => reduceV L (v t)) ↔
      Closed (normalized m L) f T η v := by
  constructor
  · intro h
    simpa only [unshrink_shrink hL hm, reduceV_inv hL] using unshrink_closed hL hm h
  · intro h
    simp only [shrink_eq]
    exact rescale_closed hL (fun r => div_eq_inv_mul _ _) h

/-- Transfer of existence, uniqueness and the gradient continuation criterion.
This statement does not require any bounds uniform in the scale. -/
theorem normalized_theory (hL : 0 < L) (hm : 0 < m L)
    (h : Local m ∧ Continues m) :
    Local (normalized m L) ∧ Continues (normalized m L) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f T θ u η v hθ hη t ht
    obtain ⟨he, hv⟩ := h.1.1 _ _ _ _ _ _ ((dilation hL hm).mpr hθ)
      ((dilation hL hm).mpr hη) t ht
    exact ⟨by simpa only [unshrink_shrink hL hm] using congrArg (unshrink m L) he,
      by simpa only [reduceV_inv hL] using congrArg (reduceV L⁻¹) hv⟩
  · intro f hf
    obtain ⟨T, θ, u, hc⟩ := h.1.2 _ (rapid_shrink (m := m) hL hf)
    refine ⟨T, fun t => unshrink m L (θ t), fun t => reduceV L⁻¹ (u t), ?_⟩
    simpa only [unshrink_shrink hL hm] using unshrink_closed hL hm hc
  · intro f T θ u hT hst B hB
    have hbound (r : ℝ) (hr : r ∈ Ico 0 T) (x : Point) :
        ‖fderiv ℝ (shrink m L (θ r)) x‖ ≤ ‖(m L)⁻¹ * L‖ * B := by
      have ht : r ∈ Icc 0 ((r+T)/2) := ⟨hr.1, by linarith [hr.2]⟩
      have hmid : (r+T)/2 ∈ Ioo 0 T := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hf := ((hst _ hmid).2.2.2.2.2 r ht).1
      rw [shrink_eq, deriv_rescale _ _ (hf.differentiable (by simp)), norm_smul]
      exact mul_le_mul_of_nonneg_left (hB r hr _) (norm_nonneg _)
    obtain ⟨E, hE, ψ, w, hc, he⟩ :=
      h.2 hT (fun S hS => (dilation hL hm).mpr (hst S hS)) hbound
    refine ⟨E, hE, fun t => unshrink m L (ψ t), fun t => reduceV L⁻¹ (w t), ?_, ?_⟩
    · simpa only [unshrink_shrink hL hm] using unshrink_closed hL hm hc
    · intro t ht
      obtain ⟨hψ, hw⟩ := he t ht
      simp only [hψ, hw, unshrink_shrink hL hm, reduceV_inv hL, and_self]

end LogEuler.Plane.Zoom
