/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.PullForce

/-! Pointwise comparison along two different trajectories, retaining
the cancellation in the entire Hessian forcing difference. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace LogEuler.Plane.Rough

open Saddle

variable {m n : ℝ → ℝ} {f g : Field} {T t L M δ : ℝ} {θ η : History}
  {u v : Wind} {Φ Ψ : Flow} {X Y : ℝ → Point}

theorem grad_diff_norm (f g : Field) (x y : Point) :
    ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g y‖ =
    ‖fderiv ℝ f x - fderiv ℝ g y‖ := by
  let L := continuousMultilinearCurryFin1 ℝ Point ℝ
  have he (a : Field) (z : Point) : L (iteratedFDeriv ℝ 1 a z) = fderiv ℝ a z := by
    apply ContinuousLinearMap.ext
    intro v
    simp [L]
  rw [← he f x, ← he g y, ← map_sub, LinearIsometryEquiv.norm_map]

theorem bilinearForm_norm_diff (a b : Point →L[ℝ] Point →L[ℝ] ℝ) :
    ‖bilinearForm a - bilinearForm b‖ = ‖a-b‖ := by
  have he : bilinearForm a - bilinearForm b = bilinearForm (a-b) := by
    apply ContinuousMultilinearMap.ext
    intro z
    rfl
  rw [he, LinearIsometryEquiv.norm_map]

private theorem hessSource_contracted (G G' : Point →L[ℝ] ℝ)
    (H H' : Point →L[ℝ] Point →L[ℝ] ℝ) (B B' : Point →L[ℝ] Point)
    (J J' : Point →L[ℝ] Point →L[ℝ] Point) :
    ‖hessSource G H B J - hessSource G' H' B' J'‖ ≤
      (2 * ‖B‖ * ‖H-H'‖ + 2 * ‖B-B'‖ * ‖H'‖) +
      ‖bilinearForm ((ContinuousLinearMap.compL ℝ Point Point ℝ G).comp J) -
        bilinearForm ((ContinuousLinearMap.compL ℝ Point Point ℝ G').comp J')‖ := by
  let L := ContinuousLinearMap.compL ℝ Point Point ℝ
  have he : hessSource G H B J - hessSource G' H' B' J' =
      (hessSource 0 H B 0 - hessSource 0 H' B' 0) -
      ((L G).comp J - (L G').comp J') := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    simp [hessSource_apply, L]
    abel
  have hb := hessSource_diff_le 0 0 H H' B B' 0 0
  simp only [sub_self, norm_zero, zero_mul, add_zero] at hb
  rw [he, bilinearForm_norm_diff]
  exact (norm_sub_le (hessSource 0 H B 0 - hessSource 0 H' B' 0)
    ((L G).comp J - (L G').comp J')).trans (add_le_add hb le_rfl)

private theorem path_comparison {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D : E} {F G : ℝ → E} {r : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hF : ContinuousOn F (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (h₁ : A-B = ∫ s in (0:ℝ)..t, F s) (h₂ : C-D = ∫ s in (0:ℝ)..t, G s)
    (hr : ContinuousOn r (Icc 0 T)) (hb : ∀ s ∈ Icc 0 T, ‖F s - G s‖ ≤ r s) :
    ‖A-C‖ ≤ ‖B-D‖ + ∫ s in (0:ℝ)..t, r s := by
  have hF' : IntervalIntegrable F volume 0 t :=
    (hF.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hG' : IntervalIntegrable G volume 0 t :=
    (hG.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have he : A-C = (B-D) + ∫ s in (0:ℝ)..t, F s - G s := by
    rw [intervalIntegral.integral_sub hF' hG', ← h₁, ← h₂]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs => hb s ⟨hs.1.le,hs.2.trans ht.2⟩)
      ((hr.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)))

/-- A common majorant for all three orders in the Sobolev norm. -/
def pullRemainder (i : ℕ) (δ : ℝ) (θ η : History) (u v : Wind) (Φ Ψ : Flow) : History :=
  fun s x => 2*δ*‖pullJet i η Ψ s x‖ +
    ‖pullForce θ u Φ s x - pullForce η v Ψ s x‖

def pullGap (i : ℕ) (θ η : History) (Φ Ψ : Flow) : History :=
  fun s x => ‖pullJet i θ Φ s x - pullJet i η Ψ s x‖

theorem pullJet_continuous (h : Closed m f T θ u) (hΦ : Tracks u T Φ) (i : ℕ) :
    ContinuousOn (Function.uncurry (pullJet i θ Φ)) (Icc 0 T ×ˢ univ) := by
  have hc := (smooth_iterated_space h.1 h.2.2.1 i).continuousOn
  exact hc.comp (continuousOn_fst.prodMk (track_joint hΦ ⟨le_rfl,h.1.le⟩))
    (fun _ hs => ⟨hs.1,mem_univ _⟩)

private theorem pull_cont {E : Type} [TopologicalSpace E] {F : ℝ → Point → E}
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (hΦ : Tracks u T Φ) (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × Point => F p.1 (Φ 0 p.2 p.1)) (Icc 0 T ×ˢ univ) :=
  hc.comp (continuousOn_fst.prodMk (track_joint hΦ ⟨le_rfl,hT.le⟩))
    (fun _ hs => ⟨hs.1,mem_univ _⟩)

theorem pullForce_continuous (h : Closed m f T θ u) (hΦ : Tracks u T Φ) :
    ContinuousOn (Function.uncurry (pullForce θ u Φ)) (Icc 0 T ×ˢ univ) :=
  pull_cont (forcing_continuous h) hΦ h.1

theorem pullGap_continuous (h : Closed m f T θ u) (k : Closed n g T η v)
    (hΦ : Tracks u T Φ) (hΨ : Tracks v T Ψ) (i : ℕ) :
    ContinuousOn (Function.uncurry (pullGap i θ η Φ Ψ)) (Icc 0 T ×ˢ univ) :=
  ((pullJet_continuous h hΦ i).sub (pullJet_continuous k hΨ i)).norm

theorem pullRemainder_continuous (h : Closed m f T θ u) (k : Closed n g T η v)
    (hΦ : Tracks u T Φ) (hΨ : Tracks v T Ψ) (i : ℕ) (δ : ℝ) :
    ContinuousOn (Function.uncurry (pullRemainder i δ θ η u v Φ Ψ)) (Icc 0 T ×ˢ univ) :=
  ((continuousOn_const (c := 2*δ)).mul (pullJet_continuous k hΨ i).norm).add
    ((pullForce_continuous h hΦ).sub (pullForce_continuous k hΨ)).norm

theorem pullRemainder_nonneg {i : ℕ} (hδ : 0 ≤ δ) (s : ℝ) (x : Point) :
    0 ≤ pullRemainder i δ θ η u v Φ Ψ s x := by unfold pullRemainder; positivity

private theorem zero_pull (h : Closed m f T θ u) (hΦ : Tracks u T Φ)
    (ht : t ∈ Icc 0 T) (x : Point) :
    pullJet 0 θ Φ t x = pullJet 0 θ Φ 0 x := by
  have hX := (hΦ.1 0 ⟨le_rfl,h.1.le⟩ x).1
  unfold pullJet
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, h.conserved hX ht, h.2.1]

private theorem time_cost {P Q : History}
    (hp : ContinuousOn (Function.uncurry P) (Icc 0 T ×ˢ univ))
    (hq : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ univ)) (c : ℝ) (x : Point) :
    ContinuousOn (fun s => c*P s x + Q s x) (Icc 0 T) := by
  have hx : ContinuousOn (fun s => (s,x)) (Icc 0 T) := by fun_prop
  have hm : MapsTo (fun s => (s,x)) (Icc 0 T) (Icc 0 T ×ˢ univ) := fun _ hs => ⟨hs,mem_univ _⟩
  exact ((continuousOn_const (c := c)).mul (hp.comp hx hm)).add (hq.comp hx hm)

private theorem along_cost (h : Closed m f T θ u) (k : Closed n g T η v)
    (hΦ : Tracks u T Φ) (hΨ : Tracks v T Ψ) (i : ℕ) (x : Point) (L δ : ℝ) :
    ContinuousOn (fun s => 2*L * pullGap i θ η Φ Ψ s x +
      pullRemainder i δ θ η u v Φ Ψ s x) (Icc 0 T) := by
  exact time_cost (pullGap_continuous h k hΦ hΨ i)
    (pullRemainder_continuous h k hΦ hΨ i δ) (2*L) x

private theorem gap_grad (θ η : History) (Φ Ψ : Flow) (s : ℝ) (x : Point) :
    pullGap 1 θ η Φ Ψ s x = ‖fderiv ℝ (θ s) (Φ 0 x s) - fderiv ℝ (η s) (Ψ 0 x s)‖ :=
  grad_diff_norm _ _ _ _

private theorem gap_hess (θ η : History) (Φ Ψ : Flow) (s : ℝ) (x : Point) :
    pullGap 2 θ η Φ Ψ s x =
      ‖fderiv ℝ (fderiv ℝ (θ s)) (Φ 0 x s) - fderiv ℝ (fderiv ℝ (η s)) (Ψ 0 x s)‖ :=
  norm_hess_diff _ _ _ _

private theorem grad_path_le (h : Closed m f T θ u) (k : Closed n g T η v)
    (hX : Characteristic u T X) (hY : Characteristic v T Y)
    (ht : t ∈ Icc 0 T) {r : ℝ → ℝ} (hc : ContinuousOn r (Icc 0 T))
    (hr : ∀ s ∈ Icc 0 T,
      ‖fderiv ℝ (u s) (X s)‖ * ‖fderiv ℝ (θ s) (X s) - fderiv ℝ (η s) (Y s)‖ +
      ‖fderiv ℝ (u s) (X s) - fderiv ℝ (v s) (Y s)‖ * ‖fderiv ℝ (η s) (Y s)‖ ≤ r s) :
    ‖fderiv ℝ (θ t) (X t) - fderiv ℝ (η t) (Y t)‖ ≤
      ‖fderiv ℝ (θ 0) (X 0) - fderiv ℝ (η 0) (Y 0)‖ + ∫ s in (0:ℝ)..t, r s := by
  rw [h.2.1,k.2.1]
  refine path_comparison ht (gradSource_continuous h hX) (gradSource_continuous k hY)
    (grad_integral h hX ht) (grad_integral k hY ht) hc ?_
  intro s hs
  exact (gradSource_diff_le _ _ _ _).trans (hr s hs)

private theorem hess_path_le (h : Closed m f T θ u) (k : Closed n g T η v)
    (hX : Characteristic u T X) (hY : Characteristic v T Y)
    (ht : t ∈ Icc 0 T) {r : ℝ → ℝ} (hc : ContinuousOn r (Icc 0 T))
    (hr : ∀ s ∈ Icc 0 T,
      (2*‖fderiv ℝ (u s) (X s)‖*‖fderiv ℝ (fderiv ℝ (θ s)) (X s) -
        fderiv ℝ (fderiv ℝ (η s)) (Y s)‖ +
      2*‖fderiv ℝ (u s) (X s) - fderiv ℝ (v s) (Y s)‖ * ‖fderiv ℝ (fderiv ℝ (η s)) (Y s)‖) +
      ‖forcing θ u s (X s) - forcing η v s (Y s)‖ ≤ r s) :
    ‖fderiv ℝ (fderiv ℝ (θ t)) (X t) - fderiv ℝ (fderiv ℝ (η t)) (Y t)‖ ≤
      ‖fderiv ℝ (fderiv ℝ (θ 0)) (X 0) - fderiv ℝ (fderiv ℝ (η 0)) (Y 0)‖ +
        ∫ s in (0:ℝ)..t, r s := by
  rw [h.2.1,k.2.1]
  refine path_comparison (E := Point →L[ℝ] Point →L[ℝ] ℝ) ht
    (hessSource_continuous h hX) (hessSource_continuous k hY)
    (hess_integral h hX ht) (hess_integral k hY ht) hc ?_
  intro s hs
  exact (hessSource_contracted _ _ _ _ _ _ _ _).trans (hr s hs)

/-- A common inequality for orders zero through two, including the
contracted Hessian source as an additive error. -/
theorem pull_point (h : Closed m f T θ u) (k : Closed n g T η v)
    (hΦ : Tracks u T Φ) (hΨ : Tracks v T Ψ)
    (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hl : ∀ s ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (u s) x‖ ≤ L)
    (hd : ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (u s) (Φ 0 x s) - fderiv ℝ (v s) (Ψ 0 x s)‖ ≤ δ)
    {i : ℕ} (hi : i ≤ 2) (ht : t ∈ Icc 0 T) (x : Point) :
    pullGap i θ η Φ Ψ t x ≤ pullGap i θ η Φ Ψ 0 x +
      ∫ s in (0:ℝ)..t, 2*L * pullGap i θ η Φ Ψ s x +
        pullRemainder i δ θ η u v Φ Ψ s x := by
  have hX := (hΦ.1 0 ⟨le_rfl,h.1.le⟩ x).1
  have hY := (hΨ.1 0 ⟨le_rfl,k.1.le⟩ x).1
  have hc := along_cost h k hΦ hΨ i x L δ
  interval_cases i
  · have hg : pullGap 0 θ η Φ Ψ t x = pullGap 0 θ η Φ Ψ 0 x := by
      unfold pullGap
      rw [zero_pull h hΦ ht, zero_pull k hΨ ht]
    rw [hg]
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall ht.1 ?_)
    intro s
    exact add_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (pullRemainder_nonneg hδ s x)
  · rw [gap_grad, gap_grad]
    refine grad_path_le h k hX hY ht hc ?_
    intro s hs
    rw [gap_grad]
    unfold pullRemainder pullJet
    rw [norm_iteratedFDeriv_one]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((hl s hs _).trans (show L ≤ 2*L by linarith only [hL])) (norm_nonneg _))
      ((mul_le_mul_of_nonneg_right
        ((hd s hs x).trans (show δ ≤ 2*δ by linarith only [hδ])) (norm_nonneg _)).trans
          (le_add_of_nonneg_right (norm_nonneg _)))
  · rw [gap_hess, gap_hess]
    refine hess_path_le h k hX hY ht hc ?_
    intro s hs
    rw [gap_hess]
    unfold pullRemainder pullJet
    rw [norm_hess, ← add_assoc (2*L*_)]
    refine add_le_add (add_le_add ?_ ?_) le_rfl
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hl s hs _) (by norm_num))
        (norm_nonneg (fderiv ℝ (fderiv ℝ (θ s)) (Φ 0 x s) - fderiv ℝ (fderiv ℝ (η s)) (Ψ 0 x s)))
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd s hs x) (by norm_num))
        (norm_nonneg (fderiv ℝ (fderiv ℝ (η s)) (Ψ 0 x s)))

end LogEuler.Plane.Rough
