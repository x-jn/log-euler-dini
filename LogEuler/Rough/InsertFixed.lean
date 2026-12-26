/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertControl
public import LogEuler.Rough.InsertFixedRules
import all LogEuler.Rough.Continuity
import LogEuler.Rough.CompletionBasic

/-! The exterior converges on every smooth trial prefix. The bound on its
second velocity jet is uniform in the requested approximation order. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert.Fixed

variable {m : ℝ → ℝ} {T U S t a C R D ρ A η ε δ : ℝ} {k l N : ℕ}
  {f F g : Field} {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {K : Set Point}

private theorem small_x (ha : a ≤ 1) (hR : 1 ≤ R) (hd : 0 < δ)
    (h : xCost * (1+R)^4 * δ ≤ ε)
    (hg : Rapid g) (hz : ∀ x, R < ‖x‖ → g x = 0) (hj : Jets 2 1 δ g) :
    XBound a g ε := by
  have hR' := zero_lt_one.trans_le hR
  rw [mul_assoc] at h
  refine (bound_of_jets ha hg (by positivity) ?_).mono h
  intro i hi x
  rcases le_or_gt ‖x‖ R with hx|hx
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) _)
      (jets_le hj hi x) (norm_nonneg _) (by positivity)
  · have he : g =ᶠ[𝓝 x] 0 :=
      (continuousAt_const.eventually_lt continuous_norm.continuousAt hx).mono
        (fun y hy => hz _ hy)
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity

private theorem close (hC : 0 < C) (hsp : Speed m R C) (he : Exterior m T f θ u)
    (hm : Enhanced m) (ht : Template η F) (hη : η ∈ Ioc 0 1)
    (hD : 1 ≤ D) (hρ : 0 < ρ) (hK : IsCompact K)
    (hk : ∀ x ∈ K, ρ ≤ ‖x‖ ∧ ‖x‖ ≤ R)
    (hz : ∀ s ∈ Icc 0 T, ∀ x ∉ K, θ s x = 0)
    (ho : ∀ {g U S ψ v Φ}, Trial m T f g u U S ψ v Φ → OddOdd g →
      Distort Φ S D ∧ ∀ s ∈ Icc 0 S, ∀ x ∉ K, carry Φ f s x = 0)
    (k : ℕ) (hε : 0 < ε) (hl : 0 < l) :
    ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
      Trial m T f (packet m F l N) u U S ψ v Φ →
      ∀ t ∈ Icc 0 S, Rapid (error f θ Φ t) ∧ Jets k 1 ε (error f θ Φ t) ∧
        Rapid (carry Φ f t) ∧ (∀ x, R < ‖x‖ → carry Φ f t x = 0) ∧
        ∀ x, R < ‖x‖ → error f θ Φ t x = 0 := by
  have hout {x : Point} (hx : R < ‖x‖) : x ∉ K := fun hx' => hx.not_ge (hk x hx').2
  obtain ⟨B,hB,hb⟩ := controls he.1 hm hC hsp (fun s hs x hx => hz s hs x (hout hx)) k
  obtain ⟨δ,hd,hprop⟩ := propagate k he.1.1 hB hε
  filter_upwards [eventually_gt_atTop (0:ℕ),he.packet_pair ht hη hl,
    packet_far (T := T) (f := f) (u := u) hm ht hη hρ hD hd.1 hl k] with N hN hp hfar
  intro U S ψ v Φ h
  obtain ⟨hdist,hcar⟩ := ho h (ht.packet hm hη.1 hη.2 hN).2.1
  have hc := (carry_smooth h.1 h.tracks hp.1).1
  have hg : ContDiffOn ℝ ∞ (Function.uncurry (error f θ Φ)) (Icc 0 U ×ˢ univ) :=
    hc.sub (he.1.2.2.1.mono (prod_mono (Icc_subset_Icc_right h.2.1) Subset.rfl))
  have hg0 : error f θ Φ 0 = 0 := by
    rw [error,carry_zero h.tracks h.1.1, he.1.2.1,sub_self]
  have hgz (s : ℝ) (hs : s ∈ Icc 0 S) (x : Point) (hx : x ∉ K) :
      error f θ Φ s x = 0 := by simp [error,hcar s hs x hx,hz s (h.hT hs) x hx]
  have hr (s : ℝ) (hs : s ∈ Icc 0 S) := rapid_slice hg hK (hgz s hs) (h.hU hs)
  have hr' (s : ℝ) (hs : s ∈ Icc 0 S) := rapid_slice hc hK (hcar s hs) (h.hU hs)
  have hgr (s : ℝ) (hs : s ∈ Icc 0 S) : Rapid (group m F l N Φ s) := by
    have hg' := (h.1.rapid_at (h.hU hs)).sub (hr' s hs)
    rwa [h.split hs,add_sub_cancel_left] at hg'
  have hJ : ∀ t ∈ Icc 0 S, Jets k 1 ε (error f θ Φ t) := by
    refine hprop h.1.1 h.2.1 h.2.2.1.2 hg h.1.2.2.2.1 h.tracks hK hgz hg0 ?_
    intro s hs hsmall A hA hj x hx
    have hs' := Ioo_subset_Icc_self hs
    exact hb h hp.1 hs (hr s hs') (fun y hy => hgz s hs' y (hout hy)) (hgr s hs') hd
      (hfar h hdist s hs' (hgr s hs') x (hk x hx).1) hsmall hA hj
  intro t ht
  exact ⟨hr t ht,hJ t ht,hr' t ht,fun x hx => hcar t ht x (hout hx),
    fun x hx => hgz t ht x (hout hx)⟩

end LogEuler.Plane.Rough.Insert.Fixed

namespace LogEuler.Plane.Rough.Insert

/-- The smallness on the exterior needs only the upper restriction on
the modulus exponent. Uniformity is over every trial, including its
endpoints, before the new time of existence has been selected. -/
theorem Exterior.smooth_away {m : ℝ → ℝ} {T a η : ℝ} {f F : Field} {θ : History} {u : Wind}
    (he : Exterior m T f θ u) (hm : Enhanced m) (_ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : Template η F) (hη : η ∈ Ioc 0 1) : SmoothAway m a T f F θ u := by
  obtain ⟨D,hD,ρ,hρ,R,hR,K,hK,hk,hz,ho⟩ := Fixed.annulus he hm
  obtain ⟨C,hC,hsp⟩ := Fixed.speed hm hR
  obtain ⟨H,hH,hu⟩ := Fixed.uniform he.1 2
  refine ⟨C*(H+1),by positivity,?_⟩
  intro k ε hε
  have hx : 0 < xCost := lt_of_lt_of_le (by norm_num) xCost_ge
  have hr := zero_lt_one.trans_le hR
  let δ := min (min 1 ε) (min (ε / C) (ε / (xCost * (1+R)^4)))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 ∧ δ ≤ ε ∧ C * δ ≤ ε ∧ xCost * (1+R)^4 * δ ≤ ε := by
    rw [mul_comm C,mul_comm _ δ,← le_div_iff₀ hC,← le_div_iff₀ (by positivity)]
    unfold δ
    simp
  filter_upwards [eventually_gt_atTop (0:ℕ)] with l hl
  filter_upwards [Fixed.close hC hsp he hm ht hη hD hρ hK hk hz ho (max k 2) hd hl]
    with N hn
  intro U S ψ v Φ h t hs
  obtain ⟨hg,hj,hc,hcout,hgout⟩ := hn h t hs
  have hj₂ := Fixed.jets_mono hj (le_max_right _ 2) le_rfl
  refine ⟨hg,Fixed.small_x ha' hR hd hd'.2.2.2 hg hgout hj₂,
    Fixed.jets_mono hj (le_max_left _ _) hd'.2.1,?_,?_⟩
  · have hw := Fixed.jets_mono (hsp hd hg hgout hj₂) le_rfl hd'.2.2.1
    exact ⟨fun x => by simpa using Fixed.jets_le hw (show 0 ≤ 2 by decide) x,
      fun x => by simpa only [norm_iteratedFDeriv_one] using
        Fixed.jets_le hw (show 1 ≤ 2 by decide) x⟩
  · refine hsp (by positivity) hc hcout ?_
    intro i hi x
    have hsum := Fixed.jet_add (he.1.rapid_at (h.hT hs)).1 hg.1 i x
    rw [show θ t + error f θ Φ t = carry Φ f t by unfold error; exact add_sub_cancel _ _]
      at hsum
    simpa only [one_pow,mul_one] using hsum.trans
      (add_le_add (Fixed.jets_le (hu t (h.hT hs)) hi x)
        ((Fixed.jets_le hj₂ hi x).trans hd'.1))

end LogEuler.Plane.Rough.Insert
