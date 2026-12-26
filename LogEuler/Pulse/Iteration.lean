/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Pulse.Initial
public import LogEuler.Pulse.Outer
public import LogEuler.Pulse.Control
public import LogEuler.Pulse.Carry
public import LogEuler.Pulse.Gain

/-! A uniform gain in central strain with a quadratic cost in initial scalar gradient energy. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Pulse

variable {f F : Field} {θ : History} {u : ℝ → Point → Point}
  {a ε d c C q B T t : ℝ}

/-- All constants in this estimate are chosen before the exterior solution. -/
theorem insertion_constants :
    ∃ F d C, Response F d ∧ 0 < C ∧ Increase F C := by
  obtain ⟨F,d,h⟩ := exists_response
  obtain ⟨R,hR,ha⟩ := h.1.annulus
  obtain ⟨D,hd,hi⟩ := outer control tangent transport h.1 hR ha
  obtain ⟨C',hc,hcar⟩ := carry h.1 hR ha hd hi
  obtain ⟨C,hC,hg⟩ := gain h.1 hR hc hcar
  exact ⟨F,d,C,h,hC,hg⟩

theorem rate_bound (v : Point → Point) :
    |rate v| ≤ ‖fderiv ℝ v 0‖ := by
  rw [rate, abs_neg, ← Real.norm_eq_abs]
  exact (norm_fst_le _).trans (by
    simpa [Prod.norm_def] using (fderiv ℝ v 0).le_opNorm ((1,0) : Point))

private theorem action_lower (h : Closed (doublePower 0) f T θ u)
    (ha : ∀ s ∈ Icc 0 T, a ≤ rate (u s)) (ht : t ∈ Icc 0 T) :
    a*t ≤ action u t := by
  have hi : IntervalIntegrable (fun s => rate (u s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (cont_rate h).mono (Icc_subset_Icc_right ht.2)
  have hs := intervalIntegral.integral_mono_on ht.1
    (intervalIntegrable_const (c := a)) hi (fun s hs => ha s (Icc_subset_Icc_right ht.2 hs))
  simpa only [action, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t a] using hs

private theorem rate_step (h : Closed (doublePower 0) f T θ u)
    (hF : Response F d) (hb : 1 ≤ B) (hT : B*T ≤ 1) (hu : Cap u T B)
    (ha : 0 < a) (hr : ∀ s ∈ Icc 0 T, a ≤ rate (u s))
    (hc : 0 < c) (hcost : C*c ≤ d*a/2) (ht : t ∈ Icc 0 T) :
    c*(d*a/2)*t ≤ c * moment (F ∘ stretch (action u t)) - C*c^2*t := by
  have h₁ := action_lower h hr ht
  have h₂ := Tracking.action_small hb hT hu ht
  have h₃ := hF.2.2.2 (action u t) ⟨(mul_nonneg ha.le ht.1).trans h₁,le_of_abs_le h₂⟩
  have h₄ := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h₁ hF.2.2.1.le).trans h₃) hc.le
  have h₅ := mul_le_mul_of_nonneg_right hcost (mul_nonneg hc.le ht.1)
  linarith only [h₄,h₅]

private theorem choose_size {c₀ : ℝ} (h₀ : 0 < c₀) (hC : 0 < C)
    (he : 0 < ε) (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) (ht : 0 < T) (F : Field) :
    ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ C*c ≤ d*a/2 ∧ c^2*initialEnergy F ≤ ε/4 ∧
      c^2*initialEnergy F ≤ q*(c*(d*a/2)*T) := by
  have hK := initialEnergy_nonneg F
  let E := 1+initialEnergy F
  have hE : 0 < E := by unfold E; positivity
  let r := min (ε/4) (q*(d*a/2)*T)
  have hr : 0 < r := by unfold r; positivity
  let c := min (min c₀ 1) (min ((d*a/2)/C) (r/E))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨⟨hc₀,hc₁⟩,hc₂,hc₃⟩ := (show (c ≤ c₀ ∧ c ≤ 1) ∧
      c ≤ (d*a/2)/C ∧ c ≤ r/E by simp only [← le_min_iff]; exact le_rfl)
  have hε := (mul_le_mul_of_nonneg_left (show initialEnergy F ≤ E from
    le_add_of_nonneg_left zero_le_one) hc.le).trans ((le_div_iff₀ hE).mp hc₃)
  rw [le_min_iff] at hε
  refine ⟨c,hc,hc₀,(mul_comm _ _).trans_le ((le_div_iff₀ hC).mp hc₂),?_,?_⟩
  · rw [pow_two, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hc.le hK) hc₁).trans hε.1
  · have hle := mul_le_mul_of_nonneg_left hε.2 hc.le
    linarith only [hle]

private def Stage (ε B T a q b : ℝ) : Prop :=
  ∃ f θ u, Shell f ∧ Closed (doublePower 0) f T θ u ∧ Cap u T B ∧
    (∃ σ : ℝ, σ < ε ∧ ∀ x, ‖fderiv ℝ (u 0) x‖ ≤ σ) ∧ |rate (u 0)| ≤ ε/4 ∧
    (∀ t ∈ Icc 0 T, a ≤ rate (u t)) ∧ initialEnergy f ≤ ε/4 + q * rate (u T) ∧
    b ≤ rate (u T)

/-- Each given strain cap is violated by one of the finite insertions.
No limit of nonsmooth data enters the argument. -/
theorem escape (hf : Shell f) (h : Closed (doublePower 0) f T θ u)
    (he : 0 < ε) (hu : ∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε/4) (he₀ : initialEnergy f ≤ ε/4)
    (ha : 0 < a) (hr : ∀ t ∈ Icc 0 T, a ≤ rate (u t)) (hb : 1 ≤ B) (hT : B*T ≤ 1) :
    ∃ g η v, Shell g ∧ Closed (doublePower 0) g T η v ∧
      (∀ x, ‖fderiv ℝ (v 0) x‖ < ε) ∧ initialEnergy g ≤ ε ∧ ¬ Cap v T B := by
  by_contra hfail
  have hcap {g : Field} {η v} (hg : Shell g) (hv : Closed (doublePower 0) g T η v)
      (hi : ∀ x, ‖fderiv ℝ (v 0) x‖ < ε) (he' : initialEnergy g ≤ ε) : Cap v T B :=
    Classical.byContradiction fun h' => hfail ⟨_,_,_, hg,hv,hi,he',h'⟩
  obtain ⟨F,d,C,hF,hC,hgain⟩ := insertion_constants
  obtain ⟨c₀,h₀,hinit⟩ := init_step hF.1 hF.2.1 ε he
  let q := ε/(4*B)
  have hB := zero_lt_one.trans_le hb
  have hq : 0 < q := by unfold q; positivity
  have hqB : q*B = ε/4 := by unfold q; field_simp
  have ht := h.1
  have ht' : T ∈ Icc (0:ℝ) T := ⟨ht.le, le_rfl⟩
  have hd := hF.2.2.1
  obtain ⟨c,hc,hc₀,hco,hco',hcost⟩ := choose_size h₀ hC he hq hd ha ht F
  let b := c*(d*a/2)*T
  have hb' : 0 < b := by unfold b; positivity
  have iter (n : ℕ) : Stage ε B T a q (n*b) := by
    induction n with
    | zero =>
      have hi : ε/4 < ε := by linarith
      refine ⟨f,θ,u,hf,h,hcap hf h (fun x => (hu x).trans_lt hi) (he₀.trans hi.le),
        ⟨_,hi,hu⟩, (rate_bound _).trans (hu 0), hr,
        he₀.trans (le_add_of_nonneg_right (mul_nonneg hq.le (ha.le.trans (hr T ht')))), ?_⟩
      simpa using ha.le.trans (hr T ht')
    | succ n ih =>
      obtain ⟨g,η,v,hg,hv,hcv,⟨σ,hσ,hiv⟩,hrv,hh,hen,hend⟩ := ih
      obtain ⟨L,hL,hi,hj,hk⟩ := ((eventually_gt_atTop (0:ℝ)).and
        ((hinit hg hv hiv hσ hrv hc hc₀).and ((initialEnergy_addShell hg hF.1 c).and
          (hgain hg hv hb hT hcv hc)))).exists
      have hG := hg.addShell hF.1 hL c
      obtain ⟨φ,w,hw'⟩ := global_euler _ hG.1
      have hw := hw' T ht
      obtain ⟨⟨τ,hτ,hτ'⟩,hzero⟩ := hi hw
      have hvB := (le_abs_self _).trans ((rate_bound _).trans (hcv T ht' 0))
      have hbound : initialEnergy (addShell g F c L) ≤ ε := by
        linarith only [hj,hen,hco',hqB,mul_le_mul_of_nonneg_left hvB hq.le,he]
      have hcw := hcap hG hw (fun x => (hτ' x).trans_lt hτ) hbound
      have hinc (s : ℝ) (hs : s ∈ Icc 0 T) :
          rate (v s) + c*(d*a/2)*s ≤ rate (w s) := by
        linarith only [hk hw hcw s hs, rate_step hv hF hb hT hcv ha hh hc hco hs]
      have hinc' : rate (v T) + b ≤ rate (w T) := hinc T ht'
      refine ⟨_,_,_,hG,hw,hcw,⟨τ,hτ,hτ'⟩,hzero.symm ▸ hrv,?_,?_,?_⟩
      · intro s hs
        exact (hh s hs).trans ((le_add_of_nonneg_right
          (mul_nonneg (by positivity) hs.1)).trans (hinc s hs))
      · linarith only [hj,hen,hcost,mul_le_mul_of_nonneg_left (hinc T ht') hq.le]
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add_left hend b).trans hinc'
  obtain ⟨N,hN⟩ := exists_nat_gt (B/b)
  obtain ⟨g,η,v,_,_,hv,_,_,_,_,hN'⟩ := iter N
  exact ((div_lt_iff₀ hb').mp hN).not_ge
    (hN'.trans ((le_abs_self _).trans ((rate_bound _).trans (hv T ht' 0))))

end LogEuler.Plane.Pulse
