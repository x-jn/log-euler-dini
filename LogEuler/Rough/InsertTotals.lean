/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertLabel
public import LogEuler.Rough.InsertDistort
public import LogEuler.Rough.InsertNarrow
public import LogEuler.Rough.InsertMoment
public import LogEuler.Rough.InsertWind
public import LogEuler.Rough.InsertSum

/-! Summing the action comparison on geometrically separated layers. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S a η τ ε R L A D w e : ℝ} {f g F : Field}
  {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {l N j : ℕ}

def Effective (m : ℝ → ℝ) (R L e : ℝ) : Prop :=
  ∀ {g : Field} {v : VectorField}, Rapid g → OddOdd g → agrees g → Ring R L g →
    Velocity m g v → Integrable (fun x => g x * moment x) ∧
    (1-e)*m L*(∫ x, g x * moment x) ≤ center v ∧
    center v ≤ (1+e)*m L*(∫ x, g x * moment x)

theorem effective_scales (hm : Enhanced m) (hR : 1 ≤ R) (he : 0 < e)
    (hl : 0 < l) :
    ∀ᶠ N : ℕ in atTop, ∀ j, Effective m R (scale l N j) e := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hm.center_bounds hR he)
  filter_upwards [(scale_tendsto hl).eventually (eventually_ge_atTop M)] with N hN
  exact fun j => hM _ (hN.trans (scale_mono l N (Nat.zero_le j)))

def Tight (ε : ℝ) (u : Wind) (t b : ℝ) : Prop :=
  (1-ε)^2 * exp (-24*t)*exp (-4*action u t) ≤ b ∧
    b ≤ (1+ε)^2 * exp (-4*action u t)

theorem Trial.tight (ht : Trial m T f g u U S ψ v Φ)
    (hs : Exterior m T f θ u) (hm : Enhanced m) (hc : Cone ε η τ)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hη : η ∈ Ioc 0 1) (h : Template η F)
    (hL : 0 < L) (hw : 0 < w) (hr : Effective m R L ε)
    (hn : ∀ x, produce m F w L x ≠ 0 → Narrow u S τ x (Φ 0 x S))
    (hv : let z := carry Φ (produce m F w L) S; Rapid z ∧ OddOdd z ∧ agrees z ∧ Ring R L z) :
    (1-ε)^2*exp (-24*S)*exp (-4*action u S)*w ≤ center (wind m (carry Φ (produce m F w L) S)) ∧
    center (wind m (carry Φ (produce m F w L) S)) ≤ (1+ε)^2*exp (-4*action u S)*w := by
  obtain ⟨h0,ho,ha,hz⟩ := hv
  obtain ⟨hi,hl,hu⟩ := hr h0 ho ha hz (wind_velocity hm h0)
  have hmL := hm.slow.1 L hL
  obtain ⟨hlo,hup⟩ := ht.transfer hc h hm hη hw hL
    (hs.action_nonneg (ht.hT ⟨ht.2.2.1.1,le_rfl⟩)) hn hi
  constructor
  · refine le_trans ?_ hl
    exact le_trans (le_of_eq (by unfold cost; field_simp))
      (mul_le_mul_of_nonneg_left hlo (mul_nonneg (sub_nonneg.mpr h1) hmL.le))
  · exact hu.trans ((mul_le_mul_of_nonneg_left hup
      (mul_nonneg (show 0 ≤ 1+ε by positivity) hmL.le)).trans_eq
      (by unfold cost; field_simp))

theorem scale_window (hl : 0 < l) {K r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∀ j x, scale l N j * ‖(x:Point)‖ ≤ 2 → K * ‖x‖ < r := by
  filter_upwards [(scale_tendsto hl).eventually (eventually_gt_atTop (2*K/r))] with N hN
  intro j x hx
  have hu := (div_lt_iff₀ hr).mp (hN.trans_le (scale_mono l N (Nat.zero_le j)))
  apply (mul_lt_mul_iff_right₀ (scale_pos l N j)).mp
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hx hK.le).trans_lt ((mul_comm _ _).trans_lt hu)

theorem BoundedBands.total (hb : BoundedBands m T f F u R A)
    (hs : Exterior m T f θ u) (hm : Enhanced m) (hc : Cone ε η τ)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hη : η ∈ Ioc 0 1) (h : Template η F)
    (hR : 1 ≤ R) (he : 0 < e) (he1 : e ≤ 1) (he2 : 2*e*T ≤ τ) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ {U S ψ v Φ},
      Trial m T f (packet m F l N) u U S ψ v Φ → Bias u v S e →
      Tight ε u S (center (wind m (group m F l N Φ S))) := by
  obtain ⟨D,hD,hd⟩ := hs.distortion hm
  obtain ⟨r,hr,hr'⟩ := hs.closeToAxis hm he
  filter_upwards [hb,eventually_gt_atTop 0] with l hbl hl
  filter_upwards [hbl,effective_scales hm hR hε hl,scale_window hl (zero_lt_one.trans_le hD) hr,
    eventually_gt_atTop 0] with N hn hc' hx hN
  intro U S ψ v Φ ht hbi
  let b := fun j => band m F l N Φ j S
  have hS : S ∈ Icc 0 S := ⟨ht.2.2.1.1,le_rfl⟩
  have hbase (j) (hj : j < N) := hn ht S hS j hj
  have ho := (h.packet (l := l) hm hη.1 hη.2 hN).2.1
  have h0 : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS.1⟩
  have hlo := hd ht ho
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hN
  let p := (1-ε)^2*exp (-24*S)*exp (-4*action u S)
  let q := (1+ε)^2*exp (-4*action u S)
  have hpoint (j : ℕ) (hj : j < N) : p * (N:ℝ)⁻¹ ≤ center (wind m (b j)) ∧
      center (wind m (b j)) ≤ q * (N:ℝ)⁻¹ := by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hbase j hj
    refine ht.tight hs hm hc hε h1 hη h (scale_pos l N j) (inv_pos.mpr hn') (hc' j) ?_
      ⟨h₁,h₂,h₃,h₄⟩
    intro x hxx
    obtain ⟨h1,h2,_⟩ := h.wedge hη.1 (scale_pos l N j) hxx
    refine ht.narrow hs hm ho he he1 he2 hr' hbi h1 h2 ?_
    intro t hts
    exact (hlo 0 h0 t hts x).trans (hx j x (h.produce_ring hη (scale_pos l N j) x hxx).2).le
  have hrb (j : ℕ) (hj : j < N) : Rapid (b j) := (hbase j hj).1
  have hsum (a : ℝ) : (∑ _j ∈ Finset.range N, a*(N:ℝ)⁻¹) = a := by
    rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
    field_simp
  change Tight ε u S (center (wind m (∑ j ∈ Finset.range N, b j)))
  rw [wind_sum hm hrb, center_sum (v := fun j => wind m (b j))
    (fun j hj => wind_smooth hm (hrb j hj))]
  exact ⟨(hsum p).symm.trans_le (Finset.sum_le_sum fun j hj =>
      (hpoint j (Finset.mem_range.mp hj)).1),
    (Finset.sum_le_sum fun j hj => (hpoint j (Finset.mem_range.mp hj)).2).trans_eq (hsum q)⟩

end LogEuler.Plane.Rough.Insert
