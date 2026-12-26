/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertStep
public import LogEuler.Rough.InsertFixed
public import LogEuler.Rough.RateExterior

/-! Unconditional finite insertion and compatible smooth truncations. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S a η τ ε R L A D w e : ℝ} {f g F : Field}
  {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {l N j : ℕ}

theorem Exterior.advance (hs : Exterior m T f θ u) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : Strict m a) (k : ℕ) (he : 0 < ε) : ∃ g ψ v, Good m a T f θ u k ε g ψ v := by
  have hm := hr.enhanced ha
  obtain ⟨d,hd,hd1,hε,h4,hlo⟩ := hs.allowance he
  obtain ⟨η,τ,hη,hτ,hc⟩ := narrow_action hd hd1
  obtain ⟨F,h⟩ := exists_template hη.1 hη.2
  have hw := hs.smooth_away hm ha ha' h hη
  obtain ⟨R,A,hR,hA,hb⟩ := hs.bands hm h hη hw
  exact hs.packet_step ha ha' hr k he hη h hw
    (hb.endpoint hs hm hw hd hd1 hε h4 hlo hc hτ.1 hη h hR hA)

theorem empty (m : ℝ → ℝ) (hT : 0 < T) : Exterior m T 0 0 0 := by
  have h : Closed m 0 T 0 0 := by
    refine ⟨hT,rfl,contDiffOn_const,contDiffOn_const,?_,?_⟩
    · exact fun _ _ => ⟨0,fun _ _ _ => by simp [iteratedFDeriv_zero]⟩
    · intro t ht
      refine ⟨contDiff_const,?_,fun x => ?_⟩
      · have hz (x : Point) : wave m 0 x = 0 := by funext k; simp [wave,transform]
        simp [Velocity,hz]
      · simpa using hasDerivWithinAt_const (s := Icc 0 T) (𝕜 := ℝ) t (0:ℝ)
  exact ⟨h,HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp),by simp [OddOdd],by simp [agrees],⟨1,one_pos,by simp [Dead]⟩,
    fun _ _ => by simp [center]⟩

theorem iterations (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : Strict m a)
    (hT : 0 < T) (he : 0 < ε) :
    ∃ (d : ℕ → ℝ) (f : ℕ → Field) (g : ℕ → History) (v : ℕ → Wind),
      f 0 = 0 ∧ v 0 = 0 ∧ (∀ n, Exterior m T (f n) (g n) (v n)) ∧
      (∀ n, d n ≤ stepError ε n ∧ d n ≤ (1/2:ℝ)^(n+1)) ∧
      ∀ n, Good m a T (f n) (g n) (v n) n (d n) (f (n+1)) (g (n+1)) (v (n+1)) := by
  let d := fun n => min (stepError ε n) ((1/2:ℝ)^(n+1))
  have hd (n) : 0 < d n := by unfold d stepError; positivity
  let X := {z : Field × History × Wind // Exterior m T z.1 z.2.1 z.2.2}
  let z : X := ⟨(0,0,0),empty m hT⟩
  have hn (n : ℕ) (x : X) : ∃ y : X, Good m a T x.1.1 x.1.2.1 x.1.2.2 n
      (d n) y.1.1 y.1.2.1 y.1.2.2 := by
    obtain ⟨f,g,v,h⟩ := Exterior.advance x.2 ha ha' hr n (hd n)
    exact ⟨⟨(f,g,v),h.1⟩,h⟩
  choose next hnext using hn
  let y : ℕ → X := Nat.rec (motive := fun _ => X) z next
  exact ⟨d,fun n => (y n).1.1,fun n => (y n).1.2.1,fun n => (y n).1.2.2,rfl,rfl,
    fun n => (y n).2,fun _ => ⟨min_le_left _ _,min_le_right _ _⟩,fun n => hnext n (y n)⟩

end LogEuler.Plane.Rough.Insert
