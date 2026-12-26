/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.InsertIteration
public import LogEuler.Rough.Loss

/-! The concentrating velocity gradient for one rough solution. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler.Plane.Rough.Insert

variable {m : ℝ → ℝ} {T U S a η τ ε R L A D w e : ℝ} {f g F : Field}
  {θ ψ : History} {u v : Wind} {Φ : Saddle.Flow} {l N j : ℕ}

private theorem compact_ends (hs : Closed m f T θ u)
    (h1 : ∀ x : Point, 1 < ‖x‖ → f x = 0)
    (hv : ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ A) :
    HasCompactSupport (-θ T) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point) (1 + A*T)) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  have hn : θ T x ≠ 0 := fun hh => hx (by simp [hh])
  have ht : T ∈ Icc (0:ℝ) T := ⟨hs.1.le,le_rfl⟩
  obtain ⟨X,hX,hXi⟩ := hs.characteristic_nonzero ht hn
  rw [← hXi,hs.conserved hX ht] at hn
  have h0 : ‖X 0‖ ≤ 1 := le_of_not_gt fun h => hn (h1 _ h)
  have hb := Trajectory.bounded_speed hX (fun t ht => hv t (Ioo_subset_Icc_self ht)) ht
  rw [hXi] at hb
  linarith only [h0,hb,norm_le_norm_sub_add x (X 0)]

theorem loss {p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hr : Strict m a)
    (hp : Weak.good m p) : Loss m p a := by
  intro T ε hT he
  obtain ⟨d,f,g,v,hf,hv,hs,hδ,h⟩ := iterations ha ha' hr hT he
  let q := fun n => strain (v n)
  have hm := hr.enhanced ha
  have hy (n t) (ht : t ∈ Icc 0 T) := (h n).2.2.2.2 t ht
  have hi : Increments q T := by
    refine ⟨fun n => (hs n).strain_continuous,fun s _ => ?_,24,by norm_num,?_⟩
    · simp [q,hv,strain,center]
    intro n s hs'
    obtain ⟨hz,h1,h2⟩ := (hy n s hs').1
    refine ⟨hz,(sub_le_sub_left (hδ n).2 _).trans h1,h2.trans ?_⟩
    refine add_le_add ?_ (hδ n).2
    exact le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by nlinarith [hs'.1]))
  have hc (n) := (hs n).1
  have hx (n t) (ht : t ∈ Icc 0 T) := (hy n t ht).2.2.1
  have hu (n t) (ht : t ∈ Ioc 0 T) := (hy n t ⟨ht.1.le,ht.2⟩).2.1
  have ho (n t) (ht : t ∈ Icc 0 T) :=
    (full_symmetry hm (hc n) (hs n).odd (hs n).agree ht).1
  have hz (n : ℕ) (x : Point) (hx : 1 < ‖x‖) : f n x = 0 := by
    induction n with
    | zero => simp [hf]
    | succ n ih => exact ((h n).2.2.1 x hx).trans ih
  have hd (n) := (hδ n).1
  have hd' := (stepError_budget (fun n => (hx n 0 ⟨le_rfl,hT.le⟩).nonneg) hd).1
  obtain ⟨_,_,_,_,hvb,_⟩ := hi.speed_and_strain ⟨p,hp.1,hp.2⟩ hc hf hx hu hd'
  obtain ⟨θ,u,hsol,hk,hsm,hn,hx',hr',hmx,hpk,ht,hl,hcl,hclose,hpre,hdiv⟩ :=
    hi.reverse_exterior hm ha' hc hf hx hu ho (fun n => (hs n).agree) hz
      (fun n => (h n).2.1) (fun _ _ _ => rfl) (fun n => (h n).2.2.2.1)
      (fun n j hj s hst => (hy n s hst).2.2.2 j hj) he hd
  exact ⟨θ,u,hsol,hk,hsm,hn,hx',hr',hmx,hpk,ht,hl,identified hp hsol hr',
    fun n => -g n T,fun n t => -g n (T-t),fun n t => -v n (T-t),
    fun n => ⟨compact_ends (hc n) (hz n) (hvb n),hcl n⟩,hclose,hpre,hdiv⟩

end LogEuler.Plane.Rough.Insert

namespace LogEuler.Plane.Rough

theorem log_loss {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Loss (logPower p) p a :=
  Insert.loss ha ha' ⟨p,Or.inl ⟨rfl,hp⟩⟩ ⟨hp.le,Or.inl rfl⟩

theorem single_loss {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : Loss single 1 a := by
  simpa only [show logPower 1 = single by funext r; simp [logPower]] using
    log_loss one_pos ha ha'

theorem double_loss {p a : ℝ} (hp : a < p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Loss (doublePower p) p a :=
  Insert.loss ha ha' ⟨p,Or.inr ⟨rfl,hp⟩⟩ ⟨ha.trans hp.le,Or.inr rfl⟩

end LogEuler.Plane.Rough
