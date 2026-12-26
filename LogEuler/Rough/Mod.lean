/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.ModFlow

/-! Uniform tails of weighted Dini series for convergent sequences and
their transports by maps with a common Lipschitz bound. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace LogEuler.Plane.Rough

variable {a b c I : ℝ} {f g : Field}

def modTail (a : ℝ) (f : Field) (N : ℕ) : ℝ := ∑' j, parts a f (j+N)

/-- Finite norm of each field is required separately so divergent series
cannot satisfy the tail condition by the default value of a total sum. -/
def UniformModTails {ι : Type*} (a : ℝ) (F : ι → Field) : Prop :=
  (∀ i, ∃ b, ModBound a (F i) b) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ i, modTail a (F i) n ≤ ε

theorem ModBound.tail_sum (hf : ModBound a f b) (N : ℕ) :
    (∑ j ∈ Finset.range N, parts a f j) + modTail a f N = ∑' j, parts a f j :=
  hf.2.1.sum_add_tsum_nat_add N

theorem ModBound.tail_le (hf : ModBound a f b) (N : ℕ) : modTail a f N ≤ b := by
  refine (le_add_of_nonneg_left ?_).trans ((hf.tail_sum N).trans_le hf.2.2)
  exact Finset.sum_nonneg (fun j _ => parts_nonneg _ _ j)

private theorem tail_compare {p : Field} (hf : ModBound a f b) (hg : ModBound a g c)
    (h : ∀ j, parts a p j ≤ parts a f j + parts a g j) (N : ℕ) :
    modTail a p N ≤ modTail a f N + modTail a g N := by
  have h₁ := (summable_nat_add_iff N).mpr hf.2.1
  have h₂ := (summable_nat_add_iff N).mpr hg.2.1
  have hl (j : ℕ) := h (j+N)
  have hs := Summable.of_nonneg_of_le (fun j => parts_nonneg a p (j+N)) hl (h₁.add h₂)
  exact (hs.tsum_le_tsum hl (h₁.add h₂)).trans_eq (h₁.tsum_add h₂)

theorem ModBound.tail_add (hf : ModBound a f b) (hg : ModBound a g c) (N : ℕ) :
    modTail a (f+g) N ≤ modTail a f N + modTail a g N :=
  tail_compare hf hg (hf.parts_add_le hg) N

theorem ModBound.tail_sub (hf : ModBound a f b) (hg : ModBound a g c) (N : ℕ) :
    modTail a (f-g) N ≤ modTail a f N + modTail a g N :=
  tail_compare hf hg (hf.parts_sub_le hg) N

/-- No factor proportional to the number of coarse scales occurs in this
tail inequality. The shift and multiplier depend only on I and a. -/
theorem ModBound.tail_flow (hf : ModBound a f b) (ha : 0 ≤ a) (hI : 0 ≤ I)
    (hΦ : ∃ Φ : Point → Point, g = f ∘ Φ ∧ ∀ x y, ‖Φ x-Φ y‖ ≤ exp I*‖x-y‖) (N : ℕ) :
    modTail a g (N+⌈2*I⌉₊) ≤ (2:ℝ)^a * log (exp 1+I)^a * modTail a f N := by
  have ho := (summable_nat_add_iff (N+⌈2*I⌉₊)).mpr (hf.flow_pow ha hI hΦ).2.1
  have hi := ((summable_nat_add_iff N).mpr hf.2.1).mul_left ((2:ℝ)^a * log (exp 1+I)^a)
  refine (ho.tsum_le_tsum (fun j => ?_) hi).trans_eq tsum_mul_left
  simpa only [Nat.add_assoc] using hf.parts_flow_le ha hI hΦ (j+N)

/-- Uniformity includes the finitely many early terms of the sequence. -/
theorem uniform_tails_of_cauchy {F : ℕ → Field}
    (hF : ∀ n, ∃ b, ModBound a (F n) b)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ModBound a (F n-F m) ε) :
    UniformModTails a F := by
  refine ⟨hF,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε/2) (by positivity)
  have he : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range (N+1), modTail a (F k) n ≤ ε/2 := by
    refine (eventually_all_finset _).mpr ?_
    intro k _
    exact (tendsto_sum_nat_add (parts a (F k))).eventually (ge_mem_nhds (by positivity))
  obtain ⟨J,hJ⟩ := eventually_atTop.mp he
  refine ⟨J,fun n hn k => ?_⟩
  rcases le_total k N with hk | hk
  · exact (hJ n hn k (Finset.mem_range.mpr (by omega))).trans (by linarith)
  obtain ⟨b,hb⟩ := hF N
  have hd := hN k hk N le_rfl
  have hl := hd.tail_add hb n
  rw [sub_add_cancel] at hl
  exact hl.trans ((add_le_add (hd.tail_le n)
    (hJ n hn N (Finset.mem_range.mpr (by omega)))).trans_eq (by ring))

theorem uniform_tails_of_convergence {F : ℕ → Field}
    (hF : ∀ n, ∃ b, ModBound a (F n) b)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ModBound a (F n-f) ε) :
    UniformModTails a F := by
  apply uniform_tails_of_cauchy hF
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc (ε/2) (by positivity))
  refine ⟨N,fun n hn m hm => ?_⟩
  simpa only [sub_sub_sub_cancel_right,add_halves] using (hN n hn).sub (hN m hm)

variable {ι κ : Type*} {F : ι → Field} {G : κ → Field}

/-- A transported family may have arbitrary indices. For example, each
index can consist of an approximation number and an observation time. -/
theorem UniformModTails.flow (hF : UniformModTails a F) (ha : 0 ≤ a) (hI : 0 ≤ I)
    (hG : ∀ i, ∃ k, ∃ Φ : Point → Point, G i = F k ∘ Φ ∧
        ∀ x y, ‖Φ x-Φ y‖ ≤ exp I*‖x-y‖) : UniformModTails a G := by
  constructor
  · intro i
    obtain ⟨k,hΦ⟩ := hG i
    obtain ⟨b,hb⟩ := hF.1 k
    exact ⟨_,hb.flow_pow ha hI hΦ⟩
  intro ε hε
  let C := (2:ℝ)^a * log (exp 1+I)^a
  have hC : 0 < C := mul_pos (by positivity)
    (rpow_pos_of_pos (zero_lt_one.trans_le (log_weight_ge_one hI)) _)
  obtain ⟨N,hN⟩ := hF.2 (ε/C) (div_pos hε hC)
  refine ⟨N+⌈2*I⌉₊,fun n hn i => ?_⟩
  obtain ⟨k,hΦ⟩ := hG i
  obtain ⟨b,hb⟩ := hF.1 k
  have h := hb.tail_flow ha hI hΦ (n-⌈2*I⌉₊)
  rw [Nat.sub_add_cancel (by omega : ⌈2*I⌉₊ ≤ n)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hN _ (by omega : N ≤ n-⌈2*I⌉₊) k)
    hC.le).trans_eq (mul_div_cancel₀ ε hC.ne'))

/-- On a family with uniform tails, small uniform distance already
implies small distance in the full weighted Dini norm. -/
theorem UniformModTails.close (hF : UniformModTails a F) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, (∀ x, |F i x-F j x| ≤ δ) → ModBound a (F i-F j) ε := by
  obtain ⟨N,hN⟩ := hF.2 (ε/4) (by positivity)
  let W := ∑ k ∈ Finset.range N, wt a k
  have hW : 0 ≤ W := Finset.sum_nonneg (fun j _ => (wt_pos a j).le)
  let δ := min ε (ε/(4*(1+W)))
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hδ' : δ*(4*(1+W)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hδ,fun i j h => ⟨fun x => (h x).trans (min_le_left _ _),?_⟩⟩
  obtain ⟨b,hb⟩ := hF.1 i
  obtain ⟨c,hc⟩ := hF.1 j
  have hd := hb.sub hc
  refine ⟨hd.2.1,?_⟩
  have hlo : (∑ k ∈ Finset.range N, parts a (F i-F j) k) ≤ W*(2*δ) := by
    unfold W
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => parts_cap (f := F i-F j) h a k
  have hhi := (hb.tail_sub hc N).trans (add_le_add (hN N le_rfl i) (hN N le_rfl j))
  rw [← hd.tail_sum N]
  linarith only [hlo,hhi,hδ',hδ]

end LogEuler.Plane.Rough
