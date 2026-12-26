/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.WeakProductInduction
public import LogEuler.Rough.WeakResolvent

/-! Strain estimate for a single product in a finite positive expansion. -/
@[expose] public section
noncomputable section
namespace LogEuler.Plane.Rough.Weak

/-- All factors have poles bounded by b. The comparison energies use
only the largest pole, including when every pole vanishes. -/
theorem product_bound {A f g : Spec} {B b l u : ℝ} {L : List ℝ}
    (hA : Strain A B) (hf : L2 f) (hg : L2 g) (hl : 0 < l) (hlu : l ≤ u)
    (hf' : band l u f) (hg' : band l u g) (hb : 0 ≤ b) (hL : ∀ t ∈ L, 0 ≤ t ∧ t ≤ b) :
    ‖trilinear A (mul (productWeight b L) f) g -
      trilinear A f (mul (productWeight b L) g)‖ ≤
      8*((L.length:ℝ)+1)*B*Real.sqrt (energy (R b) f)*Real.sqrt (energy (R b) g) := by
  have hr : Product.ResolventBound A B l u := by
    intro w v t hw hv hw' hv' ht
    exact resolvent_comm hA hw hv hl hlu hw' hv' ht
  exact Product.bound hr hA hf hg hl hf' hg' hb hL

end LogEuler.Plane.Rough.Weak
