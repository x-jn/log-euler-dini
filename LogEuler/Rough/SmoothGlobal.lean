/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import LogEuler.Rough.Continuity
public import LogEuler.Rough.Transport
public import LogEuler.Euler.Global

/-!
# Smooth data in the intersection-space theory

The full-plane Fourier and transport identities in the weak solution
refer to the very same fields as the closed smooth solution. In the
regular range a single choice of histories works for all time horizons.
-/

@[expose] public section
noncomputable section
open Set
namespace LogEuler.Plane.Rough

variable {m : ℝ → ℝ} {a p T : ℝ} {f : Field} {θ : History} {u : Wind}

/-- Restrict an arbitrary smooth solution to the intersection-space
formulation without altering the multiplier or the initial datum. -/
theorem solves_of_closed (hm : SymbolBound m) (ha : a ≤ 1)
    (h : Closed m f T θ u) :
    Solves m a f T θ u ∧ OneCont (Icc 0 T) u := by
  have hv := smooth_onecont hm h
  exact ⟨⟨h.1,h.2.1,smooth_xcont_of_le ha h,one_to_bcont hv,
    fun t ht => (h.2.2.2.2.2 t ht).2.1,transport_of_closed hm h⟩,hv⟩

theorem log_solves_of_closed (hp : 0 ≤ p) (ha : a ≤ 1)
    (h : Closed (logPower p) f T θ u) :
    Solves (logPower p) a f T θ u ∧ OneCont (Icc 0 T) u :=
  solves_of_closed (SymbolBound.logPower_bound hp) ha h

theorem double_solves_of_closed (hp : 0 ≤ p) (ha : a ≤ 1)
    (h : Closed (doublePower p) f T θ u) :
    Solves (doublePower p) a f T θ u ∧ OneCont (Icc 0 T) u :=
  solves_of_closed (SymbolBound.doublePower_bound hp) ha h

/-- Retain both the global solution and its original smooth realization. -/
theorem global_smooth_of_regular (hm : SymbolBound m) (ha : a ≤ 1) (hr : Regular m)
    (hf : Rapid f) :
    ∃ θ u, Global m a f θ u ∧ ∀ T : ℝ, 0 < T → Closed m f T θ u := by
  obtain ⟨θ,u,h⟩ := hr f hf
  exact ⟨θ,u,fun T hT => solves_of_closed hm ha (h T hT),h⟩

/-- A common smooth history for every positive time horizon, including
the Euler endpoint and the critical double-logarithmic exponent. -/
theorem double_global_smooth {a p : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1)
    {f : Field} (hf : Rapid f) :
    ∃ θ u, Global (doublePower p) a f θ u ∧
      ∀ T : ℝ, 0 < T → Closed (doublePower p) f T θ u :=
  global_smooth_of_regular (SymbolBound.doublePower_bound hp) ha
    (doublePower_regular hp (hpa.trans ha)).2 hf

end LogEuler.Plane.Rough
