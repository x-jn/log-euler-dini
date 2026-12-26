# Theorem index

The names below belong to `LogEuler.Plane.Verified` in [Solution.lean](Solution.lean).
The [independent statements](Challenge.lean) include the definitions of the
physical equation, data, comparison paths, limits and smooth approximations.

| Paper | Lean | Scope |
| --- | --- | --- |
| Proposition 2.2 | `local_theory` | Smooth local existence, uniqueness on closed intervals and continuation under bounded scalar gradient for both families with positive exponent. |
| Theorem 2.3 | `double_regular` | Global smooth solutions and uniqueness for the double logarithm through p = 1, including Euler. |
| Theorem 1.1(i), Section 4 | `persistence` | All real data in the weighted Dini and Sobolev intersection, 0 ≤ p ≤ a ≤ 1. A single global solution map continuous on each finite time interval. |
| Theorem 1.1, Sections 3 and 7.1 | `weak_uniqueness` | Fourier comparison in the L³ in time, L² in frequency class. Euler has an additional uniform Fourier bound. Time primitives include the closed endpoint. |
| Theorem 1.1, Section 7.1 | `physical_uniqueness` | Pointwise equality of scalar and velocity including the terminal time for a second physical solution, with first derivative bounds required only of the reference before the endpoint. |
| Theorem 1.1(ii), Corollary 5.2 | `logarithmic_loss` | Single logarithm of any positive power at each index 0 ≤ a ≤ 1. One datum per time and tolerance, with both rates, comparison and smooth approximation. |
| Theorem 1.1(ii), Corollary 5.2 | `single_loss` | The exact symbol log(1+r²), with the full loss conclusion and no positive Hölder exponent at the origin, even initially. |
| Theorem 1.1(ii), Corollary 5.2 | `double_logarithmic_loss` | Double logarithm with p > a. Both rates, comparison and smooth approximation for the same constructed solution. |
| Proposition 6.1 | `euler_limit` | Uniform convergence on a fixed smooth compact Euler trajectory in normalized variables, with first derivatives. |
| Section 6, Euler construction | `euler_inflation` | Euler velocity gradient inflation starting with small velocity gradient and small initial gradient energy of the scalar. |
| Theorem 1.2, short interval consequence | `velocity_inflation` | Small smooth initial data with a short time of large velocity gradient. |
| Theorem 1.2, Corollary 6.3 | `early_inflation` | Prescribed lifespan, early inflation, small cumulative distortion, curl, homogeneous energy, and a small modulus sum weighted by multiplier increments. |
| Section 7.3 | `directional_strain` | A separate smooth example with a large negative directional quadratic form and small accumulated deformation. |
| Section 6, frequency energy limit | `energy_convergence` | Uniform convergence of the rescaled homogeneous energy for bounded support radius and Hessian. |
| Theorem 1.2, Section 7.3 | `inhomogeneous` | Full inhomogeneous Fourier energy bounded by a constant times squared scalar mass norm plus four times homogeneous energy. Apply to the same prescribed-interval solution with smaller tolerance. |

## How the statements fit together

* [Norm](LogEuler/Rough/Norm.lean) and [Solution](LogEuler/Rough/Solution.lean)
  use uniform dyadic moduli on squares and Sobolev completion of Schwartz
  functions. Section 7.1 supplies the norm equivalence. The velocity at
  zero frequency is set to zero and the physical law uses angular frequencies.
* [Positive](LogEuler/Rough/Positive.lean) gives the global solution map.
  [Uniqueness](LogEuler/Rough/Uniqueness.lean) compares with
  [Fourier paths](LogEuler/Rough/Weak.lean). Section 7.1 gives the passage
  from arbitrary physical distributional competitors to this class on paper.
  [Physical uniqueness](LogEuler/Rough/UniquePhysical.lean) works directly
  with a second physical solution. Neither comparison assumes the second
  solution has a Lipschitz velocity.
* [Loss](LogEuler/Rough/Loss.lean) states all conclusions for a single
  pair of fields. The construction in [InsertIteration](LogEuler/Rough/InsertIteration.lean)
  adds finite groups of thin annuli. [Riccati](LogEuler/Rough/Riccati.lean)
  controls their sum. [InsertLoss](LogEuler/Rough/InsertLoss.lean)
  concludes after reversal and strong limits. Section 7.2 distinguishes
  this construction from the direct layer argument in Section 5.
* The two limits use the same time and solution. The matrix is
  diag(1/2, −1/2) and the supremum uses the Euclidean operator norm,
  as defined in [RateNorm](LogEuler/Rough/RateNorm.lean).
* In Theorem 1.2 use `early_inflation` with a smaller tolerance, then
  `inhomogeneous` as in Section 7.3. Parseval identifies this last
  Fourier integral with the inhomogeneous Sobolev energy on paper.
  The directional conclusion has its own existential quantifier.
