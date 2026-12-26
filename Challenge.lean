/-
Copyright (c) 2026 Jianuo Xu. CC BY 4.0.
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Independent statement file. Only the compared conclusions are left open. -/
@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace LogEuler

/-- Logarithm of one plus squared angular frequency. -/
def single (r : ℝ) : ℝ := Real.log (1 + r ^ 2)

/-- A real power of the single logarithm. -/
def logPower (δ r : ℝ) : ℝ := single r ^ δ

/-- A real power of the double logarithm. Exponent zero gives Euler. -/
def doublePower (γ r : ℝ) : ℝ := Real.log (1 + single r) ^ γ

/-- Symbol of the stream function, with the zero mode set to zero. -/
def potential (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then 0 else m r / r ^ 2

/-- Imaginary part of the velocity symbol. The rotation is counterclockwise. -/
def drift (m : ℝ → ℝ) (k : ℝ × ℝ) : ℝ × ℝ :=
  potential m (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) • (-k.2, k.1)

namespace Plane

/-- Cartesian plane. Its product norm for seminorm estimates is the maximum norm. -/
abbrev Point := ℝ × ℝ

/-- Real-valued spatial scalar. -/
abbrev Field := Point → ℝ

/-- Time-dependent scalar, restricted to the indicated interval in each statement. -/
abbrev History := ℝ → Field

/-- Euclidean scalar product. -/
def dot (x y : Point) : ℝ := x.1 * y.1 + x.2 * y.2

/-- Real Schwartz class, with all spatial seminorms bounded. -/
def Rapid (f : Field) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ a b : ℕ, ∃ C : ℝ, ∀ x : Point,
    (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b f x‖ ≤ C

/-- Fourier transform with negative phase, encoded as a pair of real numbers. -/
def transform (f : Field) (k : Point) : Point :=
  (∫ x, f x * Real.cos (dot k x), ∫ x, -(f x * Real.sin (dot k x)))

/-- Real part of the Fourier velocity integrand at x. -/
def wave (m : ℝ → ℝ) (f : Field) (x k : Point) : Point :=
  let z := transform f k
  (-(z.1 * Real.sin (dot k x) + z.2 * Real.cos (dot k x))) • drift m k

/-- The velocity is given by absolutely convergent Fourier integrals. -/
def Velocity (m : ℝ → ℝ) (f : Field) (v : Point → Point) : Prop :=
  Integrable f ∧ (∀ k, Integrable (fun x => f x * Real.cos (dot k x)) ∧
    Integrable (fun x => -(f x * Real.sin (dot k x)))) ∧
  ∀ x, Integrable (wave m f x) ∧ v x = ((2 * Real.pi) ^ 2)⁻¹ • ∫ k, wave m f x k

/-- Smooth solution on [0,T], with uniform scalar Schwartz bounds and one-sided endpoint equations. -/
def Closed (m : ℝ → ℝ) (f : Field) (T : ℝ) (θ : History)
    (u : ℝ → Point → Point) : Prop :=
  0 < T ∧ θ 0 = f ∧
  ContDiffOn ℝ ∞ (Function.uncurry θ) (Icc 0 T ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
  (∀ a b : ℕ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x : Point,
    (1 + ‖x‖) ^ a * ‖iteratedFDeriv ℝ b (θ t) x‖ ≤ C) ∧
  ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (θ t) ∧ Velocity m (θ t) (u t) ∧
    ∀ x, HasDerivWithinAt (fun s => θ s x) (-(fderiv ℝ (θ t) x (u t x))) (Icc 0 T) t

/-- Each Schwartz datum gives one history solving on all positive time intervals. -/
def Regular (m : ℝ → ℝ) : Prop :=
  ∀ f, Rapid f → ∃ θ u, ∀ T : ℝ, 0 < T → Closed m f T θ u

/-- Equality on the common closed interval, including both velocities. -/
def Unique (m : ℝ → ℝ) : Prop :=
  ∀ f T θ u η v, Closed m f T θ u → Closed m f T η v →
    ∀ t ∈ Icc 0 T, θ t = η t ∧ u t = v t

/-- Uniqueness and a positive time of smooth existence for each datum. -/
def Local (m : ℝ → ℝ) : Prop :=
  Unique m ∧ ∀ f, Rapid f → ∃ T θ u, Closed m f T θ u

/-- A uniform gradient bound on [0,T) gives continuation to some E strictly larger than T. -/
def Continues (m : ℝ → ℝ) : Prop :=
  ∀ {f : Field} {T : ℝ} {θ : History} {u : ℝ → Point → Point}, 0 < T →
    (∀ S ∈ Ioo 0 T, Closed m f S θ u) →
    ∀ {B : ℝ}, (∀ r ∈ Ico 0 T, ∀ x, ‖fderiv ℝ (θ r) x‖ ≤ B) →
    ∃ E > T, ∃ ψ w, Closed m f E ψ w ∧ ∀ r ∈ Ico 0 T, ψ r = θ r ∧ w r = u r

def agrees (f : Field) : Prop := ∀ z : Point, 0 ≤ z.1 * z.2 * f z

/-- Oddness in each coordinate separately. -/
def OddOdd (f : Field) : Prop :=
  ∀ x y : ℝ, f (-x, y) = -f (x, y) ∧ f (x, -y) = -f (x, y)

def sq (k : Point) : ℝ := k.1 ^ 2 + k.2 ^ 2

namespace Pulse

/-- An odd-odd Schwartz function supported in a compact set away from zero. -/
def Shell (f : Field) : Prop :=
  Rapid f ∧ OddOdd f ∧ HasCompactSupport f ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ ≤ r → f x = 0

/-- A pointwise bound on the entire spatial differential throughout the slab. -/
def Cap (v : ℝ → Point → Point) (T B : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ B

/-- Integrated squared operator norm of the scalar differential. -/
def initialEnergy (f : Field) : ℝ := ∫ x, ‖fderiv ℝ f x‖^2

/-- Euler norm inflation at small initial scalar gradient energy. -/
def EnergyPulse : Prop :=
  ∀ ε B : ℝ, 0 < ε → 0 < B → ∃ f T θ u, Shell f ∧
    Closed (doublePower 0) f T θ u ∧ T < ε ∧
    (∀ x, ‖fderiv ℝ (u 0) x‖ < ε) ∧
    Integrable (fun x => ‖fderiv ℝ f x‖^2) ∧ initialEnergy f ≤ ε ∧
    ∃ x, B < ‖fderiv ℝ (u T) x‖

end Pulse
namespace Zoom

/-- Dilation of the scalar with normalization at frequency L. -/
def shrink (m : ℝ → ℝ) (L : ℝ) (f : Field) : Field :=
  fun x => f (L • x) / m L

/-- Dilation of the velocity leaving the time variable unchanged. -/
def reduceV (L : ℝ) (v : Point → Point) : Point → Point :=
  fun x => L⁻¹ • v (L • x)

/-- The symbol of the equation in Euler coordinates. -/
def normalized (m : ℝ → ℝ) (L : ℝ) : ℝ → ℝ := fun r => m (L*r) / m L

/-- Uniform approximation of the velocity law on the compact Euler slab. -/
def TestSlab (m : ℝ → ℝ) : Prop :=
  ∀ {f T θ u}, HasCompactSupport f → Closed (doublePower 0) f T θ u →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ t ∈ Icc 0 T,
    ∀ v, Velocity (normalized m L) (θ t) v →
      ∀ x, ‖v x - u t x‖ ≤ ε ∧ ‖fderiv ℝ v x - fderiv ℝ (u t) x‖ ≤ ε

/-- Approximation of each smooth Euler motion on its entire compact time interval. -/
def Shadows (m : ℝ → ℝ) : Prop :=
  ∀ {f T θ u}, Closed (doublePower 0) f T θ u → HasCompactSupport f →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∃ (η : History) (v : ℝ → Point → Point),
      Closed m (shrink m L f) T (fun t => shrink m L (η t)) (fun t => reduceV L (v t)) ∧
      ∀ t ∈ Icc 0 T, ∀ x, |η t x - θ t x| ≤ ε ∧ ‖v t x - u t x‖ ≤ ε ∧
        ‖fderiv ℝ (η t) x - fderiv ℝ (θ t) x‖ ≤ ε ∧ ‖fderiv ℝ (v t) x - fderiv ℝ (u t) x‖ ≤ ε

/-- Norm inflation for the initial C¹ velocity and W²¹ scalar topology. -/
def Burst (m : ℝ → ℝ) : Prop :=
  ∀ ε B : ℝ, 0 < ε → 0 < B → ∃ f T θ u, Rapid f ∧ OddOdd f ∧
    (∀ x, ε ≤ ‖x‖ → f x = 0) ∧ (∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ ≤ r → f x = 0) ∧
    (∀ x, |f x| ≤ ε) ∧ (∀ b : ℕ, b ≤ 2 →
      Integrable (iteratedFDeriv ℝ b f) ∧ (∫ x, ‖iteratedFDeriv ℝ b f x‖) ≤ ε) ∧
    Closed m f T θ u ∧ T < ε ∧
    (∀ x, ‖u 0 x‖ ≤ ε ∧ ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧
    ∃ x, B < ‖fderiv ℝ (u T) x‖

/-- Squared homogeneous velocity energy of order two before the Parseval factor. -/
def gradEnergy (m : ℝ → ℝ) (f : Field) : ℝ :=
  ∫ k : Point, sq k * (m (√(sq k)))^2 * sq (transform f k)

/-- Absolute convergence of the frequency energy. -/
def GradFinite (m : ℝ → ℝ) (f : Field) : Prop :=
  Integrable (fun k : Point => sq k * (m (√(sq k)))^2 * sq (transform f k))

/-- Small amplitude, small support and small integral norms through order two. -/
def Tiny (ε : ℝ) (g : Field) : Prop :=
  (∀ x, ε ≤ ‖x‖ → g x = 0) ∧ (∀ x, |g x| ≤ ε) ∧
    (∀ b : ℕ, b ≤ 2 → Integrable (iteratedFDeriv ℝ b g) ∧
      (∫ x, ‖iteratedFDeriv ℝ b g x‖) ≤ ε)

/-- The scalar curl, using the order ∂₁u₂ − ∂₂u₁. -/
def curl (u : Point → Point) (x : Point) : ℝ :=
  (fderiv ℝ u x (1,0)).2 - (fderiv ℝ u x (0,1)).1

/-- Uniform oscillation at scale 2 to the power minus j. -/
def osc (g : Field) (j : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x y : Point, ‖x-y‖ ≤ (((2:ℕ):ℝ)^j)⁻¹ ∧ r = |g x - g y|}

/-- The modulus weighted by the adjacent increment of the multiplier. -/
def deltaMod (m : ℝ → ℝ) (g : Field) (j : ℕ) : ℝ :=
  (m (((2:ℕ):ℝ)^(j+1)) - m (((2:ℕ):ℝ)^j)) * osc g j

/-- Prescribed lifespan with small scalar, curl, energy and cumulative distortion. -/
def Window (m : ℝ → ℝ) : Prop :=
  ∀ S ε B : ℝ, 0 < S → 0 < ε → 0 < B → ∃ f θ u T, Pulse.Shell f ∧
    Closed m f S θ u ∧ T ∈ Ioo 0 S ∧ (B+((2 : ℕ) : ℝ))*T < ε ∧
    (∀ t ∈ Icc 0 S, Tiny ε (θ t) ∧ (∀ x, ‖u t x‖ ≤ ε) ∧
      (∀ x, |curl (u t) x| ≤ ε) ∧ Summable (deltaMod m (θ t)) ∧
      (∑' j, deltaMod m (θ t) j) ≤ ε ∧
      (m = single → Summable (osc (θ t)) ∧ (∑' j, osc (θ t) j) ≤ ε)) ∧
    (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧ Pulse.Cap u T (B+((2 : ℕ) : ℝ)) ∧
    (∀ t ∈ Icc 0 T, GradFinite m (θ t) ∧ gradEnergy m (θ t) ≤ ε) ∧
    ∃ x, B < ‖fderiv ℝ (u T) x‖

/-- Arbitrarily large compression along a nonzero direction with small accumulated deformation. -/
def Strains (m : ℝ → ℝ) : Prop :=
  ∀ S ε B : ℝ, 0 < S → 0 < ε → 0 < B → ∃ f θ u T A, Pulse.Shell f ∧
    Closed m f S θ u ∧ T ∈ Ioo 0 S ∧ T < ε ∧ A*T < ε ∧ Pulse.Cap u T A ∧
    (∀ t ∈ Icc 0 S, Tiny ε (θ t) ∧ (∀ x, |curl (u t) x| ≤ ε) ∧ ∀ x, ‖u t x‖ ≤ ε) ∧
    (∀ x, ‖fderiv ℝ (u 0) x‖ ≤ ε) ∧
    (∀ t ∈ Icc 0 T, GradFinite m (θ t) ∧ gradEnergy m (θ t) ≤ ε) ∧
    ∃ x y, y ≠ (0:Point) ∧ dot (fderiv ℝ (u T) x y) y < -B * sq y

end Zoom

namespace Rough

def wt (a : ℝ) (j : ℕ) : ℝ := (log (exp 1 + (j:ℝ))) ^ a

def parts (a : ℝ) (f : Field) (j : ℕ) : ℝ := wt a j * Zoom.osc f j

def ModBound (a : ℝ) (f : Field) (b : ℝ) : Prop :=
  (∀ x, |f x| ≤ b) ∧ Summable (parts a f) ∧ (∑' j, parts a f j) ≤ b

def SobBound (f : Field) (b : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ 2 → Integrable (iteratedFDeriv ℝ i f) ∧
    (∫ x, ‖iteratedFDeriv ℝ i f x‖) ≤ b

def ApproxSob (f : Field) (g : ℕ → Field) : Prop :=
  (∀ n, Rapid (g n)) ∧ (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, SobBound (g n - g m) ε

def XBound (a : ℝ) (f : Field) (b : ℝ) : Prop :=
  Continuous f ∧ ModBound a f b ∧
  ∃ g, ApproxSob f g ∧ ∀ n, SobBound (g n) b

def InX (a : ℝ) (f : Field) : Prop := ∃ b, XBound a f b

abbrev VectorField := Point → Point

abbrev Wind := ℝ → VectorField

def XCont (a : ℝ) (s : Set ℝ) (θ : History) : Prop :=
  (∀ t ∈ s, InX a (θ t)) ∧
    ∀ t ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[s] t, XBound a (θ r - θ t) ε

def ZeroBound (v : VectorField) (b : ℝ) : Prop := ∀ x, ‖v x‖ ≤ b

def OneBound (v : VectorField) (b : ℝ) : Prop :=
  ZeroBound v b ∧ ∀ x, ‖fderiv ℝ v x‖ ≤ b

def BCont (s : Set ℝ) (u : Wind) : Prop :=
  (∀ t ∈ s, Continuous (u t) ∧ ∃ b, ZeroBound (u t) b) ∧
  ∀ t ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[s] t, ZeroBound (u r - u t) ε

def OneCont (s : Set ℝ) (u : Wind) : Prop :=
  (∀ t ∈ s, ContDiff ℝ 1 (u t) ∧ ∃ b, OneBound (u t) b) ∧
  ∀ t ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[s] t, OneBound (u r - u t) ε

def flux (θ : History) (u : Wind) (φ : Field) (s : ℝ) (x : Point) : ℝ :=
  θ s x * (fderiv ℝ φ x (u s x))

def Test (φ : Field) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def Transport (T : ℝ) (θ : History) (u : Wind) : Prop :=
  ∀ φ, Test φ → (∀ s ∈ Icc 0 T, Integrable (flux θ u φ s)) ∧
    ContinuousOn (fun s => ∫ x, flux θ u φ s x) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, (∫ x, θ t x * φ x) = (∫ x, θ 0 x * φ x) +
      ∫ s in (0:ℝ)..t, ∫ x, flux θ u φ s x

def Solves (m : ℝ → ℝ) (a : ℝ) (f : Field) (T : ℝ) (θ : History) (u : Wind) : Prop :=
  0 < T ∧ θ 0 = f ∧ XCont a (Icc 0 T) θ ∧ BCont (Icc 0 T) u ∧
  (∀ t ∈ Icc 0 T, Velocity m (θ t) (u t)) ∧ Transport T θ u

def Global (m : ℝ → ℝ) (a : ℝ) (f : Field) (θ : History) (u : Wind) : Prop :=
  ∀ T : ℝ, 0 < T → Solves m a f T θ u ∧ OneCont (Icc 0 T) u

def Persists (m : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (H : Field → History) (V : Field → Wind), (∀ f, InX a f → Global m a f (H f) (V f)) ∧
    ∀ f, InX a f → ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ g, InX a g → XBound a (g-f) δ →
      ∀ t ∈ Icc 0 T, XBound a (H g t - H f t) ε ∧ OneBound (V g t - V f t) ε

namespace Weak
open scoped ComplexConjugate

abbrev Spec := Point → ℂ

abbrev Path := ℝ → Spec

def spec (f : Field) (k : Point) : ℂ :=
  (transform f k).1 + (transform f k).2 * Complex.I

def cross (l k : Point) : ℝ := l.1 * k.2 - l.2 * k.1

def P (m : ℝ → ℝ) (k : Point) : ℝ := potential m (√(Plane.sq k))

def squareNorm (g : Spec) : ℝ := ∫ k, ‖g k‖^2

def size (g : Spec) : ℝ := √(squareNorm g)

def L2 (g : Spec) : Prop := Measurable g ∧ Integrable (fun k => ‖g k‖^2)

def Hermitian (g : Spec) : Prop := ∀ k, g (-k) = conj (g k)

def advect (m : ℝ → ℝ) (g h : Spec) (k l : Point) : ℂ :=
  ↑(cross l k * P m l) * g l * h (k-l)

def fac : ℝ := ((2*π)^2)⁻¹

def rhs (m : ℝ → ℝ) (g : Spec) (k : Point) : ℂ :=
  (fac:ℂ) * ∫ l, advect m g g k l

def dynamics (m : ℝ → ℝ) (S : ℝ) (g : Path) (f : Spec) : Prop :=
  ∀ᵐ k ∂volume, IntegrableOn (fun t => rhs m (g t) k) (Icc 0 S) ∧
    ∀ t ∈ Icc 0 S, g t k = f k + ∫ s in (0:ℝ)..t, rhs m (g s) k

def Class (p S : ℝ) (g : Path) : Prop :=
  Measurable (Function.uncurry ((Icc 0 S).indicator g)) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 S), L2 (g t) ∧ Hermitian (g t)) ∧
  IntegrableOn (fun t => size (g t)^3) (Icc 0 S) ∧
  (p = 0 → ∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ k, ‖g t k‖ ≤ B)

def Solution (m : ℝ → ℝ) (p S : ℝ) (f : Field) (g : Path) : Prop :=
  0 < S ∧ Class p S g ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 S), ∀ᵐ k ∂volume, Integrable (advect m (g t) (g t) k)) ∧
  dynamics m S g (spec f)

def UniqueTrace (m : ℝ → ℝ) (p S : ℝ) (f : Field) (θ : History) : Prop :=
  Solution m p S f (fun t => spec (θ t)) ∧
  ∀ g : Path, Solution m p S f g → ∀ t ∈ Icc 0 S, g t =ᵐ[volume] spec (θ t)

def good (m : ℝ → ℝ) (p : ℝ) : Prop :=
  0 ≤ p ∧ (m = logPower p ∨ m = doublePower p)

end Weak

def opEuclid (D : Point →L[ℝ] Point) : ℝ :=
  sSup {r : ℝ | ∃ z : Point, Plane.sq z ≤ 1 ∧ r = √(Plane.sq (D z))}

def peakEuclid (v : VectorField) : ℝ := ⨆ x, opEuclid (fderiv ℝ v x)

def stretch : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

def NoHolderAtZero (F : Field) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ M : ℝ, 0 < M → ∀ r : ℝ, 0 < r →
    ∃ x : Point, 0 < ‖x‖ ∧ ‖x‖ < r ∧ M * ‖x‖^α < |F x - F 0|

def Approximated (m : ℝ → ℝ) (a T : ℝ) (θ : History) (u : Wind) : Prop :=
  ∃ (g : ℕ → Field) (ψ : ℕ → History) (v : ℕ → Wind),
    (∀ n, HasCompactSupport (g n) ∧ Closed m (g n) T (ψ n) (v n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      XBound a (ψ n t - θ t) ε ∧ ZeroBound (v n t - u t) ε) ∧
    (∀ S ∈ Ico 0 T, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 S,
      OneBound (v n t - u t) ε) ∧
    Tendsto (fun n => opEuclid (fderiv ℝ (v n T) 0)) atTop atTop

def Identified (m : ℝ → ℝ) (p T : ℝ) (θ : History) (u : Wind) : Prop :=
  ∀ S ∈ Ioc 0 T, Weak.UniqueTrace m p S (θ 0) θ ∧
    ∀ {b : ℝ} {ψ : History} {v : Wind}, Solves m b (θ 0) S ψ v →
      ∀ t ∈ Icc 0 S, ψ t = θ t ∧ v t = u t

def Loss (m : ℝ → ℝ) (p a : ℝ) : Prop :=
  ∀ T ε : ℝ, 0 < T → 0 < ε →
    ∃ θ : History, ∃ u : Wind, Solves m a (θ 0) T θ u ∧
      (∃ K : Set Point, IsCompact K ∧ ∀ t ∈ Icc 0 T, tsupport (θ t) ⊆ K) ∧
      (∀ t ∈ Icc 0 T, ∀ x : Point, x ≠ 0 → ContDiffAt ℝ ∞ (θ t) x) ∧
      (∀ t ∈ Icc 0 T, OddOdd (θ t) ∧ (∀ z : Point, z.1*z.2*θ t z ≤ 0) ∧
        NoHolderAtZero (θ t) ∧ u t 0 = 0) ∧
      (∃ B : ℝ, B < ε ∧ ∀ t ∈ Icc 0 T, XBound a (θ t) B) ∧ OneCont (Ico 0 T) u ∧
      Tendsto (fun t => (T-t) • fderiv ℝ (u t) 0) (𝓝[<] T) (𝓝 ((1/2 : ℝ) • stretch)) ∧
      Tendsto (fun t => (T-t) * peakEuclid (u t)) (𝓝[<] T) (𝓝 (1/2 : ℝ)) ∧
      Tendsto (fun y : ℝ => (u T (0,y)).2 / y) (𝓝[>] 0) atBot ∧
      (¬ ∃ B : ℝ, ∀ᶠ x in 𝓝 (0 : Point), ‖u T x - u T 0‖ ≤ B * ‖x‖) ∧
      Identified m p T θ u ∧ Approximated m a T θ u

end Rough

namespace Verified
open Rough

theorem local_theory {p : ℝ} (hp : 0 < p) :
    (Local (logPower p) ∧ Continues (logPower p)) ∧
    (Local (doublePower p) ∧ Continues (doublePower p)) := by sorry

theorem double_regular {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1) :
    Local (doublePower p) ∧ Regular (doublePower p) := by sorry

theorem persistence {p a : ℝ} (hp : 0 ≤ p) (hpa : p ≤ a) (ha : a ≤ 1) :
    Persists (doublePower p) a := by sorry

theorem weak_uniqueness {m : ℝ → ℝ} {p a T : ℝ} {f : Field} {θ : History} {u : Wind}
    (hm : Weak.good m p) (hs : Solves m a f T θ u) (hu : OneCont (Ico 0 T) u) :
    Weak.UniqueTrace m p T f θ := by sorry

theorem physical_uniqueness {m : ℝ → ℝ} {p a b T : ℝ} {f : Field} {θ ψ : History} {u v : Wind}
    (hm : Weak.good m p) (hs : Solves m a f T θ u) (hu : OneCont (Ico 0 T) u)
    (hg : Solves m b f T ψ v) :
    ∀ t ∈ Icc 0 T, ψ t = θ t ∧ v t = u t := by sorry

theorem logarithmic_loss {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Loss (logPower p) p a := by sorry

theorem single_loss {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Loss single 1 a := by sorry

theorem double_logarithmic_loss {p a : ℝ} (hp : a < p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Loss (doublePower p) p a := by sorry

theorem euler_limit {p : ℝ} (hp : 0 < p) :
    Zoom.Shadows (logPower p) ∧ Zoom.Shadows (doublePower p) := by sorry

theorem euler_inflation : Pulse.EnergyPulse := by sorry

theorem velocity_inflation {p : ℝ} (hp : 0 < p) :
    Zoom.Burst (logPower p) ∧ Zoom.Burst (doublePower p) := by sorry

theorem early_inflation {p : ℝ} (hp : 0 < p) :
    Zoom.Window (logPower p) ∧ Zoom.Window (doublePower p) := by sorry

theorem directional_strain {p : ℝ} (hp : 0 < p) :
    Zoom.Strains (logPower p) ∧ Zoom.Strains (doublePower p) := by sorry

theorem energy_convergence {p : ℝ} (hp : 0 < p) {m : ℝ → ℝ} (hm : m = logPower p ∨ m = doublePower p)
    {R H ε : ℝ} (hr : 0 < R) (hh : 0 < H) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Field}, Rapid g → (∀ x, R < ‖x‖ → g x = 0) →
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ H) →
      Zoom.GradFinite m (Zoom.shrink m L g) ∧ Zoom.GradFinite (doublePower 0) g ∧
        |Zoom.gradEnergy m (Zoom.shrink m L g) - Zoom.gradEnergy (doublePower 0) g| ≤ ε := by sorry

def energyDensity (m : ℝ → ℝ) (f : Field) (k : Point) : ℝ :=
  (1 + sq k)^2 * sq k * (Weak.P m k)^2 * sq (transform f k)

theorem inhomogeneous {p : ℝ} (hp : 0 < p) {m : ℝ → ℝ}
    (hm : m = logPower p ∨ m = doublePower p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Field, Rapid f → Zoom.GradFinite m f →
      Integrable (energyDensity m f) ∧
      (∫ k, energyDensity m f k) ≤ C * (∫ x, ‖f x‖)^2 + 4 * Zoom.gradEnergy m f := by sorry

end Verified
end Plane
end LogEuler
