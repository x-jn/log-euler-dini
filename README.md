# A weighted Dini threshold for Lipschitz velocity in logarithmically enhanced planar Euler equations

**Jianuo Xu** · [Hexagon 2612.08314v1](https://hexagonmath.org/2612.08314v1) · [PDF](output/pdf/log-euler-dini.pdf) · [TeX sources](output/log-euler-dini-tex.zip) · [Theorems](THEOREMS.md) · [Local checks](VERIFICATION.md)

For planar inviscid transport with the Euler velocity law multiplied by
a logarithmic power, we study data in $W^{2,1}$ with dyadic modulus summable
against logᵃ(e+j), 0 ≤ a ≤ 1. For a double logarithm of power 0 ≤ p ≤ a,
every such datum gives global persistence and continuous dependence.
For a double logarithm of power p > a or any positive power of the
single logarithm, one arbitrarily small compact datum for each T > 0
gives loss of Lipschitz velocity at T. The scalar stays in the same
space and has no positive Hölder exponent at zero. The central
derivative and the maximum Euclidean velocity gradient have sharp
rescaled limits. We also prove early velocity gradient inflation for
smooth data on a prescribed interval of existence.

For $u=J\nabla\Lambda^{-2}m(\Lambda)\theta$ with
$J(x,y)=(-y,x)$, the dividing condition in this class is
$\sup_{j\ge0} m(2^j)/\log^a(e+j)<\infty$.
On the loss side, $(T-t)Du(t,0)$ tends to $\mathrm{diag}(1/2,-1/2)$
and $(T-t)\sup_x |Du(t,x)|_{\mathrm{op}}$ tends to $1/2$.
These solutions start from rough data. The smooth examples have a
finite increase in velocity gradient and stay smooth on the prescribed
interval. Finite-time breakdown from smooth data remains open here.

## Reproduce

Use the pinned Lean toolchain through elan. On a fresh checkout run

```sh
lake exe cache get
lake build
lake env lean -j1 Acceptance.lean
lake build Challenge
```

[Solution.lean](Solution.lean) contains the fifteen entry points.
The default targets are the proof library and Solution.
[Challenge.lean](Challenge.lean) is a separate Mathlib-only specification
with fifteen statement placeholders. The proof library and the
[application tests](Acceptance.lean) do not import it. The declarations
to compare are listed in [comparator.json](comparator.json).
Section 7 of the paper specifies what is expressed in Fourier variables
and what is proved on paper.

Run `scripts/paper` with Python 3 and TeX Live to build and independently
recompile the archive. Alternatively extract the archive and run
`pdflatex -no-shell-escape -halt-on-error main.tex` three times.

## Attribution

The companion [scalar gradient growth paper](https://hexagonmath.org/2612.08266v1)
shares smooth transport and kernel estimates. The present project
includes all its local proof dependencies and addresses different
theorems. Bibliographic references are in [the paper](paper/references.tex).

Jianuo Xu specified the research direction and proof standards. OpenAI
Codex and its subagents developed the mathematics, wrote the article
and code, surveyed prior work and performed automated checks.
No independent human verification is claimed. Original material is
© 2026 Jianuo Xu under [CC BY 4.0](LICENSE). Lean, Mathlib and other
dependencies retain their respective licenses.
