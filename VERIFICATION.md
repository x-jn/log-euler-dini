# Local verification on 26 December 2026 UTC

Lean 4.37.1 and Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
The release tree used separate build directories and matching cached
objects. [Source hashes](verification/sources.sha256) identify the
checked code, lockfile, paper, archive and PDF.

| Command | Exit | Result |
| --- | --- | --- |
| `lake --no-build build +Mathlib:olean` | 0 | Locked Mathlib cache checked |
| `lake build` | 0 | 7,505 jobs in the default build graph, including Solution |
| `lake env lean -j1 Acceptance.lean` | 0 | 24 applications and [15 axiom reports](verification/axioms.txt) |
| `lake build Challenge` | 0 | Independent specification with 15 expected placeholder warnings |
| `scripts/paper` | 0 | [Identical 25-page PDFs](verification/paper.txt) from the source tree and isolated archive |

All fifteen axiom sets consist of `propext`, `Classical.choice` and
`Quot.sound`. The specification and solution theorem signatures agree
in source. The solution and its project dependencies have no specification
imports, proof placeholders, extra axioms or native decision procedures.
These are local Lean and source checks. No separate Comparator or
external kernel replay is claimed for this release. For the scope of
the mathematical translation see [the index](THEOREMS.md) and Section 7.
