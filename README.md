# Sharp constant-width triangle enclosures

Complete written research draft, hand-proof arithmetic, and an **uncompiled partial Lean
formalization** of sharp enclosing-right-triangle results.

The mathematical research claims the optimal area factors

| Containing triangle | Sharp constant-width factor |
| --- | ---: |
| Arbitrary right triangle | 1.87596216939762040335… |
| Isosceles right triangle | 1.8841974735258338… |

For both, the claimed equality bodies are the regular Reuleaux heptagons, up
to similarity. The exact formulas are in the manuscript and Lean definitions.
The general Linderholm problem for arbitrary convex bodies remains outside
this work.

## Research

- **[Full standalone draft proof](docs/full-draft-proof.md)**: all geometric,
  analytic, rigidity and global-exclusion arguments, explicit rational
  arithmetic appendices, and final sharpness/equality assembly.
- [Research map and literature](docs/RESEARCH.md).
- [Complete retained manuscript](docs/archive/manuscript-v3.md).
- [Hand-proof replacement](docs/hand-proof.md): convexity, monotonicity, and
  explicit polynomial positivity replace the former global box certificate
  and residual meshes.
- [Statement fidelity](docs/STATEMENT_FIDELITY.md).
- [Provenance and verification record](docs/PROVENANCE.md).

The hand proof reduces the new global exclusion to 12 near-range endpoint
comparisons, 10 middle-range vertices, and 2 farther-range endpoints, together
with 16 positive-polynomial expansions.

## What the Lean draft does

The proof modules supply explicit theorem bodies for genuine geometric
infrastructure, actual containing support triangles and their Lebesgue areas,
support-function algebra, the sharp octagonal projection estimate, analytic
scalar reductions, polynomial positivity over complete component boxes,
whole-domain near and far comparisons, middle vertex interval bounds,
local energy absorption, and range-assembly lemmas. The complete geometric target is stated precisely
as `Linderholm.SharpConstantWidthTheory` in
[Linderholm/Definitions.lean](Linderholm/Definitions.lean).

**That target is not yet proved in Lean.** The arbitrary-body
curvature/Fourier representation, the rigidity proofs, exact heptagon
optimal-enclosure calculations, and the remaining analytic transfer steps
must still be formalized. The status file lists the boundaries explicitly:
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md).

The supporting source has no intentional proof holes, custom axioms,
native decision procedure, or external checker dependency. The only
deliberate theorem stubs are in the standalone Challenge. This source-level
statement is not a claim of successful elaboration or kernel verification.

## Palomar draft package

The project includes:

- matching [Challenge](Challenge.lean) and [Solution](Solution.lean) declarations;
- [comparator configuration](comparator.json);
- [formalization metadata](formalization.yaml);
- Lean and Mathlib pinned to matching exact versions;
- Apache-2.0 licensing and explicit AI/review provenance.

The comparator currently selects **four supporting results**, accurately
described in the Challenge: octagonal projection, the near rational
substitutions, rational-center residual positivity, and the actual far
quartic. It does not certify the larger geometric theorem.

No Lean execution, build, compilation, Comparator run, or CI workflow was
performed, as requested. This is not yet a Palomar-ready proof of the sharp
constant-width theorem, and no registry submission is claimed.
