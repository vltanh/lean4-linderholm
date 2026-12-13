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

The draft now connects actual convex bodies to the analytic model: support
separation and similarity; exhaustive triangle tightening and attainment;
C¹,¹ support and bounded curvature; actual Lebesgue area from vertical
sections; and the full infinite Fourier area-deficit formula. It also drafts
integrated octagonal and joint seventh/ninth bounds, positive-moment
constraints, and the spectral envelope.

For the explicit seven-disk heptagon it supplies constant width, actual area,
root existence/uniqueness, and both exact attained enclosure optima. The true
residual constants and all middle vertices are derived from exact expressions;
convex interpolation covers the whole middle balance-point domain.

**The full target is still not proved.** The remaining response-kernel
connections, quantitative local rigidity, global analytic transfer, and final
sharpness/equality assembly are listed in
[FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md). The exact target
`Linderholm.SharpConstantWidthTheory` is unchanged. 
No intentional proof holes, custom axioms, native decision procedure, or
external checker occur in the proof modules. Deliberate theorem stubs occur
only in the standalone Challenge. This source statement does not establish
successful elaboration or kernel verification.

## Palomar draft package

The project includes:

- matching [Challenge](Challenge.lean) and [Solution](Solution.lean) declarations;
- [comparator configuration](comparator.json);
- [formalization metadata](formalization.yaml);
- Lean and Mathlib pinned to matching exact versions;
- Apache-2.0 licensing and explicit AI/review provenance.

The comparator now selects **eleven results**, including actual heptagon
geometry, root uniqueness, both geometric minimum-attainment theorems,
both exact heptagon enclosure optima, and actual area bounds. The original
four finite/scalar comparisons remain. It does not certify the larger sharp
geometric theorem.

No Lean execution, build, compilation, Comparator run, or CI workflow was
performed, as requested. This is not yet a Palomar-ready proof of the sharp
constant-width theorem, and no registry submission is claimed.
