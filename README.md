# Sharp constant-width triangle enclosures

Full written research proof and a **complete uncompiled Lean proof draft** of the sharp constant-width enclosure theory.

## Separate unrestricted research

The [unrestricted research extension](docs/unrestricted/README.md) credits the
November 2026 preprint disproving the original factor-two assertion and proves
a stronger continuum lower bound and a universal upper bound:
**2.02648738 < C_* ≤ 10000/4497 < 2.224**. The
[new pen-and-paper bound](docs/unrestricted/adaptive-direction-bound.md)
combines the cap argument with an adaptive quadrilateral enclosure, using
Mögling's classical factor-two theorem for quadrilaterals. The earlier
[diameter-frame theorem](docs/unrestricted/sharp-two-cap-bound.md) remains
sharp at `9/4` under its directional restriction. A separate
[moving-contact theorem](docs/unrestricted/free-contact-continuation.md)
proves a unique optimum over a specified union of contact cages; this class
has not been shown to contain an unrestricted maximizer.
The continuum construction's complete
hand proof covers every triangle orientation and gives an exact minimum for
the stated body. Global results include attainment of the unrestricted supremum, a
quantitative thin-body bound, necessary contact conditions, and finite
approximations with explicit error. **The sharp unrestricted constant remains
undetermined**; the numerical roof-family value near 2.02648739024 is a
candidate only.

This extension has its own [Lean aggregate](Unrestricted.lean),
[Challenge](UnrestrictedChallenge.lean), [Solution](UnrestrictedSolution.lean),
and [status record](docs/unrestricted/STATUS.md). Its source formalization is
partial and uncompiled; the constant-width draft below is preserved.

## Constant-width results

| Containing triangle | Proposed sharp area factor | Equality bodies |
| --- | ---: | --- |
| Arbitrary right triangle | 1.87596216939762040335… | Regular Reuleaux heptagons, up to similarity |
| Isosceles right triangle | 1.8841974735258338… | Regular Reuleaux heptagons, up to similarity |

The constants are defined exactly, using trigonometric expressions and a uniquely isolated aspect root. The statements quantify over every positive-width planar convex body and use actual Lebesgue area and actual containing triangles. The general Linderholm problem for convex bodies without the constant-width assumption remains outside this work.

## Main Lean declarations

- [`Linderholm.sharp_right_theorem`](Linderholm/SharpRight.lean): universal right-triangle bound, exact best constant, and all equality cases.
- [`Linderholm.sharp_isosceles_theorem`](Linderholm/SharpIsosceles.lean): the corresponding isosceles-right theorem.
- [`Linderholm.sharp_constant_width_theory`](Linderholm/SharpConstantWidth.lean): the complete unchanged geometric target, with no additional analytic hypotheses.

The draft connects arbitrary nonsmooth convex bodies to support and curvature, derives actual area and complete infinite Fourier identities, proves global proximity for both competitor classes, and closes quantitative local rigidity through actual switch masses, primitives, response recovery, and cross-energy bounds. Actual rotations and similarities remove phase and width normalization.

## Written proof and research

- **[Full standalone draft proof](docs/full-draft-proof.md)**: the entire geometric and analytic argument, rational arithmetic appendices, sharpness, and equality cases.
- [Hand-proof replacement](docs/hand-proof.md).
- [Research map and literature](docs/RESEARCH.md).
- [Retained manuscript](docs/archive/manuscript-v3.md).
- [Statement fidelity](docs/STATEMENT_FIDELITY.md).
- [Provenance](docs/PROVENANCE.md).

## Verification status

**Source-complete does not mean machine-verified.** No Lean or Lake execution, compilation, build, Comparator run, independent kernel replay, or CI was performed, as explicitly requested. The proof terms may still require elaboration, API, or tactic corrections. No independent mathematical peer review is claimed.

Source review found no deliberate proof holes, custom axioms, native decision procedures, unsafe declarations, or external proof-checker premises in the proof modules. The constant-width package has fourteen deliberate standalone Challenge stubs; the separate unrestricted package has six. See [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md) and [the static review record](docs/STATIC_REVIEW.md).

## Palomar draft package

The package supplies matching [Challenge](Challenge.lean) and [Solution](Solution.lean) declarations, [comparator configuration](comparator.json), [formalization metadata](formalization.yaml), pinned Lean/Mathlib dependencies, Apache-2.0 licensing, and explicit AI provenance. Challenge imports only canonical Mathlib and copies the geometric definitions verbatim.

The comparator selects fourteen statements, including both full sharp theorems and their joint target. Its permitted axioms are only `propext`, `Quot.sound`, and `Classical.choice`. Kernel/comparator verification and any registry submission remain future work; neither is represented as completed.
