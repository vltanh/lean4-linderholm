# Static review record

This is source inspection, not compiler output. No Lean, Lake, build,
Comparator, or CI process was run.

## Snapshot

- 20 Lean source files; 5017 physical lines.
- 301 theorem declarations, including the four deliberate
  Challenge stubs and four matching Solution wrappers. Counts are descriptive;
  they do not certify elaboration or proof validity.
- All Lean files have the modern module header and are below the 10,000-line
  file limit. The Challenge is 260 lines.
- All local imports resolve to files in this snapshot.
- Challenge imports only Mathlib. Solution does not import Challenge.
- The four Challenge/Solution theorem signatures match under whitespace
  normalization. The 32 necessary supporting definitions were copied
  verbatim from their source declarations.
- A comment/string-aware source scan found no intentional proof placeholders,
  custom axiom declarations, native_decide, Lean.ofReduceBool, or unsafe
  declarations in the proof modules. The only four deliberate sorry terms
  are in Challenge.
- Mathlib's exact toolchain was read at the pinned commit and matches.
  All transitive dependency revision/URL pairs match the upstream manifest.
- The archived manuscript retains its exact 153,398-byte UTF-8 text.

## Mathematical source review

The review checked the ordinary geometric meanings and main target;
the octagonal identity; support shifts and denominator signs;
the aspect-profile derivative; the two scalar local absorptions;
the actual near endpoint expressions and cap switches;
the middle interval evaluator's structural soundness and branch formulas;
the rational residual polynomial coefficient and representation formulas;
and the far quartic's rational transfer and convexity.

The high-spread near range does not extend the signed upper-lambda
substitution past its valid domain. It uses actual lower-lambda and
upper-mu secant estimates. Middle vertices are treated through enclosures
of their actual coordinates, with shared branches checked separately.

Relevant Mathlib APIs for geometry, trigonometry, pi bounds, rational casts,
and positive reciprocals were inspected at the pinned revision.
Independent AI source review and exact rational cross-checks are recorded
in the provenance document.

## Follow-up proof and source review

The standalone written proof incorporates the complete geometric and analytic
route, including two explicit arithmetic appendices. The review checked the
seven-disk support identification, actual heptagon area, all contact cases and
boundaries, root monotonicity and endpoint signs, full-body local estimates,
proximity endpoints, true residual coefficients and polygon coverage.
The global spread is explicitly defined as the full reflected-family maximum
minus the fourteen-point average, avoiding confusion with the local finite-array
spread. The energy kernel's standard complex Fourier normalization is explicit.
The strict local absorptions explicitly separate the zero-defect case.

New Lean modules were reviewed for actual barycentric containment, Tonelli's
simplex-area calculation, determinant scaling and the full component-box
Bernstein transfer. Their source scan found no intentional placeholders,
custom axioms, unsafe declarations or native/oracle proofs. Critical measure,
coordinate-equivalence, determinant and translation APIs were read at the exact
Mathlib pin. No build or compilation was used to perform this review.

## Limits

No parsed Lean environment or exported proof was inspected. Syntax,
elaboration, tactic performance, transitive axioms and kernel acceptance
remain unverified. The full geometric theorem is still unproved in this
development; the exact outstanding tasks are in FORMALIZATION_STATUS.md.
