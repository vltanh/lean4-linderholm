# Static review record

Source inspection snapshot from 12 December 2026. See the [formalization status](../../FORMALIZATION_STATUS.md) for the compiled proof.

## Final source snapshot

- 147 Lean files, including 144 proof modules; 36,048 physical lines; 2,360 theorem/lemma declarations.
- Fourteen intentional Challenge stubs and fourteen matching Solution declarations, including both full sharp theorems and the joint constant-width target.
- Selected theorem signatures match under whitespace normalization.
- The complete geometric definition block is copied verbatim into Challenge.
- The geometric definition code is unchanged from the previous checkpoint; only explanatory comments changed.
- Challenge imports only Mathlib. Proof modules and Solution do not import Challenge.
- Local imports resolve, the dependency graph has no cycles, and the root aggregate imports every proof module.
- Comment/string-aware scans found no `sorry`, `admit`, custom `axiom`, `native_decide`, `Lean.ofReduceBool`, unsafe declaration, or unsafe cast outside the deliberate Challenge stubs.
- Comment/string-aware delimiter checks found no unbalanced parentheses, square/curly brackets, or angle-pair constructors. This is not a Lean parser check.
- Working instructions, toolchain, dependency pins, Apache-2.0 license, archived manuscript, and full written proof are byte-identical to the previous checkpoint.

These counts and scans do not establish proof validity.

## Mathematical source review

The review covered support separation, actual triangle tightening and containment, similarity and area scaling, nonsmooth support/curvature representation, and actual Lebesgue area. The area identity is derived through vertical sections, Lipschitz substitution and integration by parts.

Fourier review covered coefficient normalization, complete infinite series and Parseval, actual positive moments, visible/invisible residue classes, full Green kernels, alias signs, and all retained tails. Actual dihedral averaging and calibrated triangle means were checked against the explicit heptagon.

Both global proximity arguments are supplied: right competitors enter the defect range below 1/160; isosceles competitors have amplitude and defect below 1/500. The near, middle, far and tail exclusions connect their exact scalar inequalities to actual-body estimates. The isosceles finite cutoff includes every mode through 69 and the remaining infinite tail.

Local review checked the exact 28-piece primitive, switch-mass antipodality, weak Fourier differentiation, finite Parseval and the half-weight seventh class. The complete multiplier trace is pi*sin(2*alpha)/4, giving the response bound sin(2*alpha)*E/2. The potential pairing is integral(w*V_mu)=E_w+E_mu−E_eta; the full atomic pairing is 2*E_mu. Consequently the cross term occurs exactly once and is bounded by the actual moment times the global potential slope.

The two quantitative energy bounds and calibrated competitor inequalities feed the scalar absorption proofs. Vanishing moment implies the actual curvature rigidity theorem. Actual rotation, positive scaling, translation and reflection transport the result to the unchanged unrestricted positive-constant-width statements. Final assembly was reviewed for these quantifiers and for actual attainment of equality triangles.

Exact rational development checks confirmed the response constants, mass-energy coefficients, potential bounds and proximity endpoints. For example, the first mass-energy diagonal lies between 0.026726854652892826455 and 0.026726854652892826647, below 0.027. These external arithmetic checks are not proof premises: Lean source supplies ordinary arithmetic and exact certificate proof terms.

## Verification limits

No parsed Lean environment, generated proof object, transitive axiom list, or kernel output was inspected. Syntax beyond the simple source scan, elaboration, API compatibility, tactic performance, and kernel acceptance remain unverified. Source drafts now cover the full target, but they may require corrections when compilation is eventually authorized.

No independent mathematical peer review, Palomar registry submission, or machine-verification result is claimed.
