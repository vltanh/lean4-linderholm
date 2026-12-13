# Credits

The-Anh Vu-Le maintains this repository. The project uses Lean, Lake,
Mathlib, and the Palomar Challenge and Solution conventions.

The [manuscript](paper/main.pdf) and [literature review](prior-work.md)
credit published results, related manuscripts, and independent
formalizations. The [hand-proof companion](proof/hand-proof.md) contains
the global convexity and polynomial argument. The [research archive](archive/)
contains working mathematical notes and the source inspection record.

The [formalization status](../FORMALIZATION_STATUS.md) gives the scope
of the Lean build, axiom audit, and Comparator verification.

## Production and verification

The research and Lean drafting used ChatGPT with GPT-6 Astra Pro for
geometric arguments, analytic estimates, finite certificates, and source
review. Codex with GPT-6 was used for Lean proof completion, compilation,
axiom inspection, Comparator, manuscript preparation, and metadata checks.
Elapsed time and spend were untracked.

The [source review record](archive/static-review.md) describes the checks
of the geometric reduction, Fourier and rigidity arguments, and scalar
certificates. Review evidence consists of source review and mechanical
checks. The [hosted mechanical preflight](https://github.com/vltanh/lean4-linderholm/actions/runs/49121882062)
records verification of commit `f29475175f777ece90cc00d5ea35e385c36fc621`.

The project and its sources are distributed under the
[Apache-2.0 license](../LICENSE).
