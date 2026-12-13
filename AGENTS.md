# Working instructions

- Preserve the exact unrestricted constant-width statement in Linderholm/Definitions.lean.
- Do not claim the geometric main theorem from a finite certificate theorem or from a theorem whose hypotheses include the missing geometry.
- The current user request explicitly forbids building, compiling, running Lean, or dispatching CI. Deliver source drafts and static review only unless the user later changes that instruction.
- Proof modules must not use sorry, admit, custom axioms, native_decide, Lean.ofReduceBool, unsafe declarations, an external checker, or a numerical oracle.
- Deliberate theorem stubs in the standalone Challenge are the only allowed sorry occurrences; document them.
- Use the modern module system and expose definitions that downstream proof modules unfold.
- Keep Challenge imports within the pinned canonical Mathlib/core closure. Do not import local proof modules into Challenge.
- Keep the manuscript claim, formal target, supplied proof terms, and verification status distinct.
- Update FORMALIZATION_STATUS.md and formalization.yaml whenever the scope changes.
- Keep all work in a single research PR unless requested otherwise.
