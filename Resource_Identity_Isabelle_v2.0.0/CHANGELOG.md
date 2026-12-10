# Changelog

## v2.0.0

### Mathematics and interfaces

- Generalize the semantic dimension parameter from the previous fixed free-abelian vector construction to an abstract dimension algebra. The main whole-process results use the explicit abelian-group and nominal sorts.
- Provide nominally pure wrappers, free abelian group and trivial-group instances; prove algebraic correspondence and full-carrier transport. The independent legacy syntax/semantics is related by preservation and reflection of typing, substitution, reduction, labelled semantics and contextual/NWSS equivalence. No claim of conservativity for arbitrary proper subgroup embeddings is made.
- Retain the three major results, operational adequacy and root context closure. Add the arbitrary infinite-index finite-test interface, selected boundary and representative results, and paper-facing bundles for subject reduction, typed mobility and marked replacement.
- Add four IF10 proof factors. They are downstream additions, not a claim that the existing full-abstraction proof was rewritten to use them.

### Verification and distribution

- Freeze R16, R5 and IF10-R3 (239, 9 and 1 ROOT theories); preserve all 252 theory/ROOT files unchanged. Consolidate the public documentation, index, manifests and optional diagnostic tools. Historical proof dependency and axiom evidence is separately distributed; the automatic axiom provenance review remains unresolved.
- Update the public expansion of NWSS to Nominal Weak Semi-Saturated Bisimilarity. Isabelle identifiers are unchanged from the frozen source.
- The author-run release candidate clean build passed on 10 December 2026, with exit status 0 and post-build verification PASS. The documentation-only final repack preserves the tested source and runner; both AFP fingerprints and the build evidence are included.

### Compatibility and migration

This is a major version, not a drop-in replacement for v1.1.0: the grade parameter meaning, theory/session layout and some imported namespaces have changed. Replace the old `Resource_Identity` session search path with the three new ROOT directories; use a separate extraction and avoid mixing old and new source trees. Adapt imports using the theorem index. Free-grade instantiations and legacy transport are provided, rather than asserting source-level API compatibility. Keep archived v1.1.0 for reproducing earlier clients.

## v1.1.0 (previous public release)

The local archived README/CITATION/CHANGELOG identifies v1.1.0, with Theorem 3, Pack NWSS, and retained Theorems 1–2 and one-shot adequacy; the recorded public session has 560 local theories. Its build record reports successful Isabelle2026 verification on 3 December 2026 JST.

## v1.0.0

Initial public formalization through Theorem 2, two-way one-shot adequacy and 135 local theories. The prior local CITATION and CHANGELOG identify this version.
