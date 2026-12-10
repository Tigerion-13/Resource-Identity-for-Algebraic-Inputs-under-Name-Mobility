# Resource Identity for Algebraic Inputs under Name Mobility

**Isabelle/HOL formalization — version 2.0.0**  
Taiga Sagi · Isabelle2026 / AFP2026

## Overview

This development studies resource identity in a typed name-passing process calculus with algebraic inputs. An algebraic input combines values obtained from communication interfaces. Names can be transmitted and identified through substitution, so the syntax of an input alone does not determine which acquisitions refer to the same resource.

The calculus distinguishes **Occurrence** and **Sharing** (interface-sharing) disciplines. An acquisition role is a leaf position of the input; a resource presentation records a carrier of acquisition resources, their incidence at communication interfaces, and a polynomial over the resources. Occurrence allocates resources per role, while Sharing identifies roles that use the same interface. A provider occurrence is an actual output available in a process; its payload is a value expression. These concepts are not interchangeable. A non-injective name substitution can change resource identification in Sharing. The formalization separates this algebraic phenomenon from operational matching and contextual observation.

## Mathematical results

- **Finite separation (Theorem 1):** presentation isomorphism of same-discipline typed inputs is characterized by agreement on valid finite tests, with the stated finite typing-base assumptions. The indexed extension permits finite tests drawn from an arbitrary infinite index set.
- **Finite input full abstraction (Theorem 2):** for inputs of a common dimension in a finite name environment, uniform extension-stable weak contextual equivalence, presentation isomorphism, strong contextual equivalence and weak contextual equivalence coincide, within a fixed discipline. The development includes one-shot operational adequacy and typed marked replacement.
- **Whole-process full abstraction (Theorem 3):** the extension-stable weak contextual relation (EWBC) coincides with nominal weak semi-saturated bisimilarity (NWSS) at the empty-handle root. Both directions are proved without assuming unproved constructor-compatibility or Pack obligations. The interface includes exact-hole context closure, selected boundary decomposition and representative independence.
- **Dimension algebra:** the semantic grade carrier is abstract. The principal whole-process theorems use the indicated `fs` and `ab_group_add` sorts; a nominally pure wrapper supplies arbitrary HOL abelian groups with trivial nominal action. Free abelian and empty-base (trivial group) instances are provided. Independent old/new syntax and semantics are related by full-carrier transport, including whole-process equivalence.
- **Proof factors:** four additional lemmas concern self-carrier tests, supply-witness transport, VIn residual alpha movement and weak supplied matching. They do not replace the existing upstream proofs merely by being present in a later session.

For exact hypotheses, conclusions, qualified identifiers and source paths see [THEOREM_INDEX.md](THEOREM_INDEX.md). The internal term NWSS is documented here as Nominal Weak Semi-Saturated Bisimilarity; no identification with a general external theory of semi-saturation is asserted.

## Sessions

| Session | Local theories | Purpose |
|---|---:|---|
| `DIM2_D_group` | 239 | Algebra, typed syntax, resources, reduction, equivalences, full abstraction and old/new transport |
| `IF9C_R16` | 9 | Indexed tests, paper-facing interface, residuals, selected boundary and two oracle-check theories |
| `IF10` | 1 | Four additional proof factors |

The sessions retain the original ROOT files and theory contents. Their internal stage names document provenance, not a required reading order. The parent chain is Nominal2 → DIM2_D_group → IF9C_R16 → IF10; HOL-Computational_Algebra is an additional declared session dependency. Optional audit programs are separate from the main sessions.

## Quick start

Install Isabelle2026 and the matching AFP distribution from the official sites. From this extracted directory:

```bash
bash verify.sh
ISABELLE=/path/to/Isabelle2026/bin/isabelle AFP_DIR=/path/to/AFP2026/thys bash build.sh --clean
```

See [BUILD.md](BUILD.md) for dependency fingerprint checking, incremental builds, logs and interactive navigation. Read the principal declarations directly using the index rather than reading every theory in order.

## Verification and scope

The supplied author-run logs show completed builds of all three project sessions and selected-root oracle checking. In this release assembly, 608 historical manifest entries were independently checked, and all 249 theory files and three ROOTs were preserved byte for byte. The recorded dependency and axiom inventories were independently re-parsed; see [VERIFICATION.md](VERIFICATION.md). The separately distributed evidence archive contains the detailed graph and inventory data. The author successfully clean-built all three project sessions from the release candidate on 10 December 2026 (4m13s, exit status 0, post-build manifest PASS). This documentation-only repack retains the identical theories, ROOTs and build scripts. See [VERIFICATION.md](VERIFICATION.md) for the evidence and its limits.

This is an independently versioned formal research result, including post-submission work. It is not an accepted-conference artifact, a claim about what existed at submission, or a proof of complete correspondence to the evolving manuscript. No cross-discipline process equivalence, arbitrary proper-subgroup observational transport, or general magma-level whole-process theorem is asserted. Finite tests do not imply a uniform finite valuation list. Selected oracle checks do not establish axiom independence or complete proof provenance. The automatic axiom audit remains unresolved on type-class obligations.

## License and citation

This distribution retains the BSD 2-Clause license of the previous releases, with the original copyright notice; see [LICENSE](LICENSE) and [THIRD_PARTY_NOTICE.md](THIRD_PARTY_NOTICE.md). The author has confirmed that BSD-2-Clause also covers the newly developed project sources and diagnostics. External Isabelle and AFP sources are not bundled.

See [CITATION.cff](CITATION.cff). Cite the version-specific archived identifier when issued. No new DOI is assigned in this distribution. See [CHANGELOG.md](CHANGELOG.md) for migration information.
