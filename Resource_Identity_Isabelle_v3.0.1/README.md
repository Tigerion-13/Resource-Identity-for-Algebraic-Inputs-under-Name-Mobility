# Resource Identity for Algebraic Inputs under Name Mobility

**Isabelle/HOL formalization — Version 3.0.1**

Taiga Sagi · Graduate School of Informatics, Nagoya University, Japan

## Research overview

In distributed concurrent systems, processes may communicate names as well as numerical values of potentially different dimensions, and combine the latter arithmetically. The structure of an arithmetic computation may be fixed in advance, while the communication interfaces from which its operands are acquired are determined dynamically.

Consider an input that acquires values through two initially distinct interfaces, *a* and *b*, and computes their difference. If name communication identifies these interfaces, the resulting input *a − a* may still require two independently supplied values or may become executable with a single message, reusing its value and yielding zero. We call these disciplines occurrence and interface sharing, respectively. Under interface sharing, name mobility can thus change the acquisition requirements of a computation rather than merely its communication interfaces.

An algebraic input therefore specifies not only what is computed but also what must be acquired for the computation to take place. Ordinary algebraic equality is insufficient to characterize its semantics, since expressions defining the same polynomial may differ in their executability and resource consumption.

We investigate this mechanism in a typed name-passing calculus with asynchronous one-shot providers and atomic algebraic inputs. We represent acquisition requirements and arithmetic computation uniformly through resource presentations, and characterize when initially independent acquisitions become shared under name identification.

This representation provides a common foundation for studying contextual equivalence, algebraic transformations, resource identification, and the preservation of computational behaviour under name mobility. The extended development further investigates the algebraic, combinatorial, nominal, and structural properties of resource presentations.

## Foundations and full abstraction

- **Finite separation.** Non-isomorphic finite resource presentations can be distinguished by suitable finite one-shot tests.
- **Finite-input full abstraction.** For either fixed resource discipline, resource-presentation isomorphism provides a necessary-and-sufficient criterion for contextual interchangeability of well-typed algebraic inputs of the same dimension over a finite typing context. The criterion preserves resource multiplicity, interface assignment, and polynomial dependence. Strong, weak, and extension-stable weak contextual interchangeability coincide for these inputs.
- **Resource identity under name mobility.** For initially name-linear inputs, the occurrence-based and interface-sharing presentations after renaming coincide up to isomorphism precisely when name mobility preserves the distinctions between the interfaces used. Within either discipline, presentation isomorphism is preserved by potentially non-injective typed name replacements.
- **Whole-process weak full abstraction.** A symbolic labelled semantics represents outstanding resource demands after partial provision by parallel processes, while semantic handles distinguish extruded identities from initially public names. For either discipline, nominal weak semi-saturated bisimilarity characterizes extension-stable weak reduction-barbed congruence at the empty-handle root, providing a coinductive proof principle for contextual equivalence.

The formalization accommodates abstract finitely supported abelian-group dimension grades, including free abelian-group and trivial-group instances.

## Algebraic characterization and structural theory

The full abstraction results establish a uniform observational criterion in terms of resource presentations. The extended development studies the algebraic, combinatorial, nominal, and structural properties underlying this criterion.

- **Complete algebraic characterizations.** For well-typed inputs of the same grade over a finite typing context, interface-sharing equivalence is characterized by equality of the sets of input names and equality of the associated name-indexed integer polynomials. Occurrence equivalence admits a sound and complete typed equational theory.
- **Hierarchy of equivalences.** Occurrence-presentation isomorphism is strictly finer than sharing-presentation isomorphism, which is strictly finer than name-polynomial equality. Typed contextual versions have strict separation examples in suitable contexts (in particular with two distinct unit-grade interfaces).
- **Stability under name mobility.** Whole-process extension-stable weak contextual equivalence is preserved by well-typed, potentially non-injective name substitutions, under the formal process-substitution hypotheses.
- **Resource identification and value preservation.** Uniform preservation of computed values under typed resource identification by renaming is characterized by injectivity on essential polynomial resources. Preservation for every choice of representatives is characterized by singleton fibres at essential resources.
- **Renaming and nominal structure.** Renaming actions, exact support, equivariant collapse, and free renaming extensions clarify the relationship between occurrence and sharing. The formalization establishes universal properties for the specified renaming structures and obstructions to equivariant reversal of collapse.
- **Matching and boundary structure.** Finite matching criteria, enumeration, boundary spectra, generating polynomials, and uniform operational completion connect resource demands and available providers with operational behaviour.
- **Compatible resource identification and aliasing.** Compatible resource quotients describe intermediate identifications between occurrence roles and current interfaces. Alias profiles characterize when identification of names yields isomorphic resource presentations.
- **Universal collapse and reflection.** Collapse to a presentation with injective interface assignment has a universal factorization property. Carrier-normalized morphisms, identity and composition laws, naturality, and invertibility criteria establish an arrow-level reflection structure.

Together, these results develop a mathematical framework in which acquisition roles, resource identity, interface identity, and algebraic dependence are distinct but systematically related. Although valid algebraic transformations depend on the chosen resource discipline, their observational criterion is uniform.

## Isabelle/HOL formalization

The distribution contains the typed syntax and operational semantics, resource presentations, finite separation, input and whole-process full abstraction, and the extended algebraic, nominal, combinatorial and structural developments. All 249 registered core theories from Version 2.0.0 are preserved byte-for-byte. The v3 development contains 350 registered theories in 47 project sessions.

Version 3.0.1 is a documentation and metadata revision of Version 3.0.0. All theories, session declarations, session selections and executable verification tools are unchanged. A theorem index provides source-level entry points for independent examination and further research.

## Verification and reproducibility

The author successfully clean-built all 45 default project sessions (348 registered theories) using Isabelle2026 on 15 December 2026. Selected theorem statements and oracle audit records matched the recorded inventories, with zero oracle counts in the selected audits. The two optional diagnostic sessions were not part of that run.

The distribution includes build instructions, source and dependency fingerprints, a theorem index, and verification evidence. Isabelle2026 and a compatible Archive of Formal Proofs installation, including Nominal2 and FinFun, are external dependencies. The precise verification scope and limitations are documented in `VERIFICATION.md`.

## Source organization

| Topic | Source location |
|---|---|
| Typed calculus, finite separation, operational adequacy, and full abstraction | [`Integrated/base/`](Integrated/base/) |
| Algebraic characterizations of sharing and occurrence | [`Integrated/extensions/`](Integrated/extensions/) |
| Dimension and forwarding results | [`EXT1/`](EXT1/) |
| Typed process substitution | [`EXT2/`](EXT2/) |
| Resource transport and finite matching | [`EXT3/`](EXT3/) |
| Essential resources and uniform preservation | [`EXT4/`](EXT4/) |
| Renaming actions, support, collapse, and free extensions | [`EXT5/`](EXT5/) |
| Boundary spectra and completion | [`EXT6/`](EXT6/) |
| Occurrence essentiality and uniform operational completion | [`R6/`](R6/) |
| Equivalence hierarchy, compatible quotients, matching counts, alias profiles, and collapse | [`R11/`](R11/) |
| Carrier-normalized arrows and reflection laws | [`R15/F1/`](R15/F1/) |
| Selected audit interface and optional diagnostics | [`Audit/`](Audit/), [`Freeze/`](Freeze/) |

Historical theory paths and session names are retained to preserve execution-source identity. The [theorem index](THEOREM_INDEX.md) provides exact bindings and locations; the formal theorem statements determine their hypotheses and scope.

## Quick start

Install Isabelle2026 and a compatible AFP installation. For the exact dependency fingerprints, resolver options and log locations see [BUILD.md](BUILD.md).

```sh
bash verify.sh
bash build.sh --plan
export ISABELLE="$HOME/Isabelle2026/bin/isabelle"
export AFP_DIR="$HOME/AFP2026/thys"
bash verify.sh --afp-dir "$AFP_DIR"
bash build.sh --clean
```

The default build selects 45 sessions. `--core` selects the three core sessions; `--with-diagnostics` also selects the two optional diagnostic sessions. See [VERIFICATION.md](VERIFICATION.md) for the scope of the recorded build and evidence.

## Citation and license

Cite the version-specific archived record of the software used. See [CITATION.cff](CITATION.cff) and the [repository](https://github.com/Tigerion-13/Resource-Identity-for-Algebraic-Inputs-under-Name-Mobility). The [v3.0.0 release](https://github.com/Tigerion-13/Resource-Identity-for-Algebraic-Inputs-under-Name-Mobility/releases/tag/v3.0.0) is the archival predecessor; v2.0.0 is archived at [10.5281/zenodo.25027976](https://doi.org/10.5281/zenodo.25027976).

The project source license is [BSD 2-Clause](LICENSE). See [THIRD_PARTY_NOTICE.md](THIRD_PARTY_NOTICE.md) for external dependencies and attribution.
