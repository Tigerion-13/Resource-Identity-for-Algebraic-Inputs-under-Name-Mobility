# Verification and reproducibility

## Distribution identity

Version 3.0.1 is a documentation and publication-metadata revision of Version 3.0.0. The mathematical source tree (all 350 registered theories and 58 ROOT/ROOTS files), executable verification tools, session selections, expected audit records and dependency fingerprints are unchanged. All 249 v2.0.0 core theories and their three ROOT files remain byte-identical. The [v3.0.0 release](https://github.com/Tigerion-13/Resource-Identity-for-Algebraic-Inputs-under-Name-Mobility/releases/tag/v3.0.0) retains the original source and complete historical verification archive; the v3.0.1 evidence archive supplies the integrated replay and source-equivalence records for this distribution.

The exact package inventory is `SHA256SUMS`. The 408 theory and session-registration files are bound to their historical execution manifests by `verification/SOURCE_BINDING.tsv`. `verification/CORE_V2_COMPARISON.tsv` records the core comparison; `verification/SESSIONS.tsv` and `verification/THEORIES.tsv` identify the registered scope. The earlier static local-import check covered 493 edges without unresolved local imports. A lexical screen found no line beginning with `sorry`, `oops`, `axiomatization` or `oracle` in the retained theories; lexical screening is not a proof of axiom independence.

## Integrated author replay

On 15 December 2026 the author clean-built the source-bound v3 release candidate using Isabelle2026 (`run.FlWDJIOu`), with two threads, one build job, `parallel_proofs=0`, `quick_and_dirty=false` and `-c`.

| Item | Recorded result |
|---|---|
| Registered project sessions / theories | 47 / 350 |
| Clean-built default sessions / theories observed | 45 / 348 |
| Build / runner exit codes | 0 / 0 |
| Detailed session logs successfully retrieved | 45 |
| Elapsed / CPU time | 479 / 547 seconds |
| Execution-bound source files matching | 408 |
| Listed AFP file fingerprints matching | 29 |
| Optional diagnostic sessions | 2, not replayed |

Both replay manifests match the 441-entry candidate inventory; the before/after checks report the same execution-bound files and dependency fingerprints. The build command explicitly supplies the FinFun and Nominal2 directories. This establishes the recorded dependency paths and listed file bytes, not a full independently authenticated AFP revision or fresh rebuild of prerequisite heaps.

The recorded detailed logs were independently reconciled with the source and audit inventories. Re-execution of the audit comparator on a copy of those logs reproduced the recorded JSON without errors. The IF9C_R16 interface comprises 23 groups and 63 facts; IF10 has its four-factor zero-oracle completion marker. The 461 selected extension audit records have zero oracle counts and their expected printed statement, premise, registration and completion inventories match. The 3,920 warning headers (predominantly duplicate rewrite declarations, with unification-bound and fixed-type-variable warnings among others) remain in the logs; no error headers or failed sessions were found.

The recorded run is an author-run kernel check, not an independent Isabelle rerun by the packager. No new Isabelle build was performed for the v3.0.1 documentation revision. Byte comparison against v3.0.0 and the supplied v3 candidate source archive establishes that the replay applies to the unchanged mathematical sources and executable tools. The original run manifests refer to the historical candidate inventory, not the current package inventory.

## Historical selected audit scope

| Development | Selected records |
|---|---:|
| v2 core | 151 historical selected roots, zero transitive oracles |
| Algebraic characterization | Earlier selected-root records in the v3.0.0 historical archive |
| Resource and boundary extensions (EXT1–EXT6) | 258 roots + 31 aliases + 18 inherited observations |
| Uniform completion (R6) | 18 root facts |
| Structural theory (R11) | 110 facts (97 bindings) |
| Normalized arrows (R15/F1) | 26 facts |

The 461 records in the last four rows have zero oracle counts; they are audit records, not a count of distinct new theorems. The corresponding scoped new-registration counts are 37, 1, 14 and 6, with zero unclassified entries in those scoped inventories. The historical source manifests matched except for one EXT metadata file not used by the build. R6 and R11 registered-statement ledgers were compared to their author logs; R15/F1 records were extracted from its author log. The complete historical run logs, manifests, acceptance records and original v2 evidence archive remain unchanged in the v3.0.0 evidence asset. Historical manifests refer to the larger development tree and must not be used as checksum lists for this distribution.

## Reproduce and inspect

See [BUILD.md](BUILD.md) for commands, environment and log locations. `bash verify.sh` checks the exact distribution inventory and execution-source binding; use `--afp-dir` to check the listed external files. `bash build.sh --plan` lists selected sessions without invoking Isabelle. `bash build.sh --clean` runs the default sessions and checks the selected audit records. [THEOREM_INDEX.md](THEOREM_INDEX.md) identifies principal definitions and theorem bindings.

The v3.0.1 verification evidence ZIP includes the 58 distributed files of the integrated replay, original replay manifests, redaction digest mappings, selected historical statement and oracle ledgers, source fingerprints, a source-equivalence manifest, and a separate package inventory. The historical replay files are retained byte-for-byte relative to the distributed v3.0.0 evidence (including its existing local-path/host redactions). The original full historical evidence remains accessible from the [v3.0.0 release](https://github.com/Tigerion-13/Resource-Identity-for-Algebraic-Inputs-under-Name-Mobility/releases/tag/v3.0.0).

## Foundational and size conventions

HOL types are nonempty; set-valued carriers and finite domains can be empty. The empty dimension basis is represented by the trivial group instance (not an empty HOL type). Dimension theorems are polymorphic over the indicated finitely supported abelian-group grade types, with pure grade instances for trivial nominal action. A fixed grade type determines the world, configuration and relation-family types; greatest NWSS uses a set of relations over those types, not a universe of all sets. Finite resource carriers live within background types; maps are compared on carriers or normalized outside them as required. The nonemptiness of canonical input resource carriers follows from the input syntax. Theorems do not quantify internally over all HOL types or arbitrary large categories.

## Scope and limitations

- The default 45 sessions were clean-built; the two optional diagnostics and all upstream prerequisite heaps were not freshly replayed. The recorded AFP fingerprints cover 29 selected files rather than an entire AFP revision.
- The historical v2 recorded-proof audit retained 142 unresolved automatic type-class dependency/provenance classifications. Scoped zero-oracle and new-registration checks do not establish full transitive axiom independence or conservativity.
- The reflection development establishes the registered carrier-normalized arrow-level results, not a general categorical localization theorem. The process substitution result concerns the stated contextual equivalence and typed process-substitution hypotheses, not arbitrary fixed-handle transport.
- The verification concerns the formal statements in the distributed sources. Correspondence with a separate written presentation requires comparison of its definitions and theorem statements with those sources.
