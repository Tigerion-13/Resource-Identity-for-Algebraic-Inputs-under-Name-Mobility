# Verification scope

## Source reconciliation

The source distribution consists of the registered project theory and ROOT/ROOTS files, with their original paths. `verification/SOURCE_BINDING.tsv` binds all 408 retained source/registration files to the R11 author execution manifest or the R15-F1 execution manifest. `CORE_V2_COMPARISON.tsv` confirms byte identity for 249 core theories and three ROOT files against the v2 publication snapshot. `SESSIONS.tsv` and `THEORIES.tsv` identify exact registration scope. A static check of 493 local theory import edges found no unresolved local import; Isabelle subsequently resolved the session graph in the author clean replay described below. A lexical screen found no line beginning with `sorry`, `oops`, `axiomatization` or `oracle` in the retained theories; this is not a proof of axiom independence.

## Historical author evidence

| Evidence scope | Author run | Selected facts / observations |
|---|---|---:|
| v2 core | prior source-bound records and 10 Dec author build | 151 selected roots; zero transitive oracles |
| RW D3–D5 | eight accepted author-run archives, retained historical records | selected-root scope in acceptance reports |
| EXT1–EXT6 | final.PqCAfJDn | 258 roots + 31 aliases + 18 inherited observations; all zero oracles |
| R6 | r6.5otFHIz6 | 18 root facts; zero oracles |
| R11 | r11.x8KeaLEa | 110 facts (97 bindings); zero oracles |
| R15-F1 | r15-f1.ioLc9lJi | 26 facts; zero oracles |

Counts are by audit record, not distinct new theorems. All 461 EXT/R6/R11/F1 observations have zero oracle counts. New registration counts in these runs are 37, 1, 14, 6 respectively, with zero unclassified entries in the scoped inventories. The source locks and supplied compressed evidence hashes were checked. R6 and R11 registered statement ledgers were compared directly to their author logs. R15-F1 statements, premises and oracle records were extracted directly from its author log. The historical EXT snapshot has one later metadata difference (`Freeze/Final/STATUS.json`); all 1,178 R11 manifest entries match the supplied full tree and all five F1 execution-file hashes match. The discrepancy is not a change to a theory or session declaration.

The evidence ZIP contains historical logs with local path/host redactions and raw-to-distributed digest mappings, original manifests, the public v2 evidence ZIP unchanged, earlier RW acceptance records, and current source/statement inventories. Original author archives remain with the author. The historical manifests cover a larger development tree; do not use them as checksum lists for the trimmed release. `SHA256SUMS` is the release inventory.

## Integrated author replay (15 December 2026)

Run `run.FlWDJIOu` used Isabelle2026, two threads, one build job, `parallel_proofs=0`, `quick_and_dirty=false` and `-c`. All 45 default project sessions and their 348 registered theories were observed in the clean-build log (7 min 59 s elapsed; 9 min 7 s CPU). Both build and runner exited 0; all 45 detailed-log retrievals exited 0. The two optional diagnostic sessions were not selected.

The 58 files of the supplied run archive were reconciled against the exact RC1 distribution: both run manifests equal the 441-entry RC1 package manifest, and the before/after reports show all 408 execution-bound source files and 29 AFP fingerprints matching. The command explicitly supplies the FinFun and Nominal2 directories. This identifies the selected dependency paths and listed files, not an independently authenticated full AFP revision or upstream heap rebuild. No separate resolver trace beyond the command and successful session resolution was supplied.

The archived audit comparator was re-executed on a copy of the actual detailed logs; its output matched the supplied JSON exactly, with no errors. The IF9C_R16 interface has 23 audit groups/63 facts, IF10 has its four-factor zero-oracle completion marker, and the 461 selected EXT/R6/R11/F1 oracle records and their expected printed statement/premise/registration/completion inventories match the accepted records. The 3,920 warning headers in the detailed logs are retained (predominantly duplicate rewrite declarations, with unification-bound and fixed-type-variable warnings among others); no error headers or failed sessions were found. No warnings are silently removed.

The final version changes release documentation, metadata and checksum inventories, not the 408 source files, session selections, executable build/audit tools or expected audit records. The new evidence package preserves the original RC1 manifest and redacted run logs with raw and distributed hashes. `verification/REPLAY_ACCEPTANCE.json` records this independent source/log reconciliation. This is an author-run kernel check, not an independent Isabelle rerun by the assembler.

## Foundational and size conventions

HOL types are nonempty; set-valued carriers and finite domains can be empty. The empty dimension basis is represented by the trivial group instance (not an empty HOL type). Dimension theorems are polymorphic over the indicated finitely supported abelian-group grade types, with pure grade instances for trivial nominal action. A fixed grade type determines the world, configuration and relation-family types; greatest NWSS uses a set of relations over those types, not a universe of all sets. Finite resource carriers live within background types; maps are compared on carriers or normalized outside them as required. The nonemptiness of canonical input resource carriers is a consequence of the current input syntax. Theorems do not purport to quantify internally over all HOL types or arbitrary large categories. R15-F1 concerns concrete carrier-normalized arrows; the complete functor-category localization theorem is not part of this release.

## Limits

- The exact RC1 inputs were author-replayed as documented above. No independent Isabelle execution in the assembly environment or fresh rebuild of all prerequisite heaps is claimed. The final version retains the source and tool bytes of the successful run. The two optional diagnostic sessions remain separately identified, not newly replayed.
- The historical records concern selected builds, often with prerequisite heaps reused. The prior v2 recorded-proof audit retained 142 unresolved automatic type-class dependency/provenance classifications. Scoped zero-oracle and new-registration checks do not establish full transitive axiom independence or conservativity.
- R15-F1 is limited to its registered arrow-level statements. General localization, arbitrary fixed-handle transport, full canonization/PIT/complexity and other deferred results are not asserted.
- The correspondence of every printed definition and proof obligation in Original Draft 5 or any Extended manuscript is a separate mathematical task. The core theorem anchors are listed to support that task; the paper's exact scope is not certified here.
