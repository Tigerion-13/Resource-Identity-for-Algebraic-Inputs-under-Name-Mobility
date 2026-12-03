# Verification status

- Release: v1.1.0
- Isabelle version: Isabelle2026
- AFP dependency: Nominal2 (exact AFP revision not recorded)
- Session: Resource_Identity
- Number of local theories: 560
- ROOT option: `quick_and_dirty = false`
- Build options: `threads=2`, `parallel_proofs=0`
- Local build: successful
- Build completed: 2026-12-03 10:28:29 JST
- Session build time (as reported by Isabelle): 3 minutes 19 seconds
- Build record: [verification/build-v1.1.0.log](verification/build-v1.1.0.log)
- Source manifest: `SHA256SUMS` (560 theories and ROOT)

The build record is the author's local build output, with the shell prompt,
local hostname and home-directory path removed or normalized for publication.
The 100% completion entries cover all 560 local theories, including the final
full abstraction theory. The release sources and ROOT were checked against
the final integration snapshot using SHA-256.

## Scope

- Theorem 1: machine-checked
- Operational adequacy: machine-checked
- Theorem 2: machine-checked
- Theorem 3 (root soundness and completeness): machine-checked

The final declaration is `ri_root_full_abstraction` in
`RI_Root_Full_Abstraction.thy`. The machine-checking claim concerns the formal
statements in the Isabelle theories. The exact AFP revision and a separate
final theorem oracle/axiom dependency audit are not recorded here.

## Oracle dependency checks

The following theorems were inspected using Isabelle's
`thm_oracles` command:

- `ri_pack_candidate_nwss`
- `ri_root_soundness_complete`
- `ri_root_completeness_complete`
- `ri_root_full_abstraction`

No oracle dependencies were reported.

The diagnostic commands are retained in
`RI_Root_Full_Abstraction.thy` for reproducibility.

The complete session was successfully rebuilt with
these diagnostic commands on 3 December 2026
at 11:24:14 JST.

The historical version 1.0.0 build record remains in `verification/build.log`.
