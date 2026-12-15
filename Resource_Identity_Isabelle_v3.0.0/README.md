# Resource Identity for Algebraic Inputs under Name Mobility

**An Isabelle/HOL formalization — v3.0.0**  
Taiga Sagi · Graduate School of Informatics, Nagoya University, Japan

This is the technically accepted v3.0.0 distribution, prepared for publication subject to author confirmation of license coverage and metadata. The author clean-replayed the exact RC1 source and build tools on 15 December 2026; the final distribution preserves all 408 theory and session-registration files and the executable verification tools. It preserves the v2.0.0 core and collects the accepted author developments through R11-Freeze1 and the scoped R15-F1-Freeze1. The mathematical authority is the formal definitions and theorem statements, not the version of an accompanying manuscript.

## Contents

| Layer | Scope |
|---|---|
| Core | DIM2_D_group, IF9C_R16, IF10: typed algebraic inputs, finite separation, operational adequacy, input full abstraction, root weak labelled full abstraction. |
| RW / D3–D5 | Sharing and occurrence equational characterizations and their mathematical prerequisites. |
| EXT1–EXT6 | Typed mobility, resource and preservation results, action/support/bridge, collapse/obstruction/free constructions and boundary results. |
| R6 | Occurrence essentiality and uniform completion. |
| R11 | Hierarchy, compatible quotients, matching/counting, alias profiles and universal collapse. |
| R15-F1 | Carrier-normalized arrows, composition, reflection factorization and invertibility; not the complete categorical localization. |

There are 47 registered project sessions (350 registered theories). The default build explicitly selects 45 sessions; two optional historical diagnostic sessions can also be selected. The default 45 sessions (348 registered theories) were clean-replayed successfully, with the selected audit records matching. The optional two sessions were not part of that replay. All 408 theory and session-registration files are unchanged from the supplied R11 and F1 execution locks. All 249 registered core theories and their three ROOT files are byte-identical to v2.0.0. Historical path names including `Draft` and `RC1` are retained to preserve source identity; their names are not release status labels. The inactive theory copies, deferred investigations and original development scripts are not registered or distributed in this source package. The separate evidence package records the exclusions and the original hashes.

## Reproduce

Install Isabelle2026 and a compatible AFP release. See [BUILD.md](BUILD.md) for the exact commands and 29-file AFP fingerprint. The software does not bundle Isabelle or AFP. To inspect the build inventory without running Isabelle:

```sh
bash verify.sh
bash build.sh --plan
```

To replay the default 45 sessions (set paths for your environment):

```sh
export ISABELLE=/path/to/Isabelle2026/bin/isabelle
export AFP_DIR=/path/to/AFP2026/thys
bash build.sh --clean
```

See [THEOREM_INDEX.md](THEOREM_INDEX.md) for entry points, [VERIFICATION.md](VERIFICATION.md) for evidence and limitations, and [RELEASE_CHECKLIST.md](RELEASE_CHECKLIST.md) for outstanding release acceptance gates.

## Citation

Use the version-specific DOI of the actual archived software release. For the already published v2.0.0, see https://doi.org/10.5281/zenodo.25027976. A version-specific DOI has not yet been assigned to this prepared v3.0.0 distribution. The GitHub repository is https://github.com/Tigerion-13/Resource-Identity-for-Algebraic-Inputs-under-Name-Mobility. No conference acceptance or artifact evaluation is asserted.

## License

The v2 BSD 2-Clause license and attribution are retained. The author must confirm its application to the additional project sources before publication; see [THIRD_PARTY_NOTICE.md](THIRD_PARTY_NOTICE.md).
