# Build and inspect

## Environment

- Isabelle2026; historical author runs used two threads, `parallel_proofs=0`, `quick_and_dirty=false`.
- External AFP with the exact 29 listed FinFun and Nominal2 files. Their bytes were independently hashed from the supplied dependency copy; the release contains the fingerprint only. An entire AFP revision identifier is not established.
- Python 3 and Bash, no Python third-party packages required by the new runner.

Use a dedicated Isabelle user environment when practical. A clean build can invalidate existing heaps for sessions with identical names and their descendants. It does not edit the theory sources. In particular, do not register a second development copy of the same sessions alongside the release. Set `AFP_DIR` to the `thys` directory, not its parent.

```sh
export ISABELLE="$HOME/Isabelle2026/bin/isabelle"
export AFP_DIR="$HOME/AFP2026/thys"
bash verify.sh --afp-dir "$AFP_DIR"
bash build.sh --clean
```

The default `AFP_MODE=explicit` passes the two precise AFP directories to Isabelle. If those sessions are already registered and explicit registration would conflict, use `AFP_MODE=registered` **only after checking that the Isabelle resolver uses the exact supplied AFP_DIR files**. The external file hash check alone does not authenticate which registered directories Isabelle resolves. A successful build with a different dependency installation is not a source-locked replay.

The build uses the existing ROOTS hierarchy and adds the unchanged R6, R11 and R15/F1 directories with `-d`, just as in the original author runs. `--core` selects the three core sessions, `--with-diagnostics` selects all 47 sessions, and `--incremental` permits heap reuse (not sufficient for final clean-release acceptance). `THREADS` defaults to 2; the other proof options are fixed. `LOG_DIR` may select an output directory outside the release tree. `--plan` verifies the source package and prints the selected sessions without attempting Isabelle.

The runner saves its command, version, full build log, per-session detailed logs, input and output manifests, exit codes and selected audit comparison report. It checks clean completion of every explicitly selected session. It compares the exact printed audit records of the 14 extension sessions and R6/R11/F1, and checks the existing IF9C_R16 and IF10 oracle markers. Pretty-print differences require review rather than silent acceptance. The runner does not replay the prior optional full recorded-proof graph or axiom-provenance experiments. These remain available as historical v2 evidence.

## jEdit

From the release root, for example with the exact AFP directories and no conflicting session registrations:

```sh
"$ISABELLE" jedit -d "$AFP_DIR/FinFun" -d "$AFP_DIR/Nominal2" \
  -d . -d R6 -d R11 -d R15/F1 -l RI_R11_Resource_Identity \
  R15/F1/RI_R15_F1_Reflection.thy
```

For the core, see the source links in THEOREM_INDEX.md. The default clean build command was successfully executed by the author on 15 December 2026 against the exact RC1 distribution (run.FlWDJIOu); all 45 selected sessions completed and the selected audit records matched. Theory, ROOT/ROOTS and executable build and audit files are unchanged in this prepared final distribution. The jEdit example and optional diagnostic sessions were not replayed in that run. No Isabelle execution took place in the assembly environment. The original verification scripts remain historical materials, not commands for the trimmed source distribution.
