# Building and reproducing the formalization

## Requirements and dependency identity

- Isabelle2026 (https://isabelle.in.tum.de/), compatible AFP2026 (https://isa-afp.org/), GNU Bash, Python 3 and GNU coreutils (`sha256sum`, `realpath`).
- AFP session Nominal2; its official entry lists FinFun as a dependency (https://isa-afp.org/entries/Nominal2.html; https://isa-afp.org/entries/FinFun.html). Use the complete matching AFP installation, rather than copying the Nominal2 directory alone. The final author-run resolver lists both FinFun and Nominal2, alongside Pure, Tools, HOL, HOL-Library and HOL-Computational_Algebra. AFP source bytes were not provided. The project ROOT additionally declares HOL-Computational_Algebra, and imports include HOL.Real, HOL-Library.Multiset and HOL-Computational_Algebra.Polynomial.
- The author used Ubuntu 24.04, Poly/ML component `polyml-5.9.2-6`, JDK `jdk-25.0.4`, Scala `scala-3.3.8-1`; these component identifiers are author-reported. Isabelle2026 itself is confirmed by the supplied logs. The AFP revision hash is unavailable. The 25-entry [Nominal2 fingerprint](verification/AFP_Nominal2_SHA256SUMS.txt) and the four-entry [FinFun fingerprint](verification/AFP_FinFun_SHA256SUMS.txt) identify the reported files, not the entire AFP distribution.

Download/install Isabelle and matching AFP separately. The AFP [help page](https://isa-afp.org/help/) describes registration; for example `isabelle components -u /path/to/AFP2026/thys` registers the local AFP as a user component. This is optional if passing `AFP_DIR` to the commands below. Avoid simultaneously registering multiple versions of a session.

## Verify and build

From the extracted release root:

```bash
bash verify.sh
export ISABELLE=/path/to/Isabelle2026/bin/isabelle
export AFP_DIR=/path/to/AFP2026/thys
nominal="$PWD/verification/AFP_Nominal2_SHA256SUMS.txt"
finfun="$PWD/verification/AFP_FinFun_SHA256SUMS.txt"
(cd "$AFP_DIR" && sha256sum -c "$nominal" && sha256sum -c "$finfun")
bash build.sh --clean
```

The unchanged build runner checks Nominal2 when `AFP_DIR` is explicitly provided; the FinFun check above is an additional manual step. If AFP is already registered, `AFP_DIR` can be omitted; the script tries the Isabelle `AFP` setting, and otherwise warns that the fingerprint must be checked manually. This latter route is not sufficient to certify exact dependency identity without manual verification. A checksum mismatch is a reason to inspect the dependency source, not to change the recorded fingerprint. No AFP commit hash is inferred from the manifest. The supplied FinFun manifest and final session resolver report are now recorded. Verify both fingerprints on the reproduction machine.

The clean command invokes `isabelle build -v -c` with the three unchanged ROOT directories and all three selected sessions; the project sessions are cleaned and rebuilt. Parent heaps may be reused if valid. Use a dedicated Isabelle user environment if you need to preserve existing heap caches or avoid conflicting session names; `-c` can invalidate existing heaps of these sessions and descendants. The script does not remove source files, edit settings, or install components. To rebuild incrementally use `bash build.sh --incremental`. Set `THREADS` to a positive integer to override the default of two; `parallel_proofs=0` and `quick_and_dirty=false` are always passed. The default is a stability choice, not a mathematical requirement. Historical Poly/ML crashes on the author machine were avoided with two threads. The runner preserves stdout/stderr in a fresh directory outside this package (`LOG_DIR` can select its parent), checks the input and post-build manifest, and propagates failure.

The normal historical recorded-run project session times were approximately 3m47s, 7s, 4s; the axiom-recording run took 34m33s, 19s, 16s respectively, excluding HOL, Nominal2 and the Draft audit. These are observations on the author's machine, not a guaranteed time or resource specification. Peak RAM was not measured in the supplied logs. Plan for significantly greater time, memory and disk space if recording full proof terms.

## Inspect in jEdit

```bash
"$ISABELLE" jedit -d "$AFP_DIR" \
  -d theories/DIM2_D_group -d theories/IF9C_R16 -d theories/IF10 \
  -l IF9C_R16 theories/IF10/RI_IF10_Factors.thy
```

For R16’s main theorem, use the same directory arguments with `-l Nominal2 theories/DIM2_D_group/RI_Root_Full_Abstraction.thy`; for the R5 interface, use `-l DIM2_D_group theories/IF9C_R16/RI_IF9C_R16_Paper_Interface.thy`. With AFP registered, omit the AFP `-d` if necessary. Use the theorem index for paths and `thm` queries in the session context. The main theory files are unchanged; do not edit them while verifying a release. The optional diagnostics can be run as described in [VERIFICATION.md](VERIFICATION.md).

## Final release check

A completed build of the old development directories is not a test of this extracted ZIP. Record the ZIP SHA-256, source verification, Isabelle version, AFP fingerprint, build log and the shell exit status for a clean build of the extracted package. Check the three session completion lines and absence of unfinished sessions. Retain that record separately; editing this distribution invalidates its manifest. The author-run clean build of the RELEASE1 candidate passed on 10 December 2026; the documentation-only repack preserves all build inputs and the runner. The assembler independently checked the saved logs and distribution hashes, not Isabelle itself; jEdit commands have not been runtime-tested. A new clean build of the repacked archive is optional additional reproduction evidence, not a previously performed run.
