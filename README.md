# Resource Identity for Algebraic Inputs under Name Mobility

**Isabelle/HOL Formalization — Version 2.0.0**

Taiga Sagi

## Overview

This repository contains a machine-checked formalization
of resource identity for algebraic inputs under name mobility.

The development establishes:

- Finite separation (Theorem 1).
- Finite-input full abstraction (Theorem 2).
- Whole-process root full abstraction (Theorem 3).
- Abstract abelian dimension algebra.
- Free abelian and trivial-group instances.
- Full-carrier transport between legacy and generalized semantics.

Version 2.0.0 contains 249 theories in three Isabelle sessions.
The mathematical sources were successfully clean-built
by the author using Isabelle2026 on 10 December 2026.

## Documentation

- [Formalization overview](Resource_Identity_Isabelle_v2.0.0/README.md)
- [Build instructions](Resource_Identity_Isabelle_v2.0.0/BUILD.md)
- [Theorem index](Resource_Identity_Isabelle_v2.0.0/THEOREM_INDEX.md)
- [Verification and limitations](Resource_Identity_Isabelle_v2.0.0/VERIFICATION.md)
- [Changelog](Resource_Identity_Isabelle_v2.0.0/CHANGELOG.md)
- [Isabelle theories](Resource_Identity_Isabelle_v2.0.0/theories/)

## Downloads

- [Source distribution](release-assets/Resource_Identity_Isabelle_v2.0.0.zip)
- [Verification evidence](release-assets/Resource_Identity_Isabelle_v2.0.0_Verification_Evidence.zip)
- [SHA-256 checksums](release-assets/RELEASE_SHA256SUMS.txt)

## Quick start

Install Isabelle2026 and a compatible AFP distribution.

    cd Resource_Identity_Isabelle_v2.0.0
    bash verify.sh
    bash build.sh --clean

See the build instructions for Isabelle and AFP configuration.

## Previous versions

Earlier versions remain available through the GitHub Releases
and the corresponding Zenodo archives.

## License

BSD-2-Clause. See LICENSE.

## Scope

This is an independently versioned formal research release.
The verification claims concern the distributed formal statements.
No conference acceptance, independent artifact evaluation,
complete axiom-independence certificate, or complete correspondence
with a separate evolving manuscript is asserted.
