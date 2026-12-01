# Resource Identity for Algebraic Inputs under Name Mobility

An Isabelle/HOL formalization of the theory developed in
*Resource Identity for Algebraic Inputs under Name Mobility*.

**Author:** Taiga Sagi  
Graduate School of Informatics, Nagoya University, Japan

## Scope

The formalization includes:

- Algebraic inputs and resource presentations
- Occurrence and interface-sharing disciplines
- Finite-test semantics and presentation isomorphism
- Nominal syntax and capture-avoiding substitution
- Non-injective name mobility
- Structural congruence and reduction semantics
- Operational adequacy
- Strong and weak barbed congruences
- Finite input full abstraction

## Main results

| Result | Isabelle theory | Formal statement |
|---|---|---|
| Theorem 1 | [RI_Finite_Test_Separation](RI_Finite_Test_Separation.thy) | `ri_typed_input_finite_separation` |
| Operational adequacy | [RI_One_Shot_Adequacy](RI_One_Shot_Adequacy.thy) | `ri_one_shot_adequacy` |
| Theorem 2 | [RI_Input_Full_Abstraction](RI_Input_Full_Abstraction.thy) | `ri_finite_input_full_abstraction` |

## Current release

Version 1.0.0 contains the machine-checked formalization
through Theorem 2.

Theorem 3 is outside the scope of this release.
Its formalization is ongoing.

## Requirements

- Isabelle2026
- Nominal2, from the Archive of Formal Proofs (AFP),
  compatible with Isabelle2026

## Build

With Isabelle and Nominal2 configured, run the following
command from the repository root:

    isabelle build -v -o threads=2 -o parallel_proofs=0 -D . Resource_Identity

## Verification

All 135 theory files in the Resource_Identity session
were successfully built using Isabelle2026 on
1 December 2026 (JST).

See [verification/build.log](verification/build.log)
for the local build record.

## Citation

See [CITATION.cff](CITATION.cff).

## Development status

This repository will be extended as further results
are formalized and machine-checked.

## License

The formalization is distributed under the
[BSD 2-Clause License](LICENSE).
