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
- Nominal syntax, capture-avoiding substitution, and non-injective name mobility
- Structural congruence, reduction semantics, and operational adequacy
- Strong and weak barbed congruences and finite input full abstraction
- Labelled transition semantics, handle worlds, and nominal weak supplied bisimilarity (NWSS)
- Root weak labelled full abstraction, including soundness and completeness

## Main results

| Paper result | Isabelle theory | Isabelle declaration |
|---|---|---|
| Theorem 1 (finite one-shot separation; typed form) | [RI_Integer_Test_Payload](RI_Integer_Test_Payload.thy) | `ri_typed_input_finite_separation` |
| Operational adequacy | [RI_One_Shot_Adequacy](RI_One_Shot_Adequacy.thy) | `ri_one_shot_adequacy` |
| Theorem 2 (finite input full abstraction) | [RI_Input_Full_Abstraction](RI_Input_Full_Abstraction.thy) | `ri_finite_input_full_abstraction` |
| Theorem 3 (root weak labelled full abstraction) | [RI_Root_Full_Abstraction](RI_Root_Full_Abstraction.thy) | `ri_root_full_abstraction` |

The final theorem is:

```isabelle
theorem ri_root_full_abstraction:
  fixes G :: "'d::fs ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
```

The resource discipline `k` is arbitrary (`Occurrence` or `Sharing`).
The root NWSS relation uses the empty handle world. The theorem has no
additional Pack or constructor-compatibility assumption.

See [THEOREM_MAP.md](THEOREM_MAP.md) for the main declarations and the
soundness and completeness components.

## Current release

Version 1.1.0 extends version 1.0.0 (which covered Theorems 1 and 2)
through Theorem 3. The complete session contains 560 local Isabelle theories.

## Requirements

- Isabelle2026
- Nominal2 from the Archive of Formal Proofs (AFP), compatible with Isabelle2026
  (with its AFP dependencies registered in Isabelle)

The exact AFP revision used for the recorded build has not been recorded.

## Build

With Isabelle and the compatible AFP installation configured, run from
the repository root:

```bash
isabelle build -v -o threads=2 -o parallel_proofs=0 -D . Resource_Identity
```

The session ROOT sets `quick_and_dirty = false`.
For interactive inspection, open `RI_Root_Full_Abstraction.thy` in Isabelle/jEdit.

To verify the integrity of the 560 local theory files and ROOT:

```bash
sha256sum -c SHA256SUMS
```

## Verification

All 560 local theory files in the `Resource_Identity` session were
successfully built using Isabelle2026 on 3 December 2026 (JST), including
`RI_Root_Full_Abstraction`. See [STATUS.md](STATUS.md) and
[verification/build-v1.1.0.log](verification/build-v1.1.0.log).
The earlier build record, [verification/build.log](verification/build.log),
pertains to version 1.0.0.

The machine-checking claim concerns the formal statements and definitions in
these Isabelle theories; it is not a separate machine verification of the
paper's prose or every paper-to-formalization correspondence.

## Citation

See [CITATION.cff](CITATION.cff). When citing a particular release, use
its archived version-specific identifier when available.

## License

The formalization is distributed under the [BSD 2-Clause License](LICENSE).
