# Main theorem correspondence

| Paper result | Theory | Isabelle declaration |
|---|---|---|
| Theorem 1 (finite one-shot separation, presentation form) | [RI_Finite_Test_Separation.thy](RI_Finite_Test_Separation.thy) | `ri_pres_finite_separation` |
| Theorem 1 (input form) | [RI_Finite_Test_Separation.thy](RI_Finite_Test_Separation.thy) | `ri_input_finite_separation` |
| Theorem 1 (typed input form) | [RI_Integer_Test_Payload.thy](RI_Integer_Test_Payload.thy) | `ri_typed_input_finite_separation` |
| Operational adequacy | [RI_One_Shot_Adequacy.thy](RI_One_Shot_Adequacy.thy) | `ri_one_shot_adequacy` |
| Theorem 2 | [RI_Input_Full_Abstraction.thy](RI_Input_Full_Abstraction.thy) | `ri_finite_input_full_abstraction` |
| Theorem 3 (soundness) | [RI_Root_Soundness_Complete.thy](RI_Root_Soundness_Complete.thy) | `ri_root_soundness_complete` |
| Theorem 3 (completeness) | [RI_Root_Full_Abstraction.thy](RI_Root_Full_Abstraction.thy) | `ri_root_completeness_complete` |
| Theorem 3 (full abstraction) | [RI_Root_Full_Abstraction.thy](RI_Root_Full_Abstraction.thy) | `ri_root_full_abstraction` |

## Final completeness construction

Both `ri_pack_candidate_obligations` and `ri_pack_candidate_nwss` are in
`RI_Root_Full_Abstraction.thy`. The latter establishes the NWSS property of the
Pack family without any additional proof contract.

The final theorem relates `ri_ewbc` to `ri_root_nwss` for arbitrary resource
discipline `k`; `ri_root_nwss` is defined in `RI_Root_NWSS.thy` using the
empty handle world and root configuration classes.

This map identifies formal counterparts of the principal paper results.
The declarations themselves are authoritative for their exact hypotheses and conclusions.
