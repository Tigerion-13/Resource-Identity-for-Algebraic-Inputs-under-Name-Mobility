theory DIM2_Resource_Checks
  imports DIM2_Functional_Substitution_Checks RI_Presentation_Mobility
    RI_Regression_Typed_Aggregation RI_Regression_Integer_Test_Payload
begin

text \<open>Replay the exact source-level algebraic characterization, typed
  aggregation and mobility. No operational adequacy is claimed in this session.
  The two resource disciplines and integer coefficient algebra are unchanged.\<close>
lemmas dim2_b2_replay = ri_aggregate_occ_adm ri_aggregate_adm
  ri_pres_finite_separation ri_input_finite_separation ri_typed_input_finite_separation
  ri_integer_resource_payload ri_integer_aggregate_eval ri_integer_aggregate_closed
  ri_input_iso_models_iff ri_input_iso_mobility ri_typed_input_iso_mobility
  ri_sharing_zero_retains_resource ri_occurrence_cancel_not_zero
  ri_cancel_one_provider_test ri_equal_card_opposite_polynomial_test
  ri_reindex_cancel_example ri_zero_payload_adm

lemma dim2_empty_aggregate_adm:
  fixes G :: "dim2_empty_grade ri_nctx" and T :: "dim2_empty_grade ri_vctx"
  assumes dim: "ri_input_dim G e D" and pay: "ri_payload_resources G T k e u"
  shows "ri_value_adm T (ri_aggregate k e u) D"
  by (rule ri_aggregate_adm[OF dim pay])

lemma dim2_empty_integer_aggregate:
  fixes G :: "dim2_empty_grade ri_nctx" and T :: "dim2_empty_grade ri_vctx"
    and z :: "ri_role set \<Rightarrow> int"
  assumes dim: "ri_input_dim G e D"
  shows "ri_value_adm T (ri_aggregate k e (\<lambda>r. RI_C (of_int (z r)))) D"
  by (rule ri_aggregate_adm[OF dim], rule ri_integer_resource_payload[OF dim])

lemma dim2_empty_finite_separation:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
    and ea: "ri_input_names e \<subseteq> A" and fa: "ri_input_names f \<subseteq> A"
    and base: "\<forall>a\<in>A. \<exists>E. G a = Some (RIValueKind E)"
    and fin: "finite A" and fg: "finite (dom G)"
  shows "ri_input_iso k e k f \<longleftrightarrow>
    (\<forall>(Os :: ri_role set set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models k f Os subj z c))"
  by (rule ri_typed_input_finite_separation[OF e f ea fa base fin fg])

lemma dim2_empty_presentation_mobility:
  fixes G H :: "dim2_empty_grade ri_nctx"
  assumes de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and typed: "ri_typed_map G H g" and iso: "ri_input_iso k e k f"
  shows "ri_input_dim H (ri_rename g e) D \<and> ri_input_dim H (ri_rename g f) D \<and>
    ri_input_iso k (ri_rename g e) k (ri_rename g f)"
  by (rule ri_typed_input_iso_mobility[OF de df typed iso])

declare [[show_sorts = true]]
thm dim2_b2_replay

ML \<open>
  val dim2_b2_facts = @{thms dim2_b2_replay dim2_empty_aggregate_adm
    dim2_empty_integer_aggregate dim2_empty_finite_separation dim2_empty_presentation_mobility};
  val dim2_b2_oracles = Thm_Deps.all_oracles dim2_b2_facts;
  val _ = if null dim2_b2_oracles then
    writeln ("DIM2 B2 selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b2_facts))
    else error "DIM2 B2 selected-fact oracle audit failed";
\<close>

end
