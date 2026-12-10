theory DIM2_Free_Grade_Checks
  imports DIM2_Free_Group DIM2_Root_Completeness_Checks
begin

text \<open>These instances use the entire original finite-exponent carrier
  as the grade type. In particular the observers are not restricted to a
  selected subgroup of a larger grade type.\<close>

lemma dim2_free_input_fa:
  fixes G :: "'b dim2_free_grade ri_nctx"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
  shows "ri_input_ewbc k G e f D \<longleftrightarrow> ri_input_iso k e k f"
    and "ri_input_iso k e k f \<longleftrightarrow> ri_input_sbc k G e f D"
    and "ri_input_sbc k G e f D \<longleftrightarrow> ri_input_wbc k G e f D"
proof -
  show "ri_input_ewbc k G e f D \<longleftrightarrow> ri_input_iso k e k f"
    by (rule ri_finite_input_full_abstraction(1)[OF fg de df])
  show "ri_input_iso k e k f \<longleftrightarrow> ri_input_sbc k G e f D"
    by (rule ri_finite_input_full_abstraction(2)[OF fg de df])
  show "ri_input_sbc k G e f D \<longleftrightarrow> ri_input_wbc k G e f D"
    by (rule ri_finite_input_full_abstraction(3)[OF fg de df])
qed

lemma dim2_free_root_fa:
  fixes G :: "'b dim2_free_grade ri_nctx"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
  by (rule ri_root_full_abstraction)

lemma ri_dim_cancellation_example:
  "ri_dim_mul (dim2_to_grade (dim2_old_dim_base a))
    (ri_dim_mul (dim2_to_grade (dim2_old_dim_base b)) (ri_dim_inv (dim2_to_grade (dim2_old_dim_base a))))
    = dim2_to_grade (dim2_old_dim_base b)"
  by (rule ri_dim_eqI) (simp add: algebra_simps)

lemma dim2_free_typed_separation:
  fixes G :: "'b dim2_free_grade ri_nctx"
  assumes e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
    and ea: "ri_input_names e \<subseteq> A" and fa: "ri_input_names f \<subseteq> A"
    and base: "\<forall>a\<in>A. \<exists>E. G a = Some (RIValueKind E)" and fin: "finite A" and fg: "finite (dom G)"
  shows "ri_input_iso k e k f \<longleftrightarrow>
    (\<forall>(Os :: ri_role set set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models k f Os subj z c))"
  by (rule ri_typed_input_finite_separation[OF e f ea fa base fin fg])

ML \<open>
  val dim2_c_facts = @{thms ri_raw_dim_cong_iff ri_raw_dim_eval_surj
    ri_dim_class_eval_bij dim2_old_carrier_range dim2_extend_zero
    dim2_extend_base dim2_extend_add dim2_extend_neg dim2_free_extension_unique_on
    dim2_to_grade_bij dim2_to_grade_one dim2_to_grade_mul dim2_to_grade_inv
    dim2_free_generator_inj dim2_raw_new_cong_iff dim2_restricted_grade_bij
    dim2_restricted_raw_range dim2_empty_carrier_iso dim2_free_typed_separation
    dim2_free_input_fa dim2_free_root_fa ri_dim_cancellation_example};
  val dim2_c_oracles = Thm_Deps.all_oracles dim2_c_facts;
  val _ = if null dim2_c_oracles then
    writeln ("DIM2 C selected-fact oracle audit: 0 oracles; facts=" ^ Int.toString (length dim2_c_facts))
    else error "DIM2 C selected-fact oracle audit failed";
\<close>
end
