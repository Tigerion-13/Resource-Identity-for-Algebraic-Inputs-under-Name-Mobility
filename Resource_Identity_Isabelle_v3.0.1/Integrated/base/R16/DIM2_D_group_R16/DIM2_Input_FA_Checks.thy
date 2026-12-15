theory DIM2_Input_FA_Checks
  imports DIM2_Reduction_Checks RI_Input_Full_Abstraction
    RI_Regression_Test_Matching_Recovery RI_Regression_One_Shot_Adequacy
    RI_Regression_Sync_Derivative_Congruence RI_Regression_Marked_Replacement_Family
    RI_Regression_Marked_SC_Transport RI_Regression_Marked_Primitive_Transport
    RI_Regression_Input_Full_Abstraction
begin

text \<open>These specializations quantify over the actual trivial-grade
  process, context and observer types. No restriction of an ambient
  observer universe is used. The general proofs are imported unchanged
  apart from migration of explicit sorts and import paths.\<close>

lemmas dim2_b3b_replay = ri_one_shot_adequacy_forward
  ri_one_shot_adequacy_backward ri_one_shot_adequacy
  ri_one_shot_matched_exposure ri_one_shot_receiver_extract
  ri_matched_suffix_reflects_model ri_fixed_vsync_transport
  ri_fixed_vsync_derivative_cong ri_fixed_vsync_act_same_target
  ri_proc_subst_value_cong ri_marked_subst ri_marked_psubst
  ri_marked_sc_square ri_marked_prim_match ri_marked_sat_red_match
  ri_marked_sat_ctx ri_marked_sat_weaken ri_marked_sat_barb
  ri_marked_sat_weak_family ri_marked_sat_strong_family
  ri_uniform_wbc_test_agreement ri_input_uniform_wbc_iso
  ri_finite_input_full_abstraction

lemma dim2_empty_one_shot_adequacy:
  fixes G :: "dim2_empty_grade ri_nctx" and T :: "dim2_empty_grade ri_vctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
    and fi: "s \<notin> ri_input_names e" and fp: "s \<notin> subj ` Os"
    and dec: "\<forall>j\<in>Os. \<exists>F. G (subj j) = Some (RIValueKind F)"
    and ds: "distinct os" and os: "set os = Os"
  shows "ri_weak_barb k G T (ri_one_shot subj z os e x c s) s \<longleftrightarrow>
    ri_input_models k e Os subj z c"
  by (rule ri_one_shot_adequacy[OF fg ft dim fr suc fi fp dec ds os])

lemma dim2_empty_marked_replacement:
  fixes G :: "dim2_empty_grade ri_nctx" and T :: "dim2_empty_grade ri_vctx"
  assumes m: "ri_marked_sat k G T P Q" and r: "ri_red k G T P P'"
  shows "\<exists>Q'. ri_red k G T Q Q' \<and> ri_marked_sat k G T P' Q'"
  by (rule ri_marked_sat_red_match[OF m r])

lemma dim2_empty_marked_context:
  fixes G H :: "dim2_empty_grade ri_nctx" and T U :: "dim2_empty_grade ri_vctx"
  assumes m: "ri_marked_sat k H U P Q" and c: "ri_ctx_wf G T C H U"
  shows "ri_marked_sat k G T (ri_ctx_plug C P) (ri_ctx_plug C Q)"
  by (rule ri_marked_sat_ctx[OF m c])

lemma dim2_empty_input_fa:
  fixes G :: "dim2_empty_grade ri_nctx"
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

declare [[show_sorts = true]]
thm dim2_b3b_replay

ML \<open>
  val dim2_b3b_facts = @{thms dim2_b3b_replay dim2_empty_one_shot_adequacy
    dim2_empty_marked_replacement dim2_empty_marked_context dim2_empty_input_fa};
  val dim2_b3b_oracles = Thm_Deps.all_oracles dim2_b3b_facts;
  val _ = if null dim2_b3b_oracles then
    writeln ("DIM2 B3b selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b3b_facts))
    else error "DIM2 B3b selected-fact oracle audit failed";
\<close>

end
