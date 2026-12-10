theory DIM2_D_Distinct_Checks
  imports DIM2_D_Distinct_NWSS
begin

text \<open>The old and new Proc datatypes are distinct. All semantic
  correspondence theorems below use the graph proved total and unique in
  DIM2_D_Distinct_Syntax. No comparison is restricted to reachable worlds.\<close>

lemma dim2_dx_kctx_graph:
  fixes G :: "'i \<Rightarrow> 'b dim2_d_old_kind option"
  shows "rel_fun (=) (rel_option dim2_dx_kind_rel) G (dim2_d_encode_kctx G)"
proof (rule rel_funI)
  fix a b :: 'i
  assume eq: "a = b"
  show "rel_option dim2_dx_kind_rel (G a) (dim2_d_encode_kctx G b)"
    unfolding eq dim2_d_encode_kctx_def dim2_dx_kind_rel_def
    by (cases "G b") simp_all
qed

lemma dim2_dx_vctx_graph:
  fixes T :: "'i \<Rightarrow> 'b dim2_old_dim option"
  shows "rel_fun (=) (rel_option dim2_dx_dim_rel) T (dim2_d_encode_vctx T)"
proof (rule rel_funI)
  fix a b :: 'i
  assume eq: "a = b"
  show "rel_option dim2_dx_dim_rel (T a) (dim2_d_encode_vctx T b)"
    unfolding eq dim2_d_encode_vctx_def dim2_dx_dim_rel_def
    by (cases "T b") simp_all
qed

lemma dim2_dx_dim_graph: "dim2_dx_dim_rel D (dim2_to_grade D)"
  unfolding dim2_dx_dim_rel_def by (rule refl)
lemma dim2_dx_action_graph: "dim2_dx_action_rel l (dim2_dx_encode_action l)"
  unfolding dim2_dx_action_rel_def by (rule refl)

definition dim2_dx_encode_conf :: "'b::fs dim2_dx_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class" where
  "dim2_dx_encode_conf X = (\<lambda>(c,P). (c,dim2_dx_encode P)) ` X"
definition dim2_dx_decode_conf :: "'b::fs dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_dx_conf_class" where
  "dim2_dx_decode_conf X = (\<lambda>(c,P). (c,dim2_dx_decode P)) ` X"

lemma dim2_dx_image_inverse:
  fixes f :: "'a \<Rightarrow> 'b" and g :: "'b \<Rightarrow> 'a"
  assumes inv: "\<And>x. g (f x) = x"
  shows "g ` (f ` X) = X"
proof -
  have eq: "(\<lambda>x. g (f x)) = id"
  proof (rule ext)
    fix x :: 'a
    show "g (f x) = id x" using inv[of x] by (simp only: id_apply)
  qed
  have "g ` (f ` X) = (\<lambda>x. g (f x)) ` X"
    by (simp only: image_image comp_def)
  also have "... = X" unfolding eq by simp
  finally show ?thesis .
qed

lemma dim2_dx_conf_decode_encode [simp]:
  fixes X :: "'b::fs dim2_dx_conf_class"
  shows "dim2_dx_decode_conf (dim2_dx_encode_conf X) = X"
  unfolding dim2_dx_decode_conf_def dim2_dx_encode_conf_def
proof (rule dim2_dx_image_inverse)
  fix p :: "(ri_handle \<Rightarrow> ri_name) \<times> 'b dim2_dx_proc"
  show "(\<lambda>(c,P). (c,dim2_dx_decode P))
    ((\<lambda>(c,P). (c,dim2_dx_encode P)) p) = p"
    by (cases p) simp
qed

lemma dim2_dx_conf_encode_decode [simp]:
  fixes X :: "'b::fs dim2_free_grade ri_conf_class"
  shows "dim2_dx_encode_conf (dim2_dx_decode_conf X) = X"
  unfolding dim2_dx_encode_conf_def dim2_dx_decode_conf_def
proof (rule dim2_dx_image_inverse)
  fix p :: "(ri_handle \<Rightarrow> ri_name) \<times> 'b dim2_free_grade ri_proc"
  show "(\<lambda>(c,P). (c,dim2_dx_encode P))
    ((\<lambda>(c,P). (c,dim2_dx_decode P)) p) = p"
    by (cases p) simp
qed

lemma dim2_dx_image_rel_set:
  fixes R :: "'a \<Rightarrow> 'b \<Rightarrow> bool" and f :: "'a \<Rightarrow> 'b"
  assumes point: "\<And>x. R x (f x)"
  shows "rel_set R X (f ` X)"
  unfolding rel_set_def
proof (rule conjI)
  show "\<forall>x\<in>X. \<exists>y\<in>f ` X. R x y"
  proof (intro ballI)
    fix x :: 'a
    assume x: "x \<in> X"
    show "\<exists>y\<in>f ` X. R x y"
    proof (rule bexI[where x="f x"])
      show "R x (f x)" by (rule point)
      show "f x \<in> f ` X" by (rule imageI[OF x])
    qed
  qed
  show "\<forall>y\<in>f ` X. \<exists>x\<in>X. R x y"
  proof (intro ballI)
    fix y :: 'b
    assume y: "y \<in> f ` X"
    then obtain x where x: "x \<in> X" and yx: "y = f x" by (elim imageE)
    show "\<exists>x\<in>X. R x y"
    proof (rule bexI[where x=x])
      show "R x y" unfolding yx by (rule point)
      show "x \<in> X" by (rule x)
    qed
  qed
qed

lemma dim2_dx_conf_graph:
  fixes X :: "'b::fs dim2_dx_conf_class"
  shows "rel_set (rel_prod (=) dim2_dx_graph) X (dim2_dx_encode_conf X)"
  unfolding dim2_dx_encode_conf_def
proof (rule dim2_dx_image_rel_set)
  fix p :: "(ri_handle \<Rightarrow> ri_name) \<times> 'b dim2_dx_proc"
  show "rel_prod (=) dim2_dx_graph p ((\<lambda>(c,P). (c,dim2_dx_encode P)) p)"
    by (cases p) (simp add: dim2_dx_graph_iff)
qed

lemma dim2_dx_conf_bij:
  "bij (dim2_dx_encode_conf :: 'b::fs dim2_dx_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class)"
  unfolding bij_def inj_on_def surj_def
  by (metis dim2_dx_conf_decode_encode dim2_dx_conf_encode_decode)

lemma dim2_dx_input_dim_iff:
  "dim2_dx_input_dim G e D \<longleftrightarrow>
    ri_input_dim (dim2_d_encode_kctx G) e (dim2_to_grade D)"
proof -
  note step0 = dim2_dx_input_dim_transfer[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step1 = step0[THEN rel_funD, of "e" "e", OF refl]
  note step2 = step1[THEN rel_funD, of "D" "dim2_to_grade D", OF dim2_dx_dim_graph]
  show ?thesis by (rule step2)
qed

lemma dim2_dx_value_adm_iff:
  "dim2_dx_value_adm T v D \<longleftrightarrow>
    ri_value_adm (dim2_d_encode_vctx T) v (dim2_to_grade D)"
proof -
  note step0 = dim2_dx_value_adm_transfer[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step1 = step0[THEN rel_funD, of "v" "v", OF refl]
  note step2 = step1[THEN rel_funD, of "D" "dim2_to_grade D", OF dim2_dx_dim_graph]
  show ?thesis by (rule step2)
qed

lemma dim2_dx_proc_wf_iff:
  "dim2_dx_proc_wf G T P \<longleftrightarrow>
    ri_proc_wf (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P)"
proof -
  note step0 = dim2_dx_proc_wf_transfer[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step1 = step0[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step2 = step1[THEN rel_funD, of "P" "dim2_dx_encode P", OF dim2_dx_encode_graph]
  show ?thesis by (rule step2)
qed

lemma dim2_dx_proc_subst_iff:
  "dim2_dx_proc_subst G T H U g s P Q \<longleftrightarrow>
    ri_proc_subst (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_d_encode_kctx H) (dim2_d_encode_vctx U) g s (dim2_dx_encode P) (dim2_dx_encode Q)"
proof -
  note step0 = dim2_dx_proc_subst_transfer[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step1 = step0[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step2 = step1[THEN rel_funD, of "H" "dim2_d_encode_kctx H", OF dim2_dx_kctx_graph]
  note step3 = step2[THEN rel_funD, of "U" "dim2_d_encode_vctx U", OF dim2_dx_vctx_graph]
  note step4 = step3[THEN rel_funD, of "g" "g", OF refl]
  note step5 = step4[THEN rel_funD, of "s" "s", OF refl]
  note step6 = step5[THEN rel_funD, of "P" "dim2_dx_encode P", OF dim2_dx_encode_graph]
  note step7 = step6[THEN rel_funD, of "Q" "dim2_dx_encode Q", OF dim2_dx_encode_graph]
  show ?thesis by (rule step7)
qed

lemma dim2_dx_sc_iff:
  "dim2_dx_sc G T P Q \<longleftrightarrow>
    ri_sc (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P) (dim2_dx_encode Q)"
proof -
  note step0 = dim2_dx_sc_transfer[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step1 = step0[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step2 = step1[THEN rel_funD, of "P" "dim2_dx_encode P", OF dim2_dx_encode_graph]
  note step3 = step2[THEN rel_funD, of "Q" "dim2_dx_encode Q", OF dim2_dx_encode_graph]
  show ?thesis by (rule step3)
qed

lemma dim2_dx_red_iff:
  "dim2_dx_red k G T P Q \<longleftrightarrow>
    ri_red k (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P) (dim2_dx_encode Q)"
proof -
  note step0 = dim2_dx_red_transfer[THEN rel_funD, of "k" "k", OF refl]
  note step1 = step0[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step2 = step1[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step3 = step2[THEN rel_funD, of "P" "dim2_dx_encode P", OF dim2_dx_encode_graph]
  note step4 = step3[THEN rel_funD, of "Q" "dim2_dx_encode Q", OF dim2_dx_encode_graph]
  show ?thesis by (rule step4)
qed

lemma dim2_dx_lts_iff:
  "dim2_dx_lts k G T P l Q \<longleftrightarrow>
    ri_lts k (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P) (dim2_dx_encode_action l) (dim2_dx_encode Q)"
proof -
  note step0 = dim2_dx_lts_transfer[THEN rel_funD, of "k" "k", OF refl]
  note step1 = step0[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step2 = step1[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step3 = step2[THEN rel_funD, of "P" "dim2_dx_encode P", OF dim2_dx_encode_graph]
  note step4 = step3[THEN rel_funD, of "l" "dim2_dx_encode_action l", OF dim2_dx_action_graph]
  note step5 = step4[THEN rel_funD, of "Q" "dim2_dx_encode Q", OF dim2_dx_encode_graph]
  show ?thesis by (rule step5)
qed

lemma dim2_dx_config_orbit_iff:
  "dim2_dx_config_orbit G H T c P d Q \<longleftrightarrow>
    ri_config_orbit (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) c (dim2_dx_encode P) d (dim2_dx_encode Q)"
proof -
  note step0 = dim2_dx_config_orbit_transfer[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step1 = step0[THEN rel_funD, of "H" "dim2_d_encode_kctx H", OF dim2_dx_kctx_graph]
  note step2 = step1[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step3 = step2[THEN rel_funD, of "c" "c", OF refl]
  note step4 = step3[THEN rel_funD, of "P" "dim2_dx_encode P", OF dim2_dx_encode_graph]
  note step5 = step4[THEN rel_funD, of "d" "d", OF refl]
  note step6 = step5[THEN rel_funD, of "Q" "dim2_dx_encode Q", OF dim2_dx_encode_graph]
  show ?thesis by (rule step6)
qed

lemma dim2_dx_weak_equiv_iff:
  "dim2_dx_weak_equiv k ext_flag G T P Q \<longleftrightarrow>
    ri_weak_equiv k ext_flag (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P) (dim2_dx_encode Q)"
proof -
  note step0 = dim2_dx_weak_equiv_transfer[THEN rel_funD, of "k" "k", OF refl]
  note step1 = step0[THEN rel_funD, of "ext_flag" "ext_flag", OF refl]
  note step2 = step1[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step3 = step2[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step4 = step3[THEN rel_funD, of "P" "dim2_dx_encode P", OF dim2_dx_encode_graph]
  note step5 = step4[THEN rel_funD, of "Q" "dim2_dx_encode Q", OF dim2_dx_encode_graph]
  show ?thesis by (rule step5)
qed

lemma dim2_dx_nwss_equiv_iff:
  "dim2_dx_nwss_equiv k G H T X Y \<longleftrightarrow>
    ri_nwss_equiv k (dim2_d_encode_kctx G) (dim2_d_encode_kctx H) (dim2_d_encode_vctx T) (dim2_dx_encode_conf X) (dim2_dx_encode_conf Y)"
proof -
  note step0 = dim2_dx_nwss_equiv_transfer[THEN rel_funD, of "k" "k", OF refl]
  note step1 = step0[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step2 = step1[THEN rel_funD, of "H" "dim2_d_encode_kctx H", OF dim2_dx_kctx_graph]
  note step3 = step2[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step4 = step3[THEN rel_funD, of "X" "dim2_dx_encode_conf X", OF dim2_dx_conf_graph]
  note step5 = step4[THEN rel_funD, of "Y" "dim2_dx_encode_conf Y", OF dim2_dx_conf_graph]
  show ?thesis by (rule step5)
qed

lemma dim2_dx_root_nwss_iff:
  "dim2_dx_root_nwss k G T P Q \<longleftrightarrow>
    ri_root_nwss k (dim2_d_encode_kctx G) (dim2_d_encode_vctx T) (dim2_dx_encode P) (dim2_dx_encode Q)"
proof -
  note step0 = dim2_dx_root_nwss_transfer[THEN rel_funD, of "k" "k", OF refl]
  note step1 = step0[THEN rel_funD, of "G" "dim2_d_encode_kctx G", OF dim2_dx_kctx_graph]
  note step2 = step1[THEN rel_funD, of "T" "dim2_d_encode_vctx T", OF dim2_dx_vctx_graph]
  note step3 = step2[THEN rel_funD, of "P" "dim2_dx_encode P", OF dim2_dx_encode_graph]
  note step4 = step3[THEN rel_funD, of "Q" "dim2_dx_encode Q", OF dim2_dx_encode_graph]
  show ?thesis by (rule step4)
qed

theorem dim2_dx_legacy_root_full_abstraction:
  fixes G :: "'b::fs dim2_dx_nctx"
  shows "dim2_dx_weak_equiv k True G T P Q \<longleftrightarrow>
    dim2_dx_root_nwss k G T P Q"
  unfolding dim2_dx_weak_equiv_iff dim2_dx_root_nwss_iff
  by (rule ri_root_full_abstraction)

lemmas dim2_dx_final_audit_facts =
  dim2_dx_graph_bi_total
  dim2_dx_graph_bi_unique
  dim2_dx_encode_bij
  dim2_dx_encode_perm
  dim2_dx_encode_supp
  dim2_dx_conf_bij
  dim2_dx_typed_map_transfer
  dim2_dx_input_dim_transfer
  dim2_dx_value_adm_transfer
  dim2_dx_typed_vsubst_transfer
  dim2_dx_value_eq_transfer
  dim2_dx_vatom_wf_transfer
  dim2_dx_vcond_wf_transfer
  dim2_dx_vverdict_transfer
  dim2_dx_nverdict_transfer
  dim2_dx_vcond_eq_transfer
  dim2_dx_proc_names_transfer
  dim2_dx_proc_vars_transfer
  dim2_dx_subst_pair_transfer
  dim2_dx_payload_resources_transfer
  dim2_dx_output_on_transfer
  dim2_dx_value_dim_at_transfer
  dim2_dx_demand_ok_transfer
  dim2_dx_demand_target_transfer
  dim2_dx_demand_assignment_transfer
  dim2_dx_action_names_transfer
  dim2_dx_action_vctx_transfer
  dim2_dx_action_wf_transfer
  dim2_dx_action_move_transfer
  dim2_dx_base_fixes_transfer
  dim2_dx_residual_alpha_transfer
  dim2_dx_residual_class_transfer
  dim2_dx_world_wf_transfer
  dim2_dx_refs_transfer
  dim2_dx_chart_ok_transfer
  dim2_dx_chart_env_transfer
  dim2_dx_chart_refresh_transfer
  dim2_dx_world_iso_transfer
  dim2_dx_iso_realizes_transfer
  dim2_dx_nb_realize_transfer
  dim2_dx_name_res_open_transfer
  dim2_dx_handle_res_open_transfer
  dim2_dx_demand_joint_move_transfer
  dim2_dx_handle_seal_raw_transfer
  dim2_dx_known_challenge_raw_transfer
  dim2_dx_nwss_union_transfer
  dim2_dx_act_plug_transfer
  dim2_dx_action_bn_transfer
  dim2_dx_action_bv_transfer
  dim2_dx_action_nctx_transfer
  dim2_dx_ctx_plug_transfer
  dim2_dx_natom_wf_transfer
  dim2_dx_ncond_wf_transfer
  dim2_dx_ncond_eq_transfer
  dim2_dx_proc_wf_transfer
  dim2_dx_proc_subst_transfer
  dim2_dx_sc_transfer
  dim2_dx_act_wf_transfer
  dim2_dx_ctx_wf_transfer
  dim2_dx_barb_transfer
  dim2_dx_lts_ok_transfer
  dim2_dx_config_rep_transfer
  dim2_dx_config_orbit_transfer
  dim2_dx_config_class_transfer
  dim2_dx_config_carrier_transfer
  dim2_dx_public_extension_transfer
  dim2_dx_world_action_transfer
  dim2_dx_name_res_alpha_transfer
  dim2_dx_name_res_class_transfer
  dim2_dx_name_res_carrier_transfer
  dim2_dx_handle_res_alpha_transfer
  dim2_dx_handle_res_class_transfer
  dim2_dx_config_graph_transfer
  dim2_dx_public_discharge_raw_transfer
  dim2_dx_value_discharge_raw_transfer
  dim2_dx_public_discharge_transfer
  dim2_dx_value_discharge_transfer
  dim2_dx_handle_seal_transfer
  dim2_dx_promotion_transfer
  dim2_dx_known_receive_raw_transfer
  dim2_dx_name_close_at_transfer
  dim2_dx_fresh_receive_transfer
  dim2_dx_nwss_pdis_at_transfer
  dim2_dx_nwss_vdis_at_transfer
  dim2_dx_nwss_mon_at_transfer
  dim2_dx_nwss_world_at_transfer
  dim2_dx_root_class_transfer
  dim2_dx_provider_list_transfer
  dim2_dx_prim_transfer
  dim2_dx_red_transfer
  dim2_dx_weak_barb_transfer
  dim2_dx_weak_family_transfer
  dim2_dx_weak_equiv_transfer
  dim2_dx_ref_kind_transfer
  dim2_dx_sem_demand_ok_transfer
  dim2_dx_ref_dimension_transfer
  dim2_dx_sem_demand_target_transfer
  dim2_dx_nb_ok_transfer
  dim2_dx_nb_target_transfer
  dim2_dx_dres_rep_transfer
  dim2_dx_dres_orbit_transfer
  dim2_dx_demand_res_alpha_transfer
  dim2_dx_demand_res_class_transfer
  dim2_dx_sem_supply_ok_transfer
  dim2_dx_sem_discharge_raw_transfer
  dim2_dx_sem_discharge_transfer
  dim2_dx_known_receive_transfer
  dim2_dx_known_receive_res_transfer
  dim2_dx_known_challenge_transfer
  dim2_dx_fresh_challenge_transfer
  dim2_dx_test_list_transfer
  dim2_dx_demand_providers_transfer
  dim2_dx_lts_transfer
  dim2_dx_lts_class_transfer
  dim2_dx_demand_completion_transfer
  dim2_dx_sem_demand_class_step_transfer
  dim2_dx_bout_class_step_transfer
  dim2_dx_nb_class_step_transfer
  dim2_dx_bout_res_step_transfer
  dim2_dx_nin_res_step_transfer
  dim2_dx_sem_tau_star_transfer
  dim2_dx_sem_weak_out_transfer
  dim2_dx_weak_bout_at_transfer
  dim2_dx_weak_bout_res_transfer
  dim2_dx_demand_challenge_transfer
  dim2_dx_nwss_tau_at_transfer
  dim2_dx_nwss_nin_at_transfer
  dim2_dx_nwss_vin_at_transfer
  dim2_dx_nwss_out_at_transfer
  dim2_dx_nwss_bout_at_transfer
  dim2_dx_nwss_obligations_transfer
  dim2_dx_nwss_transfer
  dim2_dx_nwss_equiv_transfer
  dim2_dx_root_nwss_transfer
  dim2_dx_input_dim_iff
  dim2_dx_value_adm_iff
  dim2_dx_proc_wf_iff
  dim2_dx_proc_subst_iff
  dim2_dx_sc_iff
  dim2_dx_red_iff
  dim2_dx_lts_iff
  dim2_dx_config_orbit_iff
  dim2_dx_weak_equiv_iff
  dim2_dx_nwss_equiv_iff
  dim2_dx_root_nwss_iff
  dim2_dx_legacy_root_full_abstraction

ML \<open>
  val dim2_dx_final_facts = @{thms dim2_dx_final_audit_facts};
  val dim2_dx_final_oracles = Thm_Deps.all_oracles dim2_dx_final_facts;
  val _ = if null dim2_dx_final_oracles then
    writeln ("DIM2 D distinct model transport: zero oracles; facts=" ^
      Int.toString (length dim2_dx_final_facts))
    else error "DIM2 D distinct model transport: oracle audit failed";
\<close>

end
