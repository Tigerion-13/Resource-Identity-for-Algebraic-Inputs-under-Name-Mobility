theory DIM2_Nominal_Checks
  imports DIM2_Labelled_Checks RI_Demand_Challenge
begin

text \<open>Specialization of the actual semantic world and residual layer to the
  singleton grade. All configurations, including quantified configurations,
  have this same grade parameter. No restriction on an ambient larger type is used.\<close>

lemmas dim2_b4b_replay = ri_config_class_eq ri_sem_demand_class_step_rep
  ri_world_action_exists_unique ri_nb_class_step_rep ri_nb_class_step_world_iff
  ri_name_res_class_eq ri_handle_res_class_eq ri_demand_res_class_eq
  ri_sem_discharge_exists_unique ri_sem_provider_exists_unique
  ri_config_graph_rep ri_config_graph_unique ri_public_discharge_exists_unique
  ri_value_discharge_exists_unique ri_promotion_exists_unique
  ri_promotion_world_square_total ri_promotion_extension_square_total
  ri_handle_res_seal_exists_unique ri_name_res_world_exists_unique
  ri_handle_res_world_exists_unique ri_demand_res_world_exists_unique
  ri_supplied_demand_world_square ri_supplied_demand_completion_world
  ri_demand_res_promote_exists_unique ri_name_res_promote_exists_unique
  ri_handle_res_promote_exists_unique ri_weak_bout_res_open_iff
  ri_fresh_receive_exists_unique ri_demand_challenge_exists_unique
  ri_demand_challenge_completion

lemma dim2_empty_config_class:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and dq: "ri_config_rep G H T d Q"
  shows "ri_config_class G H T c P = ri_config_class G H T d Q \<longleftrightarrow>
         ri_config_orbit G H T c P d Q"
  by (rule ri_config_class_eq[OF cp dq])

lemma dim2_empty_world_action:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes iso: "ri_world_iso G H J L f g" and x: "X \<in> ri_config_carrier G H T"
  shows "\<exists>!Y. ri_world_action G H T J L f g X Y"
  by (rule ri_world_action_exists_unique[OF iso x])

lemma dim2_empty_promotion:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and x: "X \<in> ri_config_carrier (G(n := Some K)) H T"
  shows "\<exists>!Y. ri_promotion G H T n h K X Y"
  by (rule ri_promotion_exists_unique[OF nf hf x])

lemma dim2_empty_discharge:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes world: "ri_world_wf G H T" and d: "ri_sem_demand_ok G H T d"
    and pay: "ri_sem_supply_ok G H T d v"
    and x: "X \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
  shows "\<exists>!Y. ri_sem_discharge G H T d v X Y"
  by (rule ri_sem_discharge_exists_unique[OF world d pay x])

lemma dim2_empty_fresh_receive:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes c: "C \<in> ri_name_res_carrier G H T K"
  shows "\<exists>!Y. ri_fresh_receive G H T K C Y"
  by (rule ri_fresh_receive_exists_unique[OF c])

lemma dim2_empty_demand_challenge_completion:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes step: "ri_sem_demand_class_step k G H T X d Y"
    and dis: "ri_sem_discharge G H T d v Y Z"
    and ch: "ri_demand_challenge G H T d v X A"
  shows "ri_sem_tau k G H T A Z"
  by (rule ri_demand_challenge_completion[OF step dis ch])

declare [[show_sorts = true]]
thm dim2_b4b_replay

ML \<open>
  val dim2_b4b_facts = @{thms dim2_b4b_replay dim2_empty_config_class
    dim2_empty_world_action dim2_empty_promotion dim2_empty_discharge
    dim2_empty_fresh_receive dim2_empty_demand_challenge_completion};
  val dim2_b4b_oracles = Thm_Deps.all_oracles dim2_b4b_facts;
  val _ = if null dim2_b4b_oracles then
    writeln ("DIM2 B4b selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b4b_facts))
    else error "DIM2 B4b selected-fact oracle audit failed";
\<close>

end
