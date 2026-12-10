theory DIM2_D_Distinct_NWSS
  imports DIM2_D_Distinct_Operational
begin

text \<open>Legacy source Nominal_Semantics/RI_Semantic_Demand_Orbit.thy: ri_sem_demand_class_step.\<close>
definition dim2_dx_sem_demand_class_step :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> ri_sem_demand \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_sem_demand_class_step k G H T X d Y \<longleftrightarrow>
    dim2_dx_sem_demand_ok G H T d \<and>
    (\<exists>c P Q. dim2_dx_config_rep G H T c P \<and> X = dim2_dx_config_class G H T c P \<and>
      dim2_dx_lts k (dim2_dx_chart_env G H c) T P (DXADemand (ri_realize_demand c d)) Q \<and>
      Y = dim2_dx_config_class G H (dim2_dx_sem_demand_target G H T d) c Q)"

lemma dim2_dx_sem_demand_class_step_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_sem_demand_class_step ri_sem_demand_class_step"
  unfolding dim2_dx_sem_demand_class_step_def ri_sem_demand_class_step_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Handle_Restriction.thy: ri_bout_class_step.\<close>
definition dim2_dx_bout_class_step :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow>
    'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow>
    ri_handle \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_bout_class_step k G H T X u K h Y \<longleftrightarrow>
    u \<in> dim2_dx_refs G H \<and> h \<notin> dom H \<and>
    (\<exists>c P m Q. dim2_dx_config_rep G H T c P \<and> X = dim2_dx_config_class G H T c P \<and>
      dim2_dx_lts k (dim2_dx_chart_env G H c) T P (DXABOut (ri_realize_ref c u) m K) Q \<and>
      Y = dim2_dx_config_class G (H(h := Some K)) T (c(h := m)) Q)"

lemma dim2_dx_bout_class_step_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))))) dim2_dx_bout_class_step ri_bout_class_step"
  unfolding dim2_dx_bout_class_step_def ri_bout_class_step_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Residual_Coordinates.thy: ri_nb_class_step.\<close>
definition dim2_dx_nb_class_step :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    (ri_chart \<times> 'b dim2_dx_proc) set \<Rightarrow> ri_sem_nb \<Rightarrow> (ri_chart \<times> 'b dim2_dx_proc) set \<Rightarrow> bool" where
  "dim2_dx_nb_class_step k G H T X l Y \<longleftrightarrow> dim2_dx_nb_ok G H T l \<and>
    (\<exists>c P Q. dim2_dx_config_rep G H T c P \<and> X = dim2_dx_config_class G H T c P \<and>
      dim2_dx_lts k (dim2_dx_chart_env G H c) T P (dim2_dx_nb_realize c l) Q \<and>
      Y = dim2_dx_config_class G H (dim2_dx_nb_target G H T l) c Q)"

lemma dim2_dx_nb_class_step_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_nb_class_step ri_nb_class_step"
  unfolding dim2_dx_nb_class_step_def ri_nb_class_step_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Alpha_Discharge.thy: ri_bout_res_step.\<close>
definition dim2_dx_bout_res_step :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    'b dim2_dx_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_handle_res_class_type \<Rightarrow> bool" where
  "dim2_dx_bout_res_step k G H T X u K C \<longleftrightarrow>
    (\<exists>a Y. dim2_dx_bout_class_step k G H T X u K a Y \<and> C = dim2_dx_handle_res_class G H T K a Y)"

lemma dim2_dx_bout_res_step_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph)))) (=))))))))) dim2_dx_bout_res_step ri_bout_res_step"
  unfolding dim2_dx_bout_res_step_def ri_bout_res_step_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Alpha_Discharge.thy: ri_nin_res_step.\<close>
definition dim2_dx_nin_res_step :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    'b dim2_dx_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_name_res_class_type \<Rightarrow> bool" where
  "dim2_dx_nin_res_step k G H T X u K C \<longleftrightarrow> u \<in> dim2_dx_refs G H \<and>
    (\<exists>c P m Q. dim2_dx_config_rep G H T c P \<and> X = dim2_dx_config_class G H T c P \<and>
      dim2_dx_lts k (dim2_dx_chart_env G H c) T P (DXANIn (ri_realize_ref c u) m K) Q \<and>
      C = dim2_dx_name_res_class G H T K m (dim2_dx_config_class (G(m := Some K)) H T c Q))"

lemma dim2_dx_nin_res_step_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph)))) (=))))))))) dim2_dx_nin_res_step ri_nin_res_step"
  unfolding dim2_dx_nin_res_step_def ri_nin_res_step_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Weak_BOut.thy: ri_sem_tau.\<close>
abbreviation dim2_dx_sem_tau where
  "dim2_dx_sem_tau k G H T \<equiv> (\<lambda>X Y. dim2_dx_nb_class_step k G H T X RISNTau Y)"


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Weak_BOut.thy: ri_sem_tau_star.\<close>
definition dim2_dx_sem_tau_star :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_sem_tau_star k G H T X Y \<longleftrightarrow> X \<in> dim2_dx_config_carrier G H T \<and> rtranclp (dim2_dx_sem_tau k G H T) X Y"

lemma dim2_dx_sem_tau_star_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) dim2_dx_sem_tau_star ri_sem_tau_star"
  unfolding dim2_dx_sem_tau_star_def ri_sem_tau_star_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Weak_BOut.thy: ri_sem_weak_out.\<close>
definition dim2_dx_sem_weak_out :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> ri_sem_nb \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_sem_weak_out k G H T X l Y \<longleftrightarrow> ri_sem_output_label l \<and>
    (\<exists>A B. dim2_dx_sem_tau_star k G H T X A \<and> dim2_dx_nb_class_step k G H T A l B \<and> dim2_dx_sem_tau_star k G H T B Y)"

lemma dim2_dx_sem_weak_out_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_sem_weak_out ri_sem_weak_out"
  unfolding dim2_dx_sem_weak_out_def ri_sem_weak_out_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Weak_BOut.thy: ri_weak_bout_at.\<close>
definition dim2_dx_weak_bout_at :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    'b dim2_dx_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> ri_handle \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_weak_bout_at k G H T X u K a Y \<longleftrightarrow>
    (\<exists>A B. dim2_dx_sem_tau_star k G H T X A \<and> dim2_dx_bout_class_step k G H T A u K a B \<and>
      dim2_dx_sem_tau_star k G (H(a := Some K)) T B Y)"

lemma dim2_dx_weak_bout_at_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))))) dim2_dx_weak_bout_at ri_weak_bout_at"
  unfolding dim2_dx_weak_bout_at_def ri_weak_bout_at_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Semantic_Weak_BOut.thy: ri_weak_bout_res.\<close>
definition dim2_dx_weak_bout_res :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
    'b dim2_dx_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'b dim2_d_old_kind \<Rightarrow> 'b dim2_dx_handle_res_class_type \<Rightarrow> bool" where
  "dim2_dx_weak_bout_res k G H T X u K C \<longleftrightarrow>
    (\<exists>a Y. dim2_dx_weak_bout_at k G H T X u K a Y \<and> C = dim2_dx_handle_res_class G H T K a Y)"

lemma dim2_dx_weak_bout_res_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (=) (rel_fun dim2_dx_kind_rel (rel_fun (rel_set (rel_prod (=) (rel_set (rel_prod (=) dim2_dx_graph)))) (=))))))))) dim2_dx_weak_bout_res ri_weak_bout_res"
  unfolding dim2_dx_weak_bout_res_def ri_weak_bout_res_def by transfer_prover


text \<open>Legacy source Nominal_Semantics/RI_Demand_Challenge.thy: ri_demand_challenge.\<close>
definition dim2_dx_demand_challenge :: "'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow>
  ri_sem_demand \<Rightarrow> ri_supply \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_demand_challenge G H T d v X Y \<longleftrightarrow>
    dim2_dx_sem_demand_ok G H T d \<and> dim2_dx_sem_supply_ok G H T d v \<and>
    (\<exists>c P zs. dim2_dx_config_rep G H T c P \<and> X = dim2_dx_config_class G H T c P \<and>
      distinct zs \<and> set zs = dom d \<and>
      Y = dim2_dx_config_class G H T c (DXPar (dim2_dx_demand_providers (ri_realize_demand c d) v zs) P))"

lemma dim2_dx_demand_challenge_transfer [transfer_rule]:
  "(rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (=) (rel_fun (=) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_demand_challenge ri_demand_challenge"
  unfolding dim2_dx_demand_challenge_def ri_demand_challenge_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_tau_at.\<close>
definition dim2_dx_nwss_tau_at :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_tau_at k R G H T X Y \<longleftrightarrow>
    (\<forall>A. dim2_dx_sem_tau k G H T X A \<longrightarrow>
      (\<exists>B. dim2_dx_sem_tau_star k G H T Y B \<and> R G H T A B))"

lemma dim2_dx_nwss_tau_at_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_nwss_tau_at ri_nwss_tau_at"
  unfolding dim2_dx_nwss_tau_at_def ri_nwss_tau_at_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_nin_at.\<close>
definition dim2_dx_nwss_nin_at :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_nin_at k R G H T X Y \<longleftrightarrow>
    (\<forall>u K C. dim2_dx_nin_res_step k G H T X u K C \<longrightarrow>
      (\<forall>w. dim2_dx_ref_kind G H w = Some K \<longrightarrow>
        (\<exists>A B Z. dim2_dx_known_receive_res G H T K w C A \<and>
          dim2_dx_known_challenge G H T u w K Y B \<and> dim2_dx_sem_tau_star k G H T B Z \<and> R G H T A Z)) \<and>
      (\<forall>d. d \<notin> dom G \<longrightarrow>
        (\<exists>A B Z. dim2_dx_fresh_receive G H T K C A \<and>
          dim2_dx_fresh_challenge G H T u d K Y B \<and> dim2_dx_sem_tau_star k G H T B Z \<and> R G H T A Z)))"

lemma dim2_dx_nwss_nin_at_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_nwss_nin_at ri_nwss_nin_at"
  unfolding dim2_dx_nwss_nin_at_def ri_nwss_nin_at_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_vin_at.\<close>
definition dim2_dx_nwss_vin_at :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_vin_at k R G H T X Y \<longleftrightarrow>
    (\<forall>d A. dim2_dx_sem_demand_class_step k G H T X d A \<longrightarrow>
      (\<forall>v. dim2_dx_sem_supply_ok G H T d v \<longrightarrow>
        (\<exists>B C Z. dim2_dx_sem_discharge G H T d v A B \<and>
          dim2_dx_demand_challenge G H T d v Y C \<and> dim2_dx_sem_tau_star k G H T C Z \<and> R G H T B Z)))"

lemma dim2_dx_nwss_vin_at_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_nwss_vin_at ri_nwss_vin_at"
  unfolding dim2_dx_nwss_vin_at_def ri_nwss_vin_at_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_out_at.\<close>
definition dim2_dx_nwss_out_at :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_out_at k R G H T X Y \<longleftrightarrow>
    (\<forall>l A. ri_sem_output_label l \<longrightarrow> dim2_dx_nb_class_step k G H T X l A \<longrightarrow>
      (\<exists>B. dim2_dx_sem_weak_out k G H T Y l B \<and> R G H T A B))"

lemma dim2_dx_nwss_out_at_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_nwss_out_at ri_nwss_out_at"
  unfolding dim2_dx_nwss_out_at_def ri_nwss_out_at_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_bout_at.\<close>
definition dim2_dx_nwss_bout_at :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_bout_at k R G H T X Y \<longleftrightarrow>
    (\<forall>u K C. dim2_dx_bout_res_step k G H T X u K C \<longrightarrow>
      (\<forall>a. a \<notin> dom H \<longrightarrow>
        (\<exists>D A B. dim2_dx_weak_bout_res k G H T Y u K D \<and>
          dim2_dx_handle_res_open G H T K C a A \<and> dim2_dx_handle_res_open G H T K D a B \<and>
          R G (H(a := Some K)) T A B)))"

lemma dim2_dx_nwss_bout_at_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_nwss_bout_at ri_nwss_bout_at"
  unfolding dim2_dx_nwss_bout_at_def ri_nwss_bout_at_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Clauses.thy: ri_nwss_obligations.\<close>
definition dim2_dx_nwss_obligations :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_dx_nctx \<Rightarrow> 'b dim2_dx_hctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> 'b dim2_dx_conf_class \<Rightarrow> bool" where
  "dim2_dx_nwss_obligations k R G H T X Y \<longleftrightarrow>
    dim2_dx_nwss_tau_at k R G H T X Y \<and>
    dim2_dx_nwss_nin_at k R G H T X Y \<and>
    dim2_dx_nwss_vin_at k R G H T X Y \<and>
    dim2_dx_nwss_out_at k R G H T X Y \<and>
    dim2_dx_nwss_bout_at k R G H T X Y \<and>
    dim2_dx_nwss_pdis_at R G H T X Y \<and>
    dim2_dx_nwss_vdis_at R G H T X Y \<and>
    dim2_dx_nwss_mon_at R G H T X Y \<and>
    dim2_dx_nwss_world_at R G H T X Y"

lemma dim2_dx_nwss_obligations_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) (dim2_dx_graph :: 'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool))) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))))) dim2_dx_nwss_obligations ri_nwss_obligations"
proof (rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI, rule rel_funI)
  fix k k' :: ri_discipline
    and R :: "'b::fs dim2_dx_nwss_family" and S :: "'b dim2_free_grade ri_nwss_family"
    and G :: "'b dim2_dx_nctx" and G' :: "'b dim2_free_grade ri_nctx"
    and H :: "'b dim2_dx_hctx" and H' :: "'b dim2_free_grade ri_hctx"
    and T :: "'b dim2_dx_vctx" and T' :: "'b dim2_free_grade ri_vctx"
    and X Y :: "'b dim2_dx_conf_class" and X' Y' :: "'b dim2_free_grade ri_conf_class"
  assume kk: "k = k'"
    and rs: "dim2_dx_nwss_family_rel R S"
    and gg: "rel_fun (=) (rel_option dim2_dx_kind_rel) G G'"
    and hh: "rel_fun (=) (rel_option dim2_dx_kind_rel) H H'"
    and tt: "rel_fun (=) (rel_option dim2_dx_dim_rel) T T'"
    and xx: "rel_set (rel_prod (=) dim2_dx_graph) X X'"
    and yy: "rel_set (rel_prod (=) dim2_dx_graph) Y Y'"
  note tau_0 = dim2_dx_nwss_tau_at_transfer[THEN rel_funD, of "k" "k'", OF kk]
  note tau_1 = tau_0[THEN rel_funD, of "R" "S", OF rs]
  note tau_2 = tau_1[THEN rel_funD, of "G" "G'", OF gg]
  note tau_3 = tau_2[THEN rel_funD, of "H" "H'", OF hh]
  note tau_4 = tau_3[THEN rel_funD, of "T" "T'", OF tt]
  note tau_5 = tau_4[THEN rel_funD, of "X" "X'", OF xx]
  note tau_6 = tau_5[THEN rel_funD, of "Y" "Y'", OF yy]
  have tau_eq: "dim2_dx_nwss_tau_at k R G H T X Y =
    ri_nwss_tau_at k' S G' H' T' X' Y'"
    by (rule tau_6)

  note nin_0 = dim2_dx_nwss_nin_at_transfer[THEN rel_funD, of "k" "k'", OF kk]
  note nin_1 = nin_0[THEN rel_funD, of "R" "S", OF rs]
  note nin_2 = nin_1[THEN rel_funD, of "G" "G'", OF gg]
  note nin_3 = nin_2[THEN rel_funD, of "H" "H'", OF hh]
  note nin_4 = nin_3[THEN rel_funD, of "T" "T'", OF tt]
  note nin_5 = nin_4[THEN rel_funD, of "X" "X'", OF xx]
  note nin_6 = nin_5[THEN rel_funD, of "Y" "Y'", OF yy]
  have nin_eq: "dim2_dx_nwss_nin_at k R G H T X Y =
    ri_nwss_nin_at k' S G' H' T' X' Y'"
    by (rule nin_6)

  note vin_0 = dim2_dx_nwss_vin_at_transfer[THEN rel_funD, of "k" "k'", OF kk]
  note vin_1 = vin_0[THEN rel_funD, of "R" "S", OF rs]
  note vin_2 = vin_1[THEN rel_funD, of "G" "G'", OF gg]
  note vin_3 = vin_2[THEN rel_funD, of "H" "H'", OF hh]
  note vin_4 = vin_3[THEN rel_funD, of "T" "T'", OF tt]
  note vin_5 = vin_4[THEN rel_funD, of "X" "X'", OF xx]
  note vin_6 = vin_5[THEN rel_funD, of "Y" "Y'", OF yy]
  have vin_eq: "dim2_dx_nwss_vin_at k R G H T X Y =
    ri_nwss_vin_at k' S G' H' T' X' Y'"
    by (rule vin_6)

  note out_0 = dim2_dx_nwss_out_at_transfer[THEN rel_funD, of "k" "k'", OF kk]
  note out_1 = out_0[THEN rel_funD, of "R" "S", OF rs]
  note out_2 = out_1[THEN rel_funD, of "G" "G'", OF gg]
  note out_3 = out_2[THEN rel_funD, of "H" "H'", OF hh]
  note out_4 = out_3[THEN rel_funD, of "T" "T'", OF tt]
  note out_5 = out_4[THEN rel_funD, of "X" "X'", OF xx]
  note out_6 = out_5[THEN rel_funD, of "Y" "Y'", OF yy]
  have out_eq: "dim2_dx_nwss_out_at k R G H T X Y =
    ri_nwss_out_at k' S G' H' T' X' Y'"
    by (rule out_6)

  note bout_0 = dim2_dx_nwss_bout_at_transfer[THEN rel_funD, of "k" "k'", OF kk]
  note bout_1 = bout_0[THEN rel_funD, of "R" "S", OF rs]
  note bout_2 = bout_1[THEN rel_funD, of "G" "G'", OF gg]
  note bout_3 = bout_2[THEN rel_funD, of "H" "H'", OF hh]
  note bout_4 = bout_3[THEN rel_funD, of "T" "T'", OF tt]
  note bout_5 = bout_4[THEN rel_funD, of "X" "X'", OF xx]
  note bout_6 = bout_5[THEN rel_funD, of "Y" "Y'", OF yy]
  have bout_eq: "dim2_dx_nwss_bout_at k R G H T X Y =
    ri_nwss_bout_at k' S G' H' T' X' Y'"
    by (rule bout_6)

  note pdis_0 = dim2_dx_nwss_pdis_at_transfer[THEN rel_funD, of "R" "S", OF rs]
  note pdis_1 = pdis_0[THEN rel_funD, of "G" "G'", OF gg]
  note pdis_2 = pdis_1[THEN rel_funD, of "H" "H'", OF hh]
  note pdis_3 = pdis_2[THEN rel_funD, of "T" "T'", OF tt]
  note pdis_4 = pdis_3[THEN rel_funD, of "X" "X'", OF xx]
  note pdis_5 = pdis_4[THEN rel_funD, of "Y" "Y'", OF yy]
  have pdis_eq: "dim2_dx_nwss_pdis_at R G H T X Y =
    ri_nwss_pdis_at S G' H' T' X' Y'"
    by (rule pdis_5)

  note vdis_0 = dim2_dx_nwss_vdis_at_transfer[THEN rel_funD, of "R" "S", OF rs]
  note vdis_1 = vdis_0[THEN rel_funD, of "G" "G'", OF gg]
  note vdis_2 = vdis_1[THEN rel_funD, of "H" "H'", OF hh]
  note vdis_3 = vdis_2[THEN rel_funD, of "T" "T'", OF tt]
  note vdis_4 = vdis_3[THEN rel_funD, of "X" "X'", OF xx]
  note vdis_5 = vdis_4[THEN rel_funD, of "Y" "Y'", OF yy]
  have vdis_eq: "dim2_dx_nwss_vdis_at R G H T X Y =
    ri_nwss_vdis_at S G' H' T' X' Y'"
    by (rule vdis_5)

  note mon_0 = dim2_dx_nwss_mon_at_transfer[THEN rel_funD, of "R" "S", OF rs]
  note mon_1 = mon_0[THEN rel_funD, of "G" "G'", OF gg]
  note mon_2 = mon_1[THEN rel_funD, of "H" "H'", OF hh]
  note mon_3 = mon_2[THEN rel_funD, of "T" "T'", OF tt]
  note mon_4 = mon_3[THEN rel_funD, of "X" "X'", OF xx]
  note mon_5 = mon_4[THEN rel_funD, of "Y" "Y'", OF yy]
  have mon_eq: "dim2_dx_nwss_mon_at R G H T X Y =
    ri_nwss_mon_at S G' H' T' X' Y'"
    by (rule mon_5)

  note world_0 = dim2_dx_nwss_world_at_transfer[THEN rel_funD, of "R" "S", OF rs]
  note world_1 = world_0[THEN rel_funD, of "G" "G'", OF gg]
  note world_2 = world_1[THEN rel_funD, of "H" "H'", OF hh]
  note world_3 = world_2[THEN rel_funD, of "T" "T'", OF tt]
  note world_4 = world_3[THEN rel_funD, of "X" "X'", OF xx]
  note world_5 = world_4[THEN rel_funD, of "Y" "Y'", OF yy]
  have world_eq: "dim2_dx_nwss_world_at R G H T X Y =
    ri_nwss_world_at S G' H' T' X' Y'"
    by (rule world_5)

  show "dim2_dx_nwss_obligations k R G H T X Y =
    ri_nwss_obligations k' S G' H' T' X' Y'"
    unfolding dim2_dx_nwss_obligations_def ri_nwss_obligations_def
    by (simp only: tau_eq nin_eq vin_eq out_eq bout_eq
        pdis_eq vdis_eq mon_eq world_eq)
qed

text \<open>Legacy source Bisimilarity/RI_NWSS_Greatest.thy: ri_nwss.\<close>
definition dim2_dx_nwss :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nwss_family \<Rightarrow> bool" where
  "dim2_dx_nwss k R \<longleftrightarrow>
    (\<forall>G H T X Y. R G H T X Y \<longrightarrow>
      X \<in> dim2_dx_config_carrier G H T \<and> Y \<in> dim2_dx_config_carrier G H T \<and>
      R G H T Y X \<and> dim2_dx_nwss_obligations k R G H T X Y)"

lemma dim2_dx_nwss_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=)))))) (=))) dim2_dx_nwss ri_nwss"
  unfolding dim2_dx_nwss_def ri_nwss_def by transfer_prover


text \<open>Legacy source Bisimilarity/RI_NWSS_Greatest.thy: ri_nwss_equiv.\<close>
definition dim2_dx_nwss_equiv :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nwss_family" where
  "dim2_dx_nwss_equiv k = dim2_dx_nwss_union {R. dim2_dx_nwss k R}"

lemma dim2_dx_nwss_equiv_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun (rel_set (rel_prod (=) (dim2_dx_graph :: 'b::fs dim2_dx_proc \<Rightarrow> 'b dim2_free_grade ri_proc \<Rightarrow> bool))) (rel_fun (rel_set (rel_prod (=) dim2_dx_graph)) (=))))))) dim2_dx_nwss_equiv ri_nwss_equiv"
proof (rule rel_funI)
  fix k l :: ri_discipline
  assume kl: "k = l"
  have pred: "rel_fun (dim2_dx_nwss_family_rel ::
    'b::fs dim2_dx_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> bool)
    (=) (dim2_dx_nwss k) (ri_nwss l)"
    by (rule rel_funD[OF dim2_dx_nwss_transfer kl])
  have sets: "rel_set (dim2_dx_nwss_family_rel ::
    'b dim2_dx_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> bool)
      {R. dim2_dx_nwss k R} {S. ri_nwss l S}"
    by (rule dim2_dx_related_collect[OF dim2_dx_nwss_family_total pred])
  show "(dim2_dx_nwss_family_rel ::
    'b dim2_dx_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> bool)
    (dim2_dx_nwss_equiv k) (ri_nwss_equiv l)"
    unfolding dim2_dx_nwss_equiv_def ri_nwss_equiv_def
    by (rule dim2_dx_nwss_union_transfer[THEN rel_funD,
          of "{R :: 'b dim2_dx_nwss_family. dim2_dx_nwss k R}"
             "{S :: 'b dim2_free_grade ri_nwss_family. ri_nwss l S}"],
        rule sets)
qed

text \<open>Legacy source Soundness/RI_Root_NWSS.thy: ri_root_nwss.\<close>
definition dim2_dx_root_nwss :: "ri_discipline \<Rightarrow> 'b::fs dim2_dx_nctx \<Rightarrow> 'b dim2_dx_vctx \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> 'b dim2_dx_proc \<Rightarrow> bool" where
  "dim2_dx_root_nwss k G T P Q \<longleftrightarrow> dim2_dx_nwss_equiv k G Map.empty T (dim2_dx_root_class G T P) (dim2_dx_root_class G T Q)"

lemma dim2_dx_root_nwss_transfer [transfer_rule]:
  "(rel_fun (=) (rel_fun (rel_fun (=) (rel_option dim2_dx_kind_rel)) (rel_fun (rel_fun (=) (rel_option dim2_dx_dim_rel)) (rel_fun dim2_dx_graph (rel_fun dim2_dx_graph (=)))))) dim2_dx_root_nwss ri_root_nwss"
  unfolding dim2_dx_root_nwss_def ri_root_nwss_def by transfer_prover


end
