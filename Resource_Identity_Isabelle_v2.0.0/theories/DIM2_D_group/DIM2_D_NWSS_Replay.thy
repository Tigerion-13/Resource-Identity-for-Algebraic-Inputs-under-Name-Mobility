theory DIM2_D_NWSS_Replay
  imports DIM2_D_Nominal_Replay RI_Root_NWSS
begin

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_tau_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_tau_at :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_tau_at k R G H T X Y \<longleftrightarrow>
    (\<forall>A. dim2_d_sem_tau k G H T X A \<longrightarrow>
      (\<exists>B. dim2_d_sem_tau_star k G H T Y B \<and> R G H T A B))"
lemma dim2_d_nwss_tau_at_eq: "dim2_d_nwss_tau_at = ri_nwss_tau_at"
  unfolding dim2_d_nwss_tau_at_def ri_nwss_tau_at_def dim2_d_sem_tau_star_eq dim2_d_nb_class_step_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_nin_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_nin_at :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_nin_at k R G H T X Y \<longleftrightarrow>
    (\<forall>u K C. dim2_d_nin_res_step k G H T X u K C \<longrightarrow>
      (\<forall>w. ri_ref_kind G H w = Some K \<longrightarrow>
        (\<exists>A B Z. dim2_d_known_receive_res G H T K w C A \<and>
          dim2_d_known_challenge G H T u w K Y B \<and> dim2_d_sem_tau_star k G H T B Z \<and> R G H T A Z)) \<and>
      (\<forall>d. d \<notin> dom G \<longrightarrow>
        (\<exists>A B Z. dim2_d_fresh_receive G H T K C A \<and>
          dim2_d_fresh_challenge G H T u d K Y B \<and> dim2_d_sem_tau_star k G H T B Z \<and> R G H T A Z)))"
lemma dim2_d_nwss_nin_at_eq: "dim2_d_nwss_nin_at = ri_nwss_nin_at"
  unfolding dim2_d_nwss_nin_at_def ri_nwss_nin_at_def dim2_d_nin_res_step_eq dim2_d_fresh_receive_eq dim2_d_fresh_challenge_eq dim2_d_sem_tau_star_eq dim2_d_known_challenge_eq dim2_d_known_receive_res_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_vin_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_vin_at :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_vin_at k R G H T X Y \<longleftrightarrow>
    (\<forall>d A. dim2_d_sem_demand_class_step k G H T X d A \<longrightarrow>
      (\<forall>v. dim2_d_sem_supply_ok G H T d v \<longrightarrow>
        (\<exists>B C Z. dim2_d_sem_discharge G H T d v A B \<and>
          dim2_d_demand_challenge G H T d v Y C \<and> dim2_d_sem_tau_star k G H T C Z \<and> R G H T B Z)))"
lemma dim2_d_nwss_vin_at_eq: "dim2_d_nwss_vin_at = ri_nwss_vin_at"
  unfolding dim2_d_nwss_vin_at_def ri_nwss_vin_at_def dim2_d_demand_challenge_eq dim2_d_sem_discharge_eq dim2_d_sem_demand_class_step_eq dim2_d_sem_supply_ok_eq dim2_d_sem_tau_star_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_out_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_out_at :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_out_at k R G H T X Y \<longleftrightarrow>
    (\<forall>l A. ri_sem_output_label l \<longrightarrow> dim2_d_nb_class_step k G H T X l A \<longrightarrow>
      (\<exists>B. dim2_d_sem_weak_out k G H T Y l B \<and> R G H T A B))"
lemma dim2_d_nwss_out_at_eq: "dim2_d_nwss_out_at = ri_nwss_out_at"
  unfolding dim2_d_nwss_out_at_def ri_nwss_out_at_def dim2_d_sem_weak_out_eq dim2_d_nb_class_step_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_bout_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_bout_at :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_bout_at k R G H T X Y \<longleftrightarrow>
    (\<forall>u K C. dim2_d_bout_res_step k G H T X u K C \<longrightarrow>
      (\<forall>a. a \<notin> dom H \<longrightarrow>
        (\<exists>D A B. dim2_d_weak_bout_res k G H T Y u K D \<and>
          dim2_d_handle_res_open G H T K C a A \<and> dim2_d_handle_res_open G H T K D a B \<and>
          R G (H(a := Some K)) T A B)))"
lemma dim2_d_nwss_bout_at_eq: "dim2_d_nwss_bout_at = ri_nwss_bout_at"
  unfolding dim2_d_nwss_bout_at_def ri_nwss_bout_at_def dim2_d_bout_res_step_eq dim2_d_handle_res_open_eq dim2_d_weak_bout_res_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_pdis_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_pdis_at :: "'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_pdis_at R G H T X Y \<longleftrightarrow>
    (\<forall>J n K b A B. G = J(n := Some K) \<longrightarrow>
      dim2_d_public_discharge J H T n K b X A \<longrightarrow> dim2_d_public_discharge J H T n K b Y B \<longrightarrow>
      R J H T A B)"
lemma dim2_d_nwss_pdis_at_eq: "dim2_d_nwss_pdis_at = ri_nwss_pdis_at"
  unfolding dim2_d_nwss_pdis_at_def ri_nwss_pdis_at_def dim2_d_public_discharge_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_vdis_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_vdis_at :: "'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_vdis_at R G H T X Y \<longleftrightarrow>
    (\<forall>U x D v A B. T = U(x := Some D) \<longrightarrow>
      dim2_d_value_discharge G H U x D v X A \<longrightarrow> dim2_d_value_discharge G H U x D v Y B \<longrightarrow>
      R G H U A B)"
lemma dim2_d_nwss_vdis_at_eq: "dim2_d_nwss_vdis_at = ri_nwss_vdis_at"
  unfolding dim2_d_nwss_vdis_at_def ri_nwss_vdis_at_def dim2_d_value_discharge_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_mon_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_mon_at :: "'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_mon_at R G H T X Y \<longleftrightarrow>
    (\<forall>J A B. dim2_d_public_extension G H T J X A \<longrightarrow>
      dim2_d_public_extension G H T J Y B \<longrightarrow> R J H T A B)"
lemma dim2_d_nwss_mon_at_eq: "dim2_d_nwss_mon_at = ri_nwss_mon_at"
  unfolding dim2_d_nwss_mon_at_def ri_nwss_mon_at_def dim2_d_public_extension_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_world_at. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_world_at :: "'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_world_at R G H T X Y \<longleftrightarrow>
    (\<forall>J L f g A B. dim2_d_world_action G H T J L f g X A \<longrightarrow>
      dim2_d_world_action G H T J L f g Y B \<longrightarrow> R J L T A B)"
lemma dim2_d_nwss_world_at_eq: "dim2_d_nwss_world_at = ri_nwss_world_at"
  unfolding dim2_d_nwss_world_at_def ri_nwss_world_at_def dim2_d_world_action_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Clauses.thy, declaration ri_nwss_obligations. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_obligations :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> 'b dim2_free_grade ri_nctx \<Rightarrow> 'b dim2_free_grade ri_hctx \<Rightarrow> 'b dim2_free_grade ri_vctx \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> 'b dim2_free_grade ri_conf_class \<Rightarrow> bool" where
  "dim2_d_nwss_obligations k R G H T X Y \<longleftrightarrow>
    dim2_d_nwss_tau_at k R G H T X Y \<and>
    dim2_d_nwss_nin_at k R G H T X Y \<and>
    dim2_d_nwss_vin_at k R G H T X Y \<and>
    dim2_d_nwss_out_at k R G H T X Y \<and>
    dim2_d_nwss_bout_at k R G H T X Y \<and>
    dim2_d_nwss_pdis_at R G H T X Y \<and>
    dim2_d_nwss_vdis_at R G H T X Y \<and>
    dim2_d_nwss_mon_at R G H T X Y \<and>
    dim2_d_nwss_world_at R G H T X Y"
lemma dim2_d_nwss_obligations_eq: "dim2_d_nwss_obligations = ri_nwss_obligations"
  unfolding dim2_d_nwss_obligations_def ri_nwss_obligations_def dim2_d_nwss_tau_at_eq dim2_d_nwss_out_at_eq dim2_d_nwss_bout_at_eq dim2_d_nwss_mon_at_eq dim2_d_nwss_nin_at_eq dim2_d_nwss_vin_at_eq dim2_d_nwss_world_at_eq dim2_d_nwss_vdis_at_eq dim2_d_nwss_pdis_at_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Greatest.thy, declaration ri_nwss. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nwss_family \<Rightarrow> bool" where
  "dim2_d_nwss k R \<longleftrightarrow>
    (\<forall>G H T X Y. R G H T X Y \<longrightarrow>
      X \<in> dim2_d_config_carrier G H T \<and> Y \<in> dim2_d_config_carrier G H T \<and>
      R G H T Y X \<and> dim2_d_nwss_obligations k R G H T X Y)"
lemma dim2_d_nwss_eq: "dim2_d_nwss = ri_nwss"
  unfolding dim2_d_nwss_def ri_nwss_def dim2_d_config_carrier_eq dim2_d_nwss_obligations_eq
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Greatest.thy, declaration ri_nwss_union. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_union :: "('b dim2_free_grade ri_nwss_family) set \<Rightarrow> 'b dim2_free_grade ri_nwss_family" where
  "dim2_d_nwss_union A G H T X Y \<longleftrightarrow> (\<exists>R\<in>A. R G H T X Y)"
lemma dim2_d_nwss_union_eq: "dim2_d_nwss_union = ri_nwss_union"
  unfolding dim2_d_nwss_union_def ri_nwss_union_def
  by (rule refl)

text \<open>Legacy source: RI_NWSS_Greatest.thy, declaration ri_nwss_equiv. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_nwss_equiv :: "ri_discipline \<Rightarrow> 'b dim2_free_grade ri_nwss_family" where
  "dim2_d_nwss_equiv k = dim2_d_nwss_union {R. dim2_d_nwss k R}"
lemma dim2_d_nwss_equiv_eq: "dim2_d_nwss_equiv = ri_nwss_equiv"
  unfolding dim2_d_nwss_equiv_def ri_nwss_equiv_def dim2_d_nwss_eq dim2_d_nwss_union_eq
  by (rule refl)

text \<open>Legacy source: RI_Root_NWSS.thy, declaration ri_root_chart. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_root_chart :: ri_chart where
  "dim2_d_root_chart = (\<lambda>_. undefined)"
lemma dim2_d_root_chart_eq: "dim2_d_root_chart = ri_root_chart"
  unfolding dim2_d_root_chart_def ri_root_chart_def
  by (rule refl)

text \<open>Legacy source: RI_Root_NWSS.thy, declaration ri_root_class. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_root_class where
  "dim2_d_root_class G T P = dim2_d_config_class G Map.empty T dim2_d_root_chart P"
lemma dim2_d_root_class_eq: "dim2_d_root_class = ri_root_class"
  unfolding dim2_d_root_class_def ri_root_class_def dim2_d_config_class_eq dim2_d_root_chart_eq
  by (rule refl)

text \<open>Legacy source: RI_Root_NWSS.thy, declaration ri_root_nwss. Shared syntax; free-vector coordinates.\<close>
definition dim2_d_root_nwss where
  "dim2_d_root_nwss k G T P Q \<longleftrightarrow> dim2_d_nwss_equiv k G Map.empty T (dim2_d_root_class G T P) (dim2_d_root_class G T Q)"
lemma dim2_d_root_nwss_eq: "dim2_d_root_nwss = ri_root_nwss"
  unfolding dim2_d_root_nwss_def ri_root_nwss_def dim2_d_nwss_equiv_eq dim2_d_root_class_eq
  by (rule refl)

end
