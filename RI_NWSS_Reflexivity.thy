theory RI_NWSS_Reflexivity
  imports RI_Name_Challenge_Completion
begin

text \<open>The identity family is restricted to the actual configuration
carriers. Both input fields use original-rule completion, not reflexive
stuttering of the unconsumed provider.\<close>
definition ri_nwss_identity :: "'d::fs ri_nwss_family" where
  "ri_nwss_identity G H T X Y \<longleftrightarrow> X = Y \<and> X \<in> ri_config_carrier G H T"

lemma ri_nwss_identity_tau:
  "ri_nwss_tau_at k ri_nwss_identity G H T X X"
proof (unfold ri_nwss_tau_at_def, intro allI impI)
  fix A assume st_at: "ri_sem_tau k G H T X A"
  have ac: "A \<in> ri_config_carrier G H T" by (fact ri_nb_class_carriers(2)[OF st_at, unfolded ri_nb_target.simps])
  show "\<exists>B. ri_sem_tau_star k G H T X B \<and> ri_nwss_identity G H T A B"
    by (rule exI[where x=A], rule conjI, rule ri_sem_tau_star_one, fact st_at, unfold ri_nwss_identity_def, rule conjI, rule refl, fact ac)
qed

lemma ri_nwss_identity_nin:
  "ri_nwss_nin_at k ri_nwss_identity G H T X X"
proof (unfold ri_nwss_nin_at_def, intro allI impI conjI)
  fix u K C w
  assume st_at: "ri_nin_res_step k G H T X u K C" and decl_at: "ri_ref_kind G H w = Some K"
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nin_step_source_parts(1), fact st_at)
  have chan_at: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact st_at)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact st_at)
  have recv_ex: "\<exists>!A. ri_known_receive_res G H T K w C A" by (rule ri_known_receive_res_exists_unique, fact cc, fact decl_at)
  from recv_ex obtain A where recv_at: "ri_known_receive_res G H T K w C A" by (elim ex1E)
  have ch_ex: "\<exists>!B. ri_known_challenge G H T u w K X B" by (rule ri_known_challenge_exists_unique, fact xc, fact chan_at, fact decl_at)
  from ch_ex obtain B where ch_at: "ri_known_challenge G H T u w K X B" by (elim ex1E)
  have st_full: "ri_sem_tau k G H T B A" by (rule ri_known_challenge_completion, fact st_at, fact recv_at, fact ch_at)
  have ac: "A \<in> ri_config_carrier G H T" by (rule ri_known_receive_res_target, fact recv_at)
  show "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K X B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_nwss_identity G H T A Z"
    by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=A], rule conjI, fact recv_at, rule conjI, fact ch_at,
        rule conjI, rule ri_sem_tau_star_one, fact st_full, unfold ri_nwss_identity_def, rule conjI, rule refl, fact ac)
next
  fix u K C d
  assume st_at: "ri_nin_res_step k G H T X u K C" and df: "d \<notin> dom G"
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nin_step_source_parts(1), fact st_at)
  have chan_at: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact st_at)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact st_at)
  have recv_ex: "\<exists>!A. ri_fresh_receive G H T K C A" by (rule ri_fresh_receive_exists_unique, fact cc)
  from recv_ex obtain A where recv_at: "ri_fresh_receive G H T K C A" by (elim ex1E)
  have ch_ex: "\<exists>!B. ri_fresh_challenge G H T u d K X B" by (rule ri_fresh_challenge_exists_unique, fact xc, fact chan_at, fact df)
  from ch_ex obtain B where ch_at: "ri_fresh_challenge G H T u d K X B" by (elim ex1E)
  have st_full: "ri_sem_tau k G H T B A" by (rule ri_fresh_challenge_completion, fact st_at, fact recv_at, fact ch_at)
  have ac: "A \<in> ri_config_carrier G H T" by (rule ri_fresh_receive_target, fact recv_at)
  show "\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K X B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_nwss_identity G H T A Z"
    by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=A], rule conjI, fact recv_at, rule conjI, fact ch_at,
        rule conjI, rule ri_sem_tau_star_one, fact st_full, unfold ri_nwss_identity_def, rule conjI, rule refl, fact ac)
qed

lemma ri_nwss_identity_vin:
  "ri_nwss_vin_at k ri_nwss_identity G H T X X"
proof (unfold ri_nwss_vin_at_def, intro allI impI)
  fix d A v assume st_at: "ri_sem_demand_class_step k G H T X d A" and pay_at: "ri_sem_supply_ok G H T d v"
  have nb_at: "ri_nb_class_step k G H T X (RISNDemand d) A" by (rule ri_nb_class_demand_agrees[THEN iffD2], fact st_at)
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nb_class_carriers(1), fact nb_at)
  have ac: "A \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)" by (fact ri_nb_class_carriers(2)[OF nb_at, unfolded ri_nb_target.simps])
  have dem_at: "ri_sem_demand_ok G H T d" by (fact st_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  from xc obtain c P where cp: "ri_config_rep G H T c P" unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have dis_ex: "\<exists>B. ri_sem_discharge G H T d v A B" by (rule ri_sem_discharge_total, fact world_at, fact dem_at, fact pay_at, fact ac)
  from dis_ex obtain B where dis_at: "ri_sem_discharge G H T d v A B" by (elim exE)
  have ch_ex: "\<exists>!C. ri_demand_challenge G H T d v X C" by (rule ri_demand_challenge_exists_unique, fact xc, fact dem_at, fact pay_at)
  from ch_ex obtain C where ch_at: "ri_demand_challenge G H T d v X C" by (elim ex1E)
  have st_full: "ri_sem_tau k G H T C B" by (rule ri_demand_challenge_completion, fact st_at, fact dis_at, fact ch_at)
  have bc: "B \<in> ri_config_carrier G H T" by (rule ri_sem_discharge_target, fact dis_at)
  show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and> ri_demand_challenge G H T d v X C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_nwss_identity G H T B Z"
    by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=B], rule conjI, fact dis_at, rule conjI, fact ch_at,
        rule conjI, rule ri_sem_tau_star_one, fact st_full, unfold ri_nwss_identity_def, rule conjI, rule refl, fact bc)
qed

lemma ri_sem_out_is_weak:
  assumes label_at: "ri_sem_output_label l" and st_at: "ri_nb_class_step k G H T X l A"
  shows "ri_sem_weak_out k G H T X l A"
proof -
  have target_at: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact label_at)
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nb_class_carriers(1), fact st_at)
  have ac: "A \<in> ri_config_carrier G H T" by (fact ri_nb_class_carriers(2)[OF st_at, unfolded target_at])
  show ?thesis unfolding ri_sem_weak_out_def by (rule conjI, fact label_at, rule exI[where x=X], rule exI[where x=A],
      rule conjI, rule ri_sem_tau_star_refl, fact xc, rule conjI, fact st_at, rule ri_sem_tau_star_refl, fact ac)
qed

lemma ri_nwss_identity_out:
  "ri_nwss_out_at k ri_nwss_identity G H T X X"
proof (unfold ri_nwss_out_at_def, intro allI impI)
  fix l A assume label_at: "ri_sem_output_label l" and st_at: "ri_nb_class_step k G H T X l A"
  have target_at: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact label_at)
  have ac: "A \<in> ri_config_carrier G H T" by (fact ri_nb_class_carriers(2)[OF st_at, unfolded target_at])
  show "\<exists>B. ri_sem_weak_out k G H T X l B \<and> ri_nwss_identity G H T A B"
    by (rule exI[where x=A], rule conjI, rule ri_sem_out_is_weak, fact label_at, fact st_at, unfold ri_nwss_identity_def, rule conjI, rule refl, fact ac)
qed

lemma ri_nwss_identity_bout:
  "ri_nwss_bout_at k ri_nwss_identity G H T X X"
proof (unfold ri_nwss_bout_at_def, intro allI impI)
  fix u K C a assume st_at: "ri_bout_res_step k G H T X u K C" and af: "a \<notin> dom H"
  have cc: "C \<in> ri_handle_res_carrier G H T K" by (rule ri_bout_res_step_target, fact st_at)
  have ex_at: "\<exists>!A. ri_handle_res_open G H T K C a A" by (rule ri_handle_res_open_total_unique, fact cc, fact af)
  from ex_at obtain A where open_at: "ri_handle_res_open G H T K C a A" by (elim ex1E)
  have ac: "A \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_handle_res_open_target, fact cc, fact open_at)
  show "\<exists>D A B. ri_weak_bout_res k G H T X u K D \<and> ri_handle_res_open G H T K C a A \<and>
    ri_handle_res_open G H T K D a B \<and> ri_nwss_identity G (H(a := Some K)) T A B"
    by (rule exI[where x=C], rule exI[where x=A], rule exI[where x=A], rule conjI, rule ri_bout_res_is_weak, fact st_at,
        rule conjI, fact open_at, rule conjI, fact open_at, unfold ri_nwss_identity_def, rule conjI, rule refl, fact ac)
qed

lemma ri_nwss_identity_pdis:
  "ri_nwss_pdis_at ri_nwss_identity G H T X X"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n K b A B assume eq_at: "G = J(n := Some K)" and ga: "ri_public_discharge J H T n K b X A" and gb: "ri_public_discharge J H T n K b X B"
  have ab: "A = B" by (rule ri_public_discharge_unique, fact ga, fact gb)
  show "ri_nwss_identity J H T A B" unfolding ri_nwss_identity_def by (rule conjI, fact ab, rule ri_public_discharge_target, fact ga)
qed

lemma ri_nwss_identity_vdis:
  "ri_nwss_vdis_at ri_nwss_identity G H T X X"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix U x D v A B assume eq_at: "T = U(x := Some D)" and ga: "ri_value_discharge G H U x D v X A" and gb: "ri_value_discharge G H U x D v X B"
  have ab: "A = B" by (rule ri_value_discharge_unique, fact ga, fact gb)
  show "ri_nwss_identity G H U A B" unfolding ri_nwss_identity_def by (rule conjI, fact ab, rule ri_value_discharge_target, fact ga)
qed

lemma ri_nwss_identity_mon:
  "ri_nwss_mon_at ri_nwss_identity G H T X X"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B assume ga: "ri_public_extension G H T J X A" and gb: "ri_public_extension G H T J X B"
  have ab: "A = B" by (rule ri_public_extension_unique, fact ga, fact gb)
  show "ri_nwss_identity J H T A B" unfolding ri_nwss_identity_def by (rule conjI, fact ab, rule ri_public_extension_target, fact ga)
qed

lemma ri_nwss_identity_world:
  "ri_nwss_world_at ri_nwss_identity G H T X X"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J L f g A B assume ga: "ri_world_action G H T J L f g X A" and gb: "ri_world_action G H T J L f g X B"
  have ab: "A = B" by (rule ri_world_action_unique, fact ga, fact gb)
  show "ri_nwss_identity J L T A B" unfolding ri_nwss_identity_def by (rule conjI, fact ab, rule ri_world_action_target, fact ga)
qed

lemma ri_nwss_identity_obligations:
  "ri_nwss_obligations k ri_nwss_identity G H T X X"
  by (rule ri_nwss_obligationsI, rule ri_nwss_identity_tau, rule ri_nwss_identity_nin,
      rule ri_nwss_identity_vin, rule ri_nwss_identity_out, rule ri_nwss_identity_bout,
      rule ri_nwss_identity_pdis, rule ri_nwss_identity_vdis, rule ri_nwss_identity_mon, rule ri_nwss_identity_world)

lemma ri_nwss_identity_is_nwss:
  "ri_nwss k (ri_nwss_identity :: 'd::fs ri_nwss_family)"
proof (rule ri_nwssI)
  fix G :: "'d ri_nctx" and H :: "'d ri_hctx" and T :: "'d ri_vctx" and X Y :: "'d ri_conf_class"
  assume rel_at: "ri_nwss_identity G H T X Y"
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    using rel_at unfolding ri_nwss_identity_def by blast
next
  fix G H T X Y
  assume rel_at: "ri_nwss_identity G H T X Y"
  show "ri_nwss_identity G H T Y X" using rel_at unfolding ri_nwss_identity_def by blast
next
  fix G H T X Y
  assume rel_at: "ri_nwss_identity G H T X Y"
  have xy: "X = Y" by (fact rel_at[unfolded ri_nwss_identity_def, THEN conjunct1])
  show "ri_nwss_obligations k ri_nwss_identity G H T X Y" unfolding xy[symmetric] by (rule ri_nwss_identity_obligations)
qed

lemma ri_nwss_equiv_refl:
  assumes xc: "X \<in> ri_config_carrier G H T"
  shows "ri_nwss_equiv k G H T X X"
  by (rule ri_nwss_equiv_greatest[where R=ri_nwss_identity], rule ri_nwss_identity_is_nwss,
      unfold ri_nwss_identity_def, rule conjI, rule refl, fact xc)

end
