theory RI_NWSS_Barb_Preservation
  imports RI_Name_Challenge_Completion
begin

section \<open>NWSS Reflexivity\<close>

(* Source theory: RI_NWSS_Reflexivity (v1.1.0). Original body follows. *)

text \<open>The identity family is restricted to the actual configuration
carriers. Both input fields use original-rule completion, not reflexive
stuttering of the unconsumed provider.\<close>
definition ri_nwss_identity :: "'d::{fs,ab_group_add} ri_nwss_family" where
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
  "ri_nwss k (ri_nwss_identity :: 'd::{fs,ab_group_add} ri_nwss_family)"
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


section \<open>NWSS Weak Matching\<close>

(* Source theory: RI_NWSS_Weak_Matching (v1.1.0). Original body follows. *)

text \<open>Weak matching for an arbitrary actual NWSS family, without
transitivity or context closure. Bound output tails stay in the opened world.\<close>
lemma ri_nwss_out_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and label_at: "ri_sem_output_label l" and step_at: "ri_nb_class_step k G H T X l A"
  shows "\<exists>B. ri_sem_weak_out k G H T Y l B \<and> R G H T A B"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_out_at k R G H T X Y" by (rule ri_nwss_obligations_parts(4), fact obs_at)
  show ?thesis using field_at label_at step_at unfolding ri_nwss_out_at_def by blast
qed

lemma ri_nwss_bout_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and step_at: "ri_bout_res_step k G H T X u K C" and fresh_at: "a \<notin> dom H"
  shows "\<exists>D A B. ri_weak_bout_res k G H T Y u K D \<and> ri_handle_res_open G H T K C a A \<and>
    ri_handle_res_open G H T K D a B \<and> R G (H(a := Some K)) T A B"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_bout_at k R G H T X Y" by (rule ri_nwss_obligations_parts(5), fact obs_at)
  show ?thesis using field_at step_at fresh_at unfolding ri_nwss_bout_at_def by blast
qed

lemma ri_sem_weak_out_prepend:
  assumes pre_at: "ri_sem_tau_star k G H T X A" and weak_at: "ri_sem_weak_out k G H T A l B"
  shows "ri_sem_weak_out k G H T X l B"
proof -
  from weak_at obtain U V where label_at: "ri_sem_output_label l" and pre_mid: "ri_sem_tau_star k G H T A U"
    and step_at: "ri_nb_class_step k G H T U l V" and post_at: "ri_sem_tau_star k G H T V B"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  show ?thesis unfolding ri_sem_weak_out_def
    by (rule conjI, fact label_at, rule exI[where x=U], rule exI[where x=V], rule conjI,
        rule ri_sem_tau_star_trans, fact pre_at, fact pre_mid, rule conjI, fact step_at, fact post_at)
qed

lemma ri_sem_weak_out_append:
  assumes weak_at: "ri_sem_weak_out k G H T X l A" and post_at: "ri_sem_tau_star k G H T A B"
  shows "ri_sem_weak_out k G H T X l B"
proof -
  from weak_at obtain U V where label_at: "ri_sem_output_label l" and pre_mid: "ri_sem_tau_star k G H T X U"
    and step_at: "ri_nb_class_step k G H T U l V" and post_mid: "ri_sem_tau_star k G H T V A"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  show ?thesis unfolding ri_sem_weak_out_def
    by (rule conjI, fact label_at, rule exI[where x=U], rule exI[where x=V], rule conjI, fact pre_mid,
        rule conjI, fact step_at, rule ri_sem_tau_star_trans, fact post_mid, fact post_at)
qed

lemma ri_nwss_weak_out_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and weak_at: "ri_sem_weak_out k G H T X l A"
  shows "\<exists>B. ri_sem_weak_out k G H T Y l B \<and> R G H T A B"
proof -
  from weak_at obtain U V where label_at: "ri_sem_output_label l" and pre_at: "ri_sem_tau_star k G H T X U"
    and step_at: "ri_nb_class_step k G H T U l V" and post_at: "ri_sem_tau_star k G H T V A"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  obtain U' where pre_def: "ri_sem_tau_star k G H T Y U'" and rel_mid: "R G H T U U'"
    using ri_nwss_tau_star_match[OF family_at rel_at pre_at] by (elim exE conjE)
  obtain V' where vis_def: "ri_sem_weak_out k G H T U' l V'" and rel_vis: "R G H T V V'"
    using ri_nwss_out_match[OF family_at rel_mid label_at step_at] by (elim exE conjE)
  obtain B where post_def: "ri_sem_tau_star k G H T V' B" and rel_end: "R G H T A B"
    using ri_nwss_tau_star_match[OF family_at rel_vis post_at] by (elim exE conjE)
  have mid_at: "ri_sem_weak_out k G H T Y l V'" by (rule ri_sem_weak_out_prepend, fact pre_def, fact vis_def)
  show ?thesis by (rule exI[where x=B], rule conjI, rule ri_sem_weak_out_append, fact mid_at, fact post_def, fact rel_end)
qed

lemma ri_weak_bout_at_prepend:
  assumes pre_at: "ri_sem_tau_star k G H T X A" and weak_at: "ri_weak_bout_at k G H T A u K a B"
  shows "ri_weak_bout_at k G H T X u K a B"
proof -
  from weak_at obtain U V where pre_mid: "ri_sem_tau_star k G H T A U"
    and step_at: "ri_bout_class_step k G H T U u K a V" and post_at: "ri_sem_tau_star k G (H(a := Some K)) T V B"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  show ?thesis unfolding ri_weak_bout_at_def
    by (rule exI[where x=U], rule exI[where x=V], rule conjI, rule ri_sem_tau_star_trans, fact pre_at, fact pre_mid,
        rule conjI, fact step_at, fact post_at)
qed

lemma ri_weak_bout_at_append:
  assumes weak_at: "ri_weak_bout_at k G H T X u K a A" and post_at: "ri_sem_tau_star k G (H(a := Some K)) T A B"
  shows "ri_weak_bout_at k G H T X u K a B"
proof -
  from weak_at obtain U V where pre_mid: "ri_sem_tau_star k G H T X U"
    and step_at: "ri_bout_class_step k G H T U u K a V" and post_mid: "ri_sem_tau_star k G (H(a := Some K)) T V A"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  show ?thesis unfolding ri_weak_bout_at_def
    by (rule exI[where x=U], rule exI[where x=V], rule conjI, fact pre_mid,
        rule conjI, fact step_at, rule ri_sem_tau_star_trans, fact post_mid, fact post_at)
qed

lemma ri_nwss_weak_bout_at_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and weak_at: "ri_weak_bout_at k G H T X u K a A"
  shows "\<exists>B. ri_weak_bout_at k G H T Y u K a B \<and> R G (H(a := Some K)) T A B"
proof -
  from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T X U"
    and step_at: "ri_bout_class_step k G H T U u K a V" and post_at: "ri_sem_tau_star k G (H(a := Some K)) T V A"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  have fresh_at: "a \<notin> dom H" by (rule ri_weak_bout_at_parts(1), fact weak_at)
  have vc: "V \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_bout_class_target, fact step_at)
  let ?C = "ri_handle_res_class G H T K a V"
  have cc: "?C \<in> ri_handle_res_carrier G H T K" by (rule ri_handle_res_carrier_intro, fact fresh_at, fact vc)
  have open_at: "ri_handle_res_open G H T K ?C a V" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact fresh_at, fact vc)
  have strong_at: "ri_bout_res_step k G H T U u K ?C" unfolding ri_bout_res_step_def
    by (rule exI[where x=a], rule exI[where x=V], rule conjI, fact step_at, rule refl)
  obtain U' where pre_def: "ri_sem_tau_star k G H T Y U'" and rel_mid: "R G H T U U'"
    using ri_nwss_tau_star_match[OF family_at rel_at pre_at] by (elim exE conjE)
  obtain D M N where vis_def: "ri_weak_bout_res k G H T U' u K D" and open_mid: "ri_handle_res_open G H T K ?C a M"
    and open_def: "ri_handle_res_open G H T K D a N" and rel_vis: "R G (H(a := Some K)) T M N"
    using ri_nwss_bout_match[OF family_at rel_mid strong_at fresh_at] by (elim exE conjE)
  have eq_at: "M = V"
  proof -
    have uniq_at: "\<exists>!Z. ri_handle_res_open G H T K ?C a Z" by (rule ri_handle_res_open_total_unique, fact cc, fact fresh_at)
    from uniq_at open_mid open_at show ?thesis by blast
  qed
  have dc: "D \<in> ri_handle_res_carrier G H T K" by (rule ri_weak_bout_res_target, fact vis_def)
  have vis_open: "ri_weak_bout_at k G H T U' u K a N" by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact dc, fact open_def, fact vis_def)
  obtain B where post_def: "ri_sem_tau_star k G (H(a := Some K)) T N B" and rel_end: "R G (H(a := Some K)) T A B"
    using ri_nwss_tau_star_match[OF family_at rel_vis[unfolded eq_at] post_at] by (elim exE conjE)
  have mid_at: "ri_weak_bout_at k G H T Y u K a N" by (rule ri_weak_bout_at_prepend, fact pre_def, fact vis_open)
  show ?thesis by (rule exI[where x=B], rule conjI, rule ri_weak_bout_at_append, fact mid_at, fact post_def, fact rel_end)
qed

lemma ri_nwss_weak_bout_res_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and weak_at: "ri_weak_bout_res k G H T X u K C" and fresh_at: "a \<notin> dom H"
  shows "\<exists>D A B. ri_weak_bout_res k G H T Y u K D \<and> ri_handle_res_open G H T K C a A \<and>
    ri_handle_res_open G H T K D a B \<and> R G (H(a := Some K)) T A B"
proof -
  have cc: "C \<in> ri_handle_res_carrier G H T K" by (rule ri_weak_bout_res_target, fact weak_at)
  obtain A where open_at: "ri_handle_res_open G H T K C a A"
    using ri_handle_res_open_total_unique[OF cc fresh_at] by (elim ex1E)
  have at_a: "ri_weak_bout_at k G H T X u K a A" by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact cc, fact open_at, fact weak_at)
  obtain B where matched_at: "ri_weak_bout_at k G H T Y u K a B" and rel_end: "R G (H(a := Some K)) T A B"
    using ri_nwss_weak_bout_at_match[OF family_at rel_at at_a] by (elim exE conjE)
  let ?D = "ri_handle_res_class G H T K a B"
  have bc: "B \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_weak_bout_at_parts(2), fact matched_at)
  have open_def: "ri_handle_res_open G H T K ?D a B" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact fresh_at, fact bc)
  have weak_def: "ri_weak_bout_res k G H T Y u K ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=a], rule exI[where x=B], rule conjI, fact matched_at, rule refl)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=A], rule exI[where x=B], rule conjI, fact weak_def,
      rule conjI, fact open_at, rule conjI, fact open_def, fact rel_end)
qed


section \<open>Barb Output Equivalence\<close>

(* Source theory: RI_Barb_Output_Equivalence (v1.1.0). Original body follows. *)

text \<open>FV157 (B.74), exact immediate barb/output correspondence. The
actual active witness supplies an output, and an actual output derivation
supplies an active witness. The subject is never hidden by a restriction.\<close>
fun ri_raw_output_on :: "ri_name \<Rightarrow> 'd ri_action \<Rightarrow> bool" where
  "ri_raw_output_on a (RIAVOut b v) = (a = b)"
| "ri_raw_output_on a (RIANOut b c) = (a = b)"
| "ri_raw_output_on a (RIABOut b c K) = (a = b)"
| "ri_raw_output_on a _ = False"

lemma ri_raw_output_declared:
  assumes label_at: "ri_action_wf G T l" and out_at: "ri_raw_output_on a l"
  shows "a \<in> dom G"
  using label_at out_at by (cases l) (auto intro: domI)

lemma ri_output_prefix_lts:
  assumes wf_at: "ri_proc_wf G T L" and out_at: "ri_output_on a L"
  shows "\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T L l Q"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have zero_at: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2])
  from out_at show ?thesis unfolding ri_output_on_def
  proof (elim disjE exE)
    fix b assume eq_at: "L = RIPNOut a b"
    have wf_out: "ri_proc_wf G T (RIPNOut a b)" by (fact wf_at[unfolded eq_at])
    obtain K where chan_at: "G a = Some RINameKind" and obj_at: "G b = Some K"
      using wf_out by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
    have form_at: "ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero"
      unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
      by (rule conjI, fact wf_out, rule conjI, rule conjI, fact chan_at, rule domI, fact obj_at, fact zero_at)
    have edge_at: "ri_lts k G T L (RIANOut a b) RIPZero" unfolding eq_at
      by (rule ri_lts.LNOut, fact chan_at, fact obj_at, fact form_at)
    show ?thesis by (rule exI[where x="RIANOut a b"], rule exI[where x=RIPZero], rule conjI, simp, fact edge_at)
  next
    fix v assume eq_at: "L = RIPVOut a v"
    have wf_out: "ri_proc_wf G T (RIPVOut a v)" by (fact wf_at[unfolded eq_at])
    obtain D where chan_at: "G a = Some (RIValueKind D)" and adm_at: "ri_value_adm T v D"
      using wf_out by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
    have form_at: "ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero"
      unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
      by (rule conjI, fact wf_out, rule conjI, rule exI[where x=D], rule conjI, fact chan_at, fact adm_at, fact zero_at)
    have edge_at: "ri_lts k G T L (RIAVOut a v) RIPZero" unfolding eq_at
      by (rule ri_lts.LVOut, fact chan_at, fact adm_at, fact form_at)
    show ?thesis by (rule exI[where x="RIAVOut a v"], rule exI[where x=RIPZero], rule conjI, simp, fact edge_at)
  qed
qed

lemma ri_lts_source_sc:
  assumes pre_at: "ri_sc G T P U" and edge_at: "ri_lts k G T U l V"
  shows "ri_lts k G T P l V"
proof -
  have dst_at: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) V" by (rule ri_lts_subject, fact edge_at)
  have form_at: "ri_lts_ok G T P l V" unfolding ri_lts_ok_def
    by (rule conjI, rule ri_sc_source, fact pre_at, rule conjI, rule ri_lts_label, fact edge_at, fact dst_at)
  show ?thesis by (rule ri_lts.LCong, fact pre_at, fact edge_at, rule ri_sc.SCRef, fact dst_at, fact form_at)
qed

lemma ri_output_lts_new:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fresh_at: "n \<notin> dom G"
    and pub_at: "a \<in> dom G" and out_at: "ri_raw_output_on a l"
    and edge_at: "ri_lts k (G(n := Some K)) T P l Q"
  shows "\<exists>l' Q'. ri_raw_output_on a l' \<and> ri_lts k G T (RIPNew n K P) l' Q'"
proof -
  have ne_at: "a \<noteq> n" using pub_at fresh_at by blast
  have src_at: "ri_proc_wf G T (RIPNew n K P)" by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact fresh_at, rule ri_lts_source, fact edge_at)
  have lab_at: "ri_action_wf (G(n := Some K)) T l" by (rule ri_lts_label, fact edge_at)
  have dst_at: "ri_proc_wf (ri_action_nctx (G(n := Some K)) l) (ri_action_vctx (G(n := Some K)) T l) Q" by (rule ri_lts_subject, fact edge_at)
  show ?thesis
  proof (cases l)
    case RITau then show ?thesis using out_at by simp
  next
    case RIANIn then show ?thesis using out_at by simp
  next
    case RIADemand then show ?thesis using out_at by simp
  next
    case (RIAVOut b v)
    have eq_at: "b = a" using out_at unfolding RIAVOut by simp
    have lab_small: "ri_action_wf G T l" using lab_at ne_at unfolding RIAVOut eq_at by simp
    have unused_at: "n \<notin> ri_action_names l" using ne_at unfolding RIAVOut eq_at by simp
    have dst_small: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) (RIPNew n K Q)"
      unfolding RIAVOut ri_action_nctx.simps ri_action_vctx.simps
      by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact fresh_at, fact dst_at[unfolded RIAVOut ri_action_nctx.simps ri_action_vctx.simps])
    have form_at: "ri_lts_ok G T (RIPNew n K P) l (RIPNew n K Q)" unfolding ri_lts_ok_def
      by (rule conjI, fact src_at, rule conjI, fact lab_small, fact dst_small)
    have lifted_at: "ri_lts k G T (RIPNew n K P) l (RIPNew n K Q)"
      by (rule ri_lts.LRes, fact fg, fact ft, fact fresh_at, fact edge_at, fact unused_at, fact form_at)
    show ?thesis by (rule exI[where x=l], rule exI[where x="RIPNew n K Q"], rule conjI, fact out_at, fact lifted_at)
  next
    case (RIANOut b c)
    have eq_at: "b = a" using out_at unfolding RIANOut by simp
    have chan_at: "G a = Some RINameKind" using lab_at ne_at unfolding RIANOut eq_at by simp
    show ?thesis
    proof (cases "c = n")
      case True
      have raw_at: "ri_lts k (G(n := Some K)) T P (RIANOut a n) Q" by (fact edge_at[unfolded RIANOut eq_at True])
      have lab_small: "ri_action_wf G T (RIABOut a n K)" using chan_at fresh_at by simp
      have form_at: "ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) Q" unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps
        by (rule conjI, fact src_at, rule conjI, fact lab_small, fact dst_at[unfolded RIANOut ri_action_nctx.simps ri_action_vctx.simps])
      have lifted_at: "ri_lts k G T (RIPNew n K P) (RIABOut a n K) Q" by (rule ri_lts.LOpen, fact fresh_at, fact ne_at, fact raw_at, fact form_at)
      show ?thesis by (rule exI[where x="RIABOut a n K"], rule exI[where x=Q], rule conjI, simp, fact lifted_at)
    next
      case False
      have obj_big: "c \<in> dom (G(n := Some K))" by (fact lab_at[unfolded RIANOut ri_action_wf.simps, THEN conjunct2])
      have obj_at: "c \<in> dom G" using obj_big False unfolding ri_scope_dom_update by simp
      have lab_small: "ri_action_wf G T l" unfolding RIANOut eq_at ri_action_wf.simps by (rule conjI, fact chan_at, fact obj_at)
      have unused_at: "n \<notin> ri_action_names l" using ne_at False unfolding RIANOut eq_at by simp
      have dst_small: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) (RIPNew n K Q)"
        unfolding RIANOut ri_action_nctx.simps ri_action_vctx.simps
        by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact fresh_at, fact dst_at[unfolded RIANOut ri_action_nctx.simps ri_action_vctx.simps])
      have form_at: "ri_lts_ok G T (RIPNew n K P) l (RIPNew n K Q)" unfolding ri_lts_ok_def
        by (rule conjI, fact src_at, rule conjI, fact lab_small, fact dst_small)
      have lifted_at: "ri_lts k G T (RIPNew n K P) l (RIPNew n K Q)"
        by (rule ri_lts.LRes, fact fg, fact ft, fact fresh_at, fact edge_at, fact unused_at, fact form_at)
      show ?thesis by (rule exI[where x=l], rule exI[where x="RIPNew n K Q"], rule conjI, fact out_at, fact lifted_at)
    qed
  next
    case (RIABOut b c L)
    have eq_at: "b = a" using out_at unfolding RIABOut by simp
    have cf_big: "c \<notin> dom (G(n := Some K))" by (fact lab_at[unfolded RIABOut ri_action_wf.simps, THEN conjunct2])
    have cf: "c \<notin> dom G" and cn: "c \<noteq> n" using cf_big unfolding ri_scope_dom_update by simp_all
    have lab_small: "ri_action_wf G T l" using lab_at ne_at cf unfolding RIABOut eq_at by simp
    have unused_at: "n \<notin> ri_action_names l" using ne_at cn unfolding RIABOut eq_at by simp
    have nf: "n \<notin> dom (G(c := Some L))" using cn fresh_at unfolding ri_scope_dom_update by auto
    have fg_big: "finite (dom (G(c := Some L)))" by (rule ri_ctx_update_finite, fact fg)
    have env_eq: "(G(n := Some K))(c := Some L) = (G(c := Some L))(n := Some K)" using cn by (intro ri_sc_update_comm) simp
    have dst_small: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) (RIPNew n K Q)"
      unfolding RIABOut ri_action_nctx.simps ri_action_vctx.simps
      by (rule ri_proc_wf.WFNew, fact fg_big, fact ft, fact nf, fact dst_at[unfolded RIABOut ri_action_nctx.simps ri_action_vctx.simps env_eq])
    have form_at: "ri_lts_ok G T (RIPNew n K P) l (RIPNew n K Q)" unfolding ri_lts_ok_def
      by (rule conjI, fact src_at, rule conjI, fact lab_small, fact dst_small)
    have lifted_at: "ri_lts k G T (RIPNew n K P) l (RIPNew n K Q)"
      by (rule ri_lts.LRes, fact fg, fact ft, fact fresh_at, fact edge_at, fact unused_at, fact form_at)
    show ?thesis by (rule exI[where x=l], rule exI[where x="RIPNew n K Q"], rule conjI, fact out_at, fact lifted_at)
  qed
qed

lemma ri_active_output_lts:
  assumes ctx_at: "ri_act_wf G T A H U" and wf_at: "ri_proc_wf H U L"
    and out_at: "ri_output_on a L" and pub_at: "a \<in> dom G"
  shows "\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T (ri_act_plug A L) l Q"
  using ctx_at wf_at pub_at
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule ri_output_prefix_lts, fact AHole.prems(1), fact out_at)
next
  case (ALeft G0 T0 A0 H0 U0 R)
  obtain l Q where out_mid: "ri_raw_output_on a l" and edge_at: "ri_lts k G0 T0 (ri_act_plug A0 L) l Q"
    using ALeft.IH[OF ALeft.prems] by (elim exE conjE)
  show ?case unfolding ri_act_plug.simps
    by (rule exI[where x=l], rule exI, rule conjI, fact out_mid, rule ri_lts_par_intro, fact edge_at, fact ALeft.hyps(2))
next
  case (ARight G0 T0 R A0 H0 U0)
  obtain l Q where out_mid: "ri_raw_output_on a l" and edge_at: "ri_lts k G0 T0 (ri_act_plug A0 L) l Q"
    using ARight.IH[OF ARight.prems] by (elim exE conjE)
  have pre_at: "ri_sc G0 T0 (RIPPar R (ri_act_plug A0 L)) (RIPPar (ri_act_plug A0 L) R)"
    by (rule ri_sc_par_comm_wf, fact ARight.hyps(1), rule ri_lts_source, fact edge_at)
  have step_at: "ri_lts k G0 T0 (RIPPar (ri_act_plug A0 L) R) l (RIPPar Q R)" by (rule ri_lts_par_intro, fact edge_at, fact ARight.hyps(1))
  show ?case unfolding ri_act_plug.simps
    by (rule exI[where x=l], rule exI[where x="RIPPar Q R"], rule conjI, fact out_mid, rule ri_lts_source_sc, fact pre_at, fact step_at)
next
  case (ANew G0 T0 n K A0 H0 U0)
  have pub_big: "a \<in> dom (G0(n := Some K))" using ANew.prems(2) unfolding ri_scope_dom_update by simp
  obtain l Q where out_mid: "ri_raw_output_on a l" and edge_at: "ri_lts k (G0(n := Some K)) T0 (ri_act_plug A0 L) l Q"
    using ANew.IH[OF ANew.prems(1) pub_big] by (elim exE conjE)
  show ?case unfolding ri_act_plug.simps
    by (rule ri_output_lts_new, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact ANew.prems(2), fact out_mid, fact edge_at)
qed

lemma ri_barb_output_forward:
  assumes barb_at: "ri_barb G T P a"
  shows "\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T P l Q"
proof -
  from barb_at obtain A H U L where pub_at: "a \<in> dom G" and ctx_at: "ri_act_wf G T A H U"
    and wf_at: "ri_proc_wf H U L" and out_at: "ri_output_on a L" and pre_at: "ri_sc G T P (ri_act_plug A L)" by (rule ri_barbE)
  have exists_at: "\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T (ri_act_plug A L) l Q"
    by (rule ri_active_output_lts, fact ctx_at, fact wf_at, fact out_at, fact pub_at)
  from exists_at obtain l Q where out_mid: "ri_raw_output_on a l"
    and edge_at: "ri_lts k G T (ri_act_plug A L) l Q" by (elim exE conjE)
  show ?thesis by (rule exI[where x=l], rule exI[where x=Q], rule conjI, fact out_mid, rule ri_lts_source_sc, fact pre_at, fact edge_at)
qed

lemma ri_barb_par_right:
  assumes hit_at: "ri_barb G T P a" and wf_at: "ri_proc_wf G T Q"
  shows "ri_barb G T (RIPPar P Q) a"
proof -
  from hit_at obtain A H U L where pub_at: "a \<in> dom G" and ctx_at: "ri_act_wf G T A H U"
    and leaf_at: "ri_proc_wf H U L" and out_at: "ri_output_on a L" and sc_at: "ri_sc G T P (ri_act_plug A L)"
    and free_at: "a \<in> ri_proc_names (ri_act_plug A L)" by (rule ri_barbE)
  have ctx_big: "ri_act_wf G T (RIAParL Q # A) H U" by (rule ri_act_wf.ALeft, fact ctx_at, fact wf_at)
  have sc_big: "ri_sc G T (RIPPar P Q) (ri_act_plug (RIAParL Q # A) L)" unfolding ri_act_plug.simps
    by (rule ri_sc_par_left, fact sc_at, fact wf_at)
  have free_big: "a \<in> ri_proc_names (ri_act_plug (RIAParL Q # A) L)" unfolding ri_act_plug.simps ri_names_par by (rule UnI1, fact free_at)
  show ?thesis by (rule ri_barbI, fact pub_at, fact ctx_big, fact leaf_at, fact out_at, fact sc_big, fact free_big)
qed

lemma ri_barb_under_new:
  assumes hit_at: "ri_barb (G(n := Some K)) T P a" and pub_at: "a \<in> dom G"
    and fresh_at: "n \<notin> dom G" and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_barb G T (RIPNew n K P) a"
proof -
  from hit_at obtain A H U L where ctx_at: "ri_act_wf (G(n := Some K)) T A H U"
    and leaf_at: "ri_proc_wf H U L" and out_at: "ri_output_on a L" and sc_at: "ri_sc (G(n := Some K)) T P (ri_act_plug A L)"
    and free_at: "a \<in> ri_proc_names (ri_act_plug A L)" by (rule ri_barbE)
  have ctx_big: "ri_act_wf G T (RIANew n K # A) H U" by (rule ri_act_wf.ANew, fact fg, fact ft, fact fresh_at, fact ctx_at)
  have sc_big: "ri_sc G T (RIPNew n K P) (ri_act_plug (RIANew n K # A) L)" unfolding ri_act_plug.simps
    by (rule ri_sc.SCNew, fact fg, fact ft, fact fresh_at, fact sc_at)
  have ne_at: "a \<noteq> n" using pub_at fresh_at by blast
  have free_big: "a \<in> ri_proc_names (ri_act_plug (RIANew n K # A) L)" using free_at ne_at unfolding ri_act_plug.simps ri_names_new by simp
  show ?thesis by (rule ri_barbI, fact pub_at, fact ctx_big, fact leaf_at, fact out_at, fact sc_big, fact free_big)
qed

lemma ri_lts_output_barb:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge_at: "ri_lts k G T P l Q" and out_at: "ri_raw_output_on a l"
  shows "ri_barb G T P a"
  using edge_at out_at
proof (induction rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn then show ?case by simp
next
  case (LVOut G0 a0 D T0 v k0)
  have wf_at: "ri_proc_wf G0 T0 (RIPVOut a0 v)" by (rule ri_lts_ok_source, fact LVOut.hyps(3))
  have out_at: "ri_output_on a (RIPVOut a0 v :: 'd ri_proc)" using LVOut.prems unfolding ri_output_on_def by auto
  show ?case by (rule ri_barb_output, fact wf_at, fact out_at)
next
  case LNOut
  show ?case
    by (rule ri_barb_output, rule ri_lts_ok_source, fact LNOut.hyps(3), insert LNOut.prems, auto simp: ri_output_on_def)
next
  case LPar
  show ?case by (rule ri_barb_par_right, rule LPar.IH, fact LPar.prems, fact LPar.hyps(2))
next
  case (LRes G0 T0 n k0 K P0 l0 P1)
  have pub_at: "a \<in> dom G0" by (rule ri_raw_output_declared, rule ri_lts_ok_label, fact LRes.hyps(6), fact LRes.prems)
  show ?case by (rule ri_barb_under_new, rule LRes.IH, fact LRes.prems, fact pub_at, fact LRes.hyps(3), fact LRes.hyps(1), fact LRes.hyps(2))
next
  case (LOpen n G0 a0 k0 K T0 P0 P1)
  have pub_at: "a \<in> dom G0" by (rule ri_raw_output_declared, rule ri_lts_ok_label, fact LOpen.hyps(4), fact LOpen.prems)
  have inner_at: "ri_raw_output_on a (RIANOut a0 n :: 'd ri_action)" using LOpen.prems by simp
  have hit_at: "ri_barb (G0(n := Some K)) T0 P0 a" by (rule LOpen.IH, fact inner_at)
  note fin_at = ri_proc_wf_finite[OF ri_lts_ok_source[OF LOpen.hyps(4)]]
  show ?case by (rule ri_barb_under_new, fact hit_at, fact pub_at, fact LOpen.hyps(1), fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2])
next
  case LCong
  show ?case by (rule ri_barb_sc, rule ri_sc.SCSym, fact LCong.hyps(1), rule LCong.IH, fact LCong.prems)
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_barb_output_iff:
  "ri_barb G T P a \<longleftrightarrow> (\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T P l Q)"
  by (rule iffI, rule ri_barb_output_forward, assumption, elim exE conjE, rule ri_lts_output_barb, assumption, assumption)


section \<open>NWSS Barb Preservation\<close>

(* Source theory: RI_NWSS_Barb_Preservation (v1.1.0). Original body follows. *)

text \<open>Lift (B.74) through the actual chart and residual operations.
The reached defender observation is at the PRE-output state, not the
consumed derivative. No independent barb field is added to NWSS.\<close>
lemma ri_sem_value_output_barb:
  assumes step_at: "ri_nb_class_step k G H T X (RISNVOut u v) A"
  shows "ri_sem_barb G H T X u"
proof -
  from step_at obtain c P Q where ok_at: "ri_nb_ok G H T (RISNVOut u v)" and rep_at: "ri_config_rep G H T c P"
    and src_eq: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c (RISNVOut u v)) Q"
    unfolding ri_nb_class_step_def by (elim conjE exE)
  have ref_at: "u \<in> ri_refs G H" by (rule ri_nb_vout_mem, fact ok_at)
  show ?thesis unfolding src_eq
    by (rule ri_sem_barb_rep[THEN iffD2], fact rep_at, fact ref_at, rule ri_lts_output_barb,
        fact raw_at[unfolded ri_nb_realize.simps], simp)
qed

lemma ri_sem_name_output_barb:
  assumes step_at: "ri_nb_class_step k G H T X (RISNNOut u w) A"
  shows "ri_sem_barb G H T X u"
proof -
  from step_at obtain c P Q where ok_at: "ri_nb_ok G H T (RISNNOut u w)" and rep_at: "ri_config_rep G H T c P"
    and src_eq: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c (RISNNOut u w)) Q"
    unfolding ri_nb_class_step_def by (elim conjE exE)
  have ref_at: "u \<in> ri_refs G H" by (rule ri_nb_nout_mem(1), fact ok_at)
  show ?thesis unfolding src_eq
    by (rule ri_sem_barb_rep[THEN iffD2], fact rep_at, fact ref_at, rule ri_lts_output_barb,
        fact raw_at[unfolded ri_nb_realize.simps], simp)
qed

lemma ri_sem_bound_output_barb:
  assumes step_at: "ri_bout_class_step k G H T X u K a A"
  shows "ri_sem_barb G H T X u"
proof -
  from step_at obtain c P m Q where ref_at: "u \<in> ri_refs G H" and rep_at: "ri_config_rep G H T c P"
    and src_eq: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    unfolding ri_bout_class_step_def by (elim conjE exE)
  show ?thesis unfolding src_eq
    by (rule ri_sem_barb_rep[THEN iffD2], fact rep_at, fact ref_at, rule ri_lts_output_barb, fact raw_at, simp)
qed

lemma ri_sem_barb_enabled:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes hit_at: "ri_sem_barb G H T X u"
  shows "(\<exists>v A. ri_nb_class_step k G H T X (RISNVOut u v) A) \<or>
    (\<exists>w A. ri_nb_class_step k G H T X (RISNNOut u w) A) \<or>
    (\<exists>K C. ri_bout_res_step k G H T X u K C)"
proof -
  from hit_at obtain c P where ref_at: "u \<in> ri_refs G H" and rep_at: "ri_config_rep G H T c P"
    and src_eq: "X = ri_config_class G H T c P"
    and raw_hit: "ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
    unfolding ri_sem_barb_def by (elim conjE exE)
  have exists_at: "\<exists>l Q. ri_raw_output_on (ri_realize_ref c u) l \<and>
      ri_lts k (ri_chart_env G H c) T P l Q"
    by (rule ri_barb_output_forward, fact raw_hit)
  from exists_at obtain l Q where out_at: "ri_raw_output_on (ri_realize_ref c u) l"
    and edge_at: "ri_lts k (ri_chart_env G H c) T P l Q" by (elim exE conjE)
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact rep_at)
  have ref_eq: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u"
    by (rule ri_chart_ref_at, fact chart_at, fact ref_at)
  have label_at: "ri_action_wf (ri_chart_env G H c) T l" by (rule ri_lts_label, fact edge_at)
  show ?thesis
  proof (cases l)
    case RITau then show ?thesis using out_at by simp
  next
    case RIANIn then show ?thesis using out_at by simp
  next
    case RIADemand then show ?thesis using out_at by simp
  next
    case (RIAVOut a v)
    have name_eq: "a = ri_realize_ref c u" using out_at unfolding RIAVOut by simp
    have ok_at: "ri_nb_ok G H T (RISNVOut u v)" unfolding ri_nb_ok.simps
      by (fact label_at[unfolded RIAVOut name_eq ri_action_wf.simps ref_eq])
    have raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c (RISNVOut u v)) Q"
      unfolding ri_nb_realize.simps by (fact edge_at[unfolded RIAVOut name_eq])
    have st_at: "ri_nb_class_step k G H T X (RISNVOut u v) (ri_config_class G H T c Q)" unfolding src_eq
      by (rule ri_nb_class_step_intro[where l="RISNVOut u v", unfolded ri_nb_target.simps], fact rep_at, fact ok_at, fact raw_at)
    show ?thesis by (rule disjI1, rule exI[where x=v], rule exI, fact st_at)
  next
    case (RIANOut a b)
    have name_eq: "a = ri_realize_ref c u" using out_at unfolding RIANOut by simp
    note typed_at = label_at[unfolded RIANOut name_eq ri_action_wf.simps ref_eq]
    have obj_at: "b \<in> dom (ri_chart_env G H c)" by (fact typed_at[THEN conjunct2])
    have im_at: "b \<in> ri_realize_ref c ` ri_refs G H" by (fact obj_at[unfolded ri_chart_ref_image[symmetric]])
    from im_at obtain w where w_at: "w \<in> ri_refs G H" and obj_eq: "b = ri_realize_ref c w" by (elim imageE)
    have ok_at: "ri_nb_ok G H T (RISNNOut u w)" unfolding ri_nb_ok.simps by (rule conjI, fact typed_at[THEN conjunct1], fact w_at)
    have raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c (RISNNOut u w)) Q"
      unfolding ri_nb_realize.simps by (fact edge_at[unfolded RIANOut name_eq obj_eq])
    have st_at: "ri_nb_class_step k G H T X (RISNNOut u w) (ri_config_class G H T c Q)" unfolding src_eq
      by (rule ri_nb_class_step_intro[where l="RISNNOut u w", unfolded ri_nb_target.simps], fact rep_at, fact ok_at, fact raw_at)
    show ?thesis by (rule disjI2, rule disjI1, rule exI[where x=w], rule exI, fact st_at)
  next
    case (RIABOut a m K)
    have name_eq: "a = ri_realize_ref c u" using out_at unfolding RIABOut by simp
    have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact rep_at)
    have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact world_at)
    have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
    obtain h :: ri_handle where atom_at: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
    have fresh_at: "h \<notin> dom H" using atom_at by auto
    have raw_at: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
      by (fact edge_at[unfolded RIABOut name_eq])
    have st_at: "ri_bout_res_step k G H T X u K (ri_handle_res_class G H T K h (ri_config_class G (H(h := Some K)) T (c(h := m)) Q))"
      unfolding src_eq by (rule ri_bout_res_step_rep[THEN iffD2], fact rep_at, fact ref_at, fact fresh_at,
          rule exI[where x=m], rule exI[where x=Q], rule conjI, fact raw_at, rule refl)
    show ?thesis by (rule disjI2, rule disjI2, rule exI[where x=K], rule exI, fact st_at)
  qed
qed

lemma ri_sem_weak_barb_prepend:
  assumes path_at: "ri_sem_tau_star k G H T X Y" and hit_at: "ri_sem_weak_barb k G H T Y u"
  shows "ri_sem_weak_barb k G H T X u"
proof -
  from hit_at obtain Z where tail_at: "ri_sem_tau_star k G H T Y Z" and barb_at: "ri_sem_barb G H T Z u"
    unfolding ri_sem_weak_barb_def by (elim exE conjE)
  show ?thesis unfolding ri_sem_weak_barb_def by (rule exI[where x=Z], rule conjI, rule ri_sem_tau_star_trans, fact path_at, fact tail_at, fact barb_at)
qed

lemma ri_sem_weak_value_barb:
  assumes weak_at: "ri_sem_weak_out k G H T X (RISNVOut u v) A"
  shows "ri_sem_weak_barb k G H T X u"
proof -
  from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T X U" and edge_at: "ri_nb_class_step k G H T U (RISNVOut u v) V"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  show ?thesis unfolding ri_sem_weak_barb_def by (rule exI[where x=U], rule conjI, fact pre_at, rule ri_sem_value_output_barb, fact edge_at)
qed

lemma ri_sem_weak_name_barb:
  assumes weak_at: "ri_sem_weak_out k G H T X (RISNNOut u w) A"
  shows "ri_sem_weak_barb k G H T X u"
proof -
  from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T X U" and edge_at: "ri_nb_class_step k G H T U (RISNNOut u w) V"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  show ?thesis unfolding ri_sem_weak_barb_def by (rule exI[where x=U], rule conjI, fact pre_at, rule ri_sem_name_output_barb, fact edge_at)
qed

lemma ri_sem_weak_bound_barb:
  assumes weak_at: "ri_weak_bout_res k G H T X u K C"
  shows "ri_sem_weak_barb k G H T X u"
proof -
  from weak_at obtain a A where open_step: "ri_weak_bout_at k G H T X u K a A" unfolding ri_weak_bout_res_def by (elim exE conjE)
  from open_step obtain U V where pre_at: "ri_sem_tau_star k G H T X U" and edge_at: "ri_bout_class_step k G H T U u K a V"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  show ?thesis unfolding ri_sem_weak_barb_def by (rule exI[where x=U], rule conjI, fact pre_at, rule ri_sem_bound_output_barb, fact edge_at)
qed

lemma ri_nwss_barb_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y" and hit_at: "ri_sem_barb G H T X u"
  shows "ri_sem_weak_barb k G H T Y u"
proof -
  from ri_sem_barb_enabled[OF hit_at, where k=k] show ?thesis
  proof (elim disjE exE)
    fix v A assume step_at: "ri_nb_class_step k G H T X (RISNVOut u v) A"
    have label_at: "ri_sem_output_label (RISNVOut u v)" by simp
    obtain B where weak_at: "ri_sem_weak_out k G H T Y (RISNVOut u v) B"
      using ri_nwss_out_match[OF family_at rel_at label_at step_at] by (elim exE conjE)
    show ?thesis by (rule ri_sem_weak_value_barb, fact weak_at)
  next
    fix w A assume step_at: "ri_nb_class_step k G H T X (RISNNOut u w) A"
    have label_at: "ri_sem_output_label (RISNNOut u w)" by simp
    obtain B where weak_at: "ri_sem_weak_out k G H T Y (RISNNOut u w) B"
      using ri_nwss_out_match[OF family_at rel_at label_at step_at] by (elim exE conjE)
    show ?thesis by (rule ri_sem_weak_name_barb, fact weak_at)
  next
    fix K C assume step_at: "ri_bout_res_step k G H T X u K C"
    have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
    have world_at: "ri_world_wf G H T" by (rule ri_config_carrier_world, fact xc)
    have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact world_at)
    have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
    obtain a :: ri_handle where atom_at: "atom a \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
    have fresh_at: "a \<notin> dom H" using atom_at by auto
    obtain D where weak_at: "ri_weak_bout_res k G H T Y u K D"
      using ri_nwss_bout_match[OF family_at rel_at step_at fresh_at] by (elim exE conjE)
    show ?thesis by (rule ri_sem_weak_bound_barb, fact weak_at)
  qed
qed

lemma ri_nwss_weak_barb_forward:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y" and hit_at: "ri_sem_weak_barb k G H T X u"
  shows "ri_sem_weak_barb k G H T Y u"
proof -
  from hit_at obtain A where path_at: "ri_sem_tau_star k G H T X A" and barb_at: "ri_sem_barb G H T A u"
    unfolding ri_sem_weak_barb_def by (elim exE conjE)
  obtain B where path_def: "ri_sem_tau_star k G H T Y B" and rel_end: "R G H T A B"
    using ri_nwss_tau_star_match[OF family_at rel_at path_at] by (elim exE conjE)
  have hit_def: "ri_sem_weak_barb k G H T B u" by (rule ri_nwss_barb_match, fact family_at, fact rel_end, fact barb_at)
  show ?thesis by (rule ri_sem_weak_barb_prepend, fact path_def, fact hit_def)
qed

lemma ri_nwss_weak_barb_iff:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
  shows "ri_sem_weak_barb k G H T X u \<longleftrightarrow> ri_sem_weak_barb k G H T Y u"
proof (rule iffI)
  assume hit_at: "ri_sem_weak_barb k G H T X u"
  show "ri_sem_weak_barb k G H T Y u" by (rule ri_nwss_weak_barb_forward, fact family_at, fact rel_at, fact hit_at)
next
  assume hit_at: "ri_sem_weak_barb k G H T Y u"
  have reverse_at: "R G H T Y X" by (rule ri_nwss_parts(3), fact family_at, fact rel_at)
  show "ri_sem_weak_barb k G H T X u" by (rule ri_nwss_weak_barb_forward, fact family_at, fact reverse_at, fact hit_at)
qed

lemma ri_nwss_equiv_weak_barb_iff:
  assumes rel_at: "ri_nwss_equiv k G H T X Y"
  shows "ri_sem_weak_barb k G H T X u \<longleftrightarrow> ri_sem_weak_barb k G H T Y u"
  by (rule ri_nwss_weak_barb_iff, rule ri_nwss_equiv_is_nwss, fact rel_at)

end
