theory RI_Semantic_Tau
  imports RI_Semantic_Barbs
begin

text \<open>The reflexive transitive closure is restricted to configurations
of the indexed world. On that carrier this is exactly FV157 Weak-Actions.\<close>
abbreviation ri_sem_tau where
  "ri_sem_tau k G H T \<equiv> (\<lambda>X Y. ri_nb_class_step k G H T X RISNTau Y)"

definition ri_sem_tau_star :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_sem_tau_star k G H T X Y \<longleftrightarrow> X \<in> ri_config_carrier G H T \<and> rtranclp (ri_sem_tau k G H T) X Y"

lemma ri_nb_class_carriers:
  assumes step_at: "ri_nb_class_step k G H T X l Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H (ri_nb_target G H T l)"
proof -
  from step_at obtain c P Q where ok_at: "ri_nb_ok G H T l" and rep_at: "ri_config_rep G H T c P"
    and x_eq: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c l) Q"
    and y_eq: "Y = ri_config_class G H (ri_nb_target G H T l) c Q"
    unfolding ri_nb_class_step_def by (elim conjE exE)
  show "X \<in> ri_config_carrier G H T" unfolding x_eq by (rule ri_config_class_member, fact rep_at)
  show "Y \<in> ri_config_carrier G H (ri_nb_target G H T l)"
    unfolding y_eq by (rule ri_config_class_member, rule ri_nb_endpoint, fact rep_at, fact ok_at, fact raw_at)
qed

lemma ri_sem_tau_star_refl:
  "X \<in> ri_config_carrier G H T \<Longrightarrow> ri_sem_tau_star k G H T X X"
  unfolding ri_sem_tau_star_def by (rule conjI, assumption, rule rtranclp.rtrancl_refl)

lemma ri_sem_tau_star_one:
  assumes step_at: "ri_sem_tau k G H T X Y"
  shows "ri_sem_tau_star k G H T X Y"
  unfolding ri_sem_tau_star_def
  by (rule conjI, rule ri_nb_class_carriers(1), fact step_at,
      rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, fact step_at)

lemma ri_sem_tau_star_trans:
  assumes first_at: "ri_sem_tau_star k G H T X Y" and second_at: "ri_sem_tau_star k G H T Y Z"
  shows "ri_sem_tau_star k G H T X Z"
  unfolding ri_sem_tau_star_def
  by (rule conjI, fact first_at[unfolded ri_sem_tau_star_def, THEN conjunct1],
      rule rtranclp_trans, fact first_at[unfolded ri_sem_tau_star_def, THEN conjunct2],
      fact second_at[unfolded ri_sem_tau_star_def, THEN conjunct2])

lemma ri_sem_tau_star_carriers:
  assumes path_at: "ri_sem_tau_star k G H T X Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H T"
proof -
  show src_at: "X \<in> ri_config_carrier G H T" by (fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct1])
  have run_at: "rtranclp (ri_sem_tau k G H T) X Y" by (fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from run_at show "Y \<in> ri_config_carrier G H T"
  proof (induction rule: rtranclp_induct)
    case base
    show ?case by (fact src_at)
  next
    case (step A B)
    have endpoint_at: "B \<in> ri_config_carrier G H (ri_nb_target G H T RISNTau)"
      by (rule ri_nb_class_carriers(2), fact step.hyps(2))
    show ?case by (fact endpoint_at[unfolded ri_nb_target.simps])
  qed
qed

lemma ri_sem_tau_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P"
  shows "ri_sem_tau k G H T (ri_config_class G H T c P) Y \<longleftrightarrow>
    (\<exists>Q. ri_red k (ri_chart_env G H c) T P Q \<and> Y = ri_config_class G H T c Q)"
proof -
  have ok_at: "ri_nb_ok G H T RISNTau" unfolding ri_nb_ok.simps by (rule TrueI)
  have eq_at: "ri_sem_tau k G H T (ri_config_class G H T c P) Y \<longleftrightarrow>
    (\<exists>Q. ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c RISNTau) Q \<and>
      Y = ri_config_class G H (ri_nb_target G H T RISNTau) c Q)"
    by (rule ri_nb_class_step_rep, fact rep_at, fact ok_at)
  show ?thesis by (fact eq_at[unfolded ri_nb_realize.simps ri_nb_target.simps ri_lts_tau_iff])
qed

lemma ri_sem_tau_star_raw_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and run_at: "rtranclp (ri_sem_tau k G H T) (ri_config_class G H T c P) Y"
  shows "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> ri_config_rep G H T c Q \<and> Y = ri_config_class G H T c Q"
  using run_at
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule conjI, fact rep_at, rule refl)
next
  case (step U V)
  from step.IH obtain Q where prefix_at: "ri_red_star k (ri_chart_env G H c) T P Q"
    and rep_mid: "ri_config_rep G H T c Q" and mid_eq: "U = ri_config_class G H T c Q" by (elim exE conjE)
  have ex_at: "\<exists>R. ri_red k (ri_chart_env G H c) T Q R \<and> V = ri_config_class G H T c R"
    by (rule ri_sem_tau_rep[THEN iffD1], fact rep_mid, fact step.hyps(2)[unfolded mid_eq])
  from ex_at obtain R where edge_at: "ri_red k (ri_chart_env G H c) T Q R"
    and end_eq: "V = ri_config_class G H T c R" by (elim exE conjE)
  have rep_end: "ri_config_rep G H T c R" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep_mid, rule conjI, rule ri_config_rep_chart, fact rep_mid, rule ri_red_subject, fact edge_at)
  show ?case by (rule exI[where x=R], rule conjI, rule rtranclp.rtrancl_into_rtrancl, fact prefix_at, fact edge_at,
      rule conjI, fact rep_end, fact end_eq)
qed

lemma ri_sem_tau_star_raw_reverse:
  fixes G :: "'d::fs ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and run_at: "ri_red_star k (ri_chart_env G H c) T P Q"
  shows "ri_sem_tau_star k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  using run_at
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule ri_sem_tau_star_refl, rule ri_config_class_member, fact rep_at)
next
  case (step U V)
  have rep_mid: "ri_config_rep G H T c U" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep_at, rule conjI, rule ri_config_rep_chart, fact rep_at,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact rep_at, fact step.hyps(1))
  have edge_at: "ri_sem_tau k G H T (ri_config_class G H T c U) (ri_config_class G H T c V)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact rep_mid, rule exI[where x=V], rule conjI, fact step.hyps(2), rule refl)
  show ?case by (rule ri_sem_tau_star_trans, fact step.IH, rule ri_sem_tau_star_one, fact edge_at)
qed

lemma ri_sem_tau_star_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P"
  shows "ri_sem_tau_star k G H T (ri_config_class G H T c P) Y \<longleftrightarrow>
    (\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> Y = ri_config_class G H T c Q)"
proof (rule iffI)
  assume path_at: "ri_sem_tau_star k G H T (ri_config_class G H T c P) Y"
  have ex_at: "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> ri_config_rep G H T c Q \<and> Y = ri_config_class G H T c Q"
    by (rule ri_sem_tau_star_raw_forward, fact rep_at, fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from ex_at obtain Q where run_at: "ri_red_star k (ri_chart_env G H c) T P Q"
    and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  show "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> Y = ri_config_class G H T c Q"
    by (rule exI[where x=Q], rule conjI, fact run_at, fact end_eq)
next
  assume ex_at: "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> Y = ri_config_class G H T c Q"
  from ex_at obtain Q where run_at: "ri_red_star k (ri_chart_env G H c) T P Q" and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  show "ri_sem_tau_star k G H T (ri_config_class G H T c P) Y" unfolding end_eq
    by (rule ri_sem_tau_star_raw_reverse, fact rep_at, fact run_at)
qed

text \<open>Transport actual finite tau paths, retaining the chosen source action.
The induction is on the original semantic path, not on reachability in a
new auxiliary relation.\<close>
lemma ri_sem_tau_world_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes act_at: "ri_world_action G H T J L f g X U" and path_at: "ri_sem_tau_star k G H T X Y"
  shows "\<exists>V. ri_sem_tau_star k J L T U V \<and> ri_world_action G H T J L f g Y V"
proof -
  have run_at: "rtranclp (ri_sem_tau k G H T) X Y" by (fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from run_at show ?thesis
  proof (induction rule: rtranclp_induct)
    case base
    show ?case by (rule exI[where x=U], rule conjI, rule ri_sem_tau_star_refl, rule ri_world_action_target, fact act_at, fact act_at)
  next
    case (step A B)
    from step.IH obtain C where prefix_at: "ri_sem_tau_star k J L T U C"
      and act_mid: "ri_world_action G H T J L f g A C" by (elim exE conjE)
    have raw_ex: "\<exists>D. ri_nb_class_step k J L T C (ri_nb_move f g RISNTau) D \<and>
        ri_world_action G H (ri_nb_target G H T RISNTau) J L f g B D"
      by (rule ri_nb_class_step_world, fact act_mid, fact step.hyps(2))
    have ex_at: "\<exists>D. ri_sem_tau k J L T C D \<and> ri_world_action G H T J L f g B D"
      by (fact raw_ex[unfolded ri_nb_move.simps ri_nb_target.simps])
    from ex_at obtain D where edge_at: "ri_sem_tau k J L T C D" and act_end: "ri_world_action G H T J L f g B D" by (elim exE conjE)
    show ?case by (rule exI[where x=D], rule conjI, rule ri_sem_tau_star_trans, fact prefix_at, rule ri_sem_tau_star_one, fact edge_at, fact act_end)
  qed
qed

lemma ri_sem_tau_world_iff:
  assumes source_act: "ri_world_action G H T J L f g X U" and target_act: "ri_world_action G H T J L f g Y V"
  shows "ri_sem_tau_star k G H T X Y \<longleftrightarrow> ri_sem_tau_star k J L T U V"
proof (rule iffI)
  assume path_at: "ri_sem_tau_star k G H T X Y"
  have ex_at: "\<exists>Z. ri_sem_tau_star k J L T U Z \<and> ri_world_action G H T J L f g Y Z"
    by (rule ri_sem_tau_world_forward, fact source_act, fact path_at)
  from ex_at obtain Z where path_end: "ri_sem_tau_star k J L T U Z" and act_end: "ri_world_action G H T J L f g Y Z" by (elim exE conjE)
  have eq_at: "Z = V" by (rule ri_world_action_unique, fact act_end, fact target_act)
  show "ri_sem_tau_star k J L T U V" by (fact path_end[unfolded eq_at])
next
  assume path_at: "ri_sem_tau_star k J L T U V"
  let ?f = "inv_into (dom G) f"
  let ?g = "inv_into (dom H) g"
  have source_inv: "ri_world_action J L T G H ?f ?g U X" by (rule ri_world_action_inverse, fact source_act)
  have target_inv: "ri_world_action J L T G H ?f ?g V Y" by (rule ri_world_action_inverse, fact target_act)
  have ex_at: "\<exists>Z. ri_sem_tau_star k G H T X Z \<and> ri_world_action J L T G H ?f ?g V Z"
    by (rule ri_sem_tau_world_forward, fact source_inv, fact path_at)
  from ex_at obtain Z where path_end: "ri_sem_tau_star k G H T X Z" and act_end: "ri_world_action J L T G H ?f ?g V Z" by (elim exE conjE)
  have eq_at: "Z = Y" by (rule ri_world_action_unique, fact act_end, fact target_inv)
  show "ri_sem_tau_star k G H T X Y" by (fact path_end[unfolded eq_at])
qed

end
