theory RI_Semantic_Weak_Output
  imports RI_Semantic_Tau
begin

text \<open>FV157 Weak-Actions. Only value and known-name outputs are weak
nonbinding visible actions. Demand and name inputs are environmental
challenges, not weak input matching.\<close>
fun ri_sem_output_label :: "ri_sem_nb \<Rightarrow> bool" where
  "ri_sem_output_label RISNTau = False"
| "ri_sem_output_label (RISNVOut u v) = True"
| "ri_sem_output_label (RISNNOut u w) = True"
| "ri_sem_output_label (RISNDemand d) = False"

lemma ri_sem_output_target:
  assumes label_at: "ri_sem_output_label l"
  shows "ri_nb_target G H T l = T"
  using label_at by (cases l) simp_all

definition ri_sem_weak_out :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_sem_nb \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_sem_weak_out k G H T X l Y \<longleftrightarrow> ri_sem_output_label l \<and>
    (\<exists>A B. ri_sem_tau_star k G H T X A \<and> ri_nb_class_step k G H T A l B \<and> ri_sem_tau_star k G H T B Y)"

lemma ri_sem_weak_out_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and label_at: "ri_sem_output_label l"
    and ok_at: "ri_nb_ok G H T l"
  shows "ri_sem_weak_out k G H T (ri_config_class G H T c P) l Y \<longleftrightarrow>
    (\<exists>A B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B \<and>
      ri_red_star k (ri_chart_env G H c) T B Q \<and> Y = ri_config_class G H T c Q)"
proof -
  have target_eq: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact label_at)
  show ?thesis
  proof (rule iffI)
    assume weak_at: "ri_sem_weak_out k G H T (ri_config_class G H T c P) l Y"
    from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T (ri_config_class G H T c P) U"
      and visible_at: "ri_nb_class_step k G H T U l V" and post_at: "ri_sem_tau_star k G H T V Y"
      unfolding ri_sem_weak_out_def by (elim exE conjE)
    have ex_pre: "\<exists>A. ri_red_star k (ri_chart_env G H c) T P A \<and> ri_config_rep G H T c A \<and> U = ri_config_class G H T c A"
      by (rule ri_sem_tau_star_raw_forward, fact rep_at, fact pre_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
    from ex_pre obtain A where raw_pre: "ri_red_star k (ri_chart_env G H c) T P A" and rep_mid: "ri_config_rep G H T c A"
      and mid_eq: "U = ri_config_class G H T c A" by (elim exE conjE)
    have ex_vis: "\<exists>B. ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B \<and> V = ri_config_class G H (ri_nb_target G H T l) c B"
      by (rule ri_nb_class_step_rep[THEN iffD1], fact rep_mid, fact ok_at, fact visible_at[unfolded mid_eq])
    from ex_vis obtain B where raw_vis: "ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B"
      and vis_eq: "V = ri_config_class G H (ri_nb_target G H T l) c B" by (elim exE conjE)
    have rep_post_raw: "ri_config_rep G H (ri_nb_target G H T l) c B" by (rule ri_nb_endpoint, fact rep_mid, fact ok_at, fact raw_vis)
    have rep_post: "ri_config_rep G H T c B" by (fact rep_post_raw[unfolded target_eq])
    have ex_post: "\<exists>Q. ri_red_star k (ri_chart_env G H c) T B Q \<and> Y = ri_config_class G H T c Q"
      by (rule ri_sem_tau_star_rep[THEN iffD1], fact rep_post, fact post_at[unfolded vis_eq target_eq])
    from ex_post obtain Q where raw_post: "ri_red_star k (ri_chart_env G H c) T B Q"
      and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
    show "\<exists>A B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B \<and>
      ri_red_star k (ri_chart_env G H c) T B Q \<and> Y = ri_config_class G H T c Q"
      by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Q], rule conjI, fact raw_pre,
          rule conjI, fact raw_vis, rule conjI, fact raw_post, fact end_eq)
  next
    assume ex_at: "\<exists>A B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B \<and>
      ri_red_star k (ri_chart_env G H c) T B Q \<and> Y = ri_config_class G H T c Q"
    from ex_at obtain A B Q where raw_pre: "ri_red_star k (ri_chart_env G H c) T P A"
      and raw_vis: "ri_lts k (ri_chart_env G H c) T A (ri_nb_realize c l) B"
      and raw_post: "ri_red_star k (ri_chart_env G H c) T B Q" and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
    have rep_mid: "ri_config_rep G H T c A" unfolding ri_config_rep_def
      by (rule conjI, rule ri_config_rep_world, fact rep_at, rule conjI, rule ri_config_rep_chart, fact rep_at,
          rule ri_red_star_subject, rule ri_config_rep_proc, fact rep_at, fact raw_pre)
    have rep_post_raw: "ri_config_rep G H (ri_nb_target G H T l) c B" by (rule ri_nb_endpoint, fact rep_mid, fact ok_at, fact raw_vis)
    have rep_post: "ri_config_rep G H T c B" by (fact rep_post_raw[unfolded target_eq])
    have visible_raw: "ri_nb_class_step k G H T (ri_config_class G H T c A) l (ri_config_class G H (ri_nb_target G H T l) c B)"
      by (rule ri_nb_class_step_intro, fact rep_mid, fact ok_at, fact raw_vis)
    show "ri_sem_weak_out k G H T (ri_config_class G H T c P) l Y" unfolding ri_sem_weak_out_def end_eq
      by (rule conjI, fact label_at, rule exI[where x="ri_config_class G H T c A"], rule exI[where x="ri_config_class G H T c B"],
          rule conjI, rule ri_sem_tau_star_raw_reverse, fact rep_at, fact raw_pre,
          rule conjI, fact visible_raw[unfolded target_eq], rule ri_sem_tau_star_raw_reverse, fact rep_post, fact raw_post)
  qed
qed

definition ri_sem_weak_barb :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> bool" where
  "ri_sem_weak_barb k G H T X u \<longleftrightarrow> (\<exists>Y. ri_sem_tau_star k G H T X Y \<and> ri_sem_barb G H T Y u)"

lemma ri_sem_weak_barb_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H"
  shows "ri_sem_weak_barb k G H T (ri_config_class G H T c P) u \<longleftrightarrow> ri_weak_barb k (ri_chart_env G H c) T P (ri_realize_ref c u)"
proof (rule iffI)
  assume weak_at: "ri_sem_weak_barb k G H T (ri_config_class G H T c P) u"
  from weak_at obtain Y where path_at: "ri_sem_tau_star k G H T (ri_config_class G H T c P) Y"
    and hit_at: "ri_sem_barb G H T Y u" unfolding ri_sem_weak_barb_def by (elim exE conjE)
  have ex_at: "\<exists>Q. ri_red_star k (ri_chart_env G H c) T P Q \<and> ri_config_rep G H T c Q \<and> Y = ri_config_class G H T c Q"
    by (rule ri_sem_tau_star_raw_forward, fact rep_at, fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from ex_at obtain Q where raw_at: "ri_red_star k (ri_chart_env G H c) T P Q" and rep_end: "ri_config_rep G H T c Q"
    and end_eq: "Y = ri_config_class G H T c Q" by (elim exE conjE)
  have raw_hit: "ri_barb (ri_chart_env G H c) T Q (ri_realize_ref c u)"
    by (rule ri_sem_barb_rep[THEN iffD1], fact rep_end, fact ref_at, fact hit_at[unfolded end_eq])
  show "ri_weak_barb k (ri_chart_env G H c) T P (ri_realize_ref c u)" unfolding ri_weak_barb_def
    by (rule exI[where x=Q], rule conjI, fact raw_at, fact raw_hit)
next
  assume weak_at: "ri_weak_barb k (ri_chart_env G H c) T P (ri_realize_ref c u)"
  from weak_at obtain Q where raw_at: "ri_red_star k (ri_chart_env G H c) T P Q"
    and raw_hit: "ri_barb (ri_chart_env G H c) T Q (ri_realize_ref c u)" unfolding ri_weak_barb_def by (elim exE conjE)
  have rep_end: "ri_config_rep G H T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep_at, rule conjI, rule ri_config_rep_chart, fact rep_at,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact rep_at, fact raw_at)
  show "ri_sem_weak_barb k G H T (ri_config_class G H T c P) u" unfolding ri_sem_weak_barb_def
    by (rule exI[where x="ri_config_class G H T c Q"], rule conjI, rule ri_sem_tau_star_raw_reverse, fact rep_at, fact raw_at,
        rule ri_sem_barb_rep[THEN iffD2], fact rep_end, fact ref_at, fact raw_hit)
qed

end
