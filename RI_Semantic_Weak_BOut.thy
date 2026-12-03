theory RI_Semantic_Weak_BOut
  imports RI_Semantic_Weak_Output
begin

text \<open>The post-tau segment runs in the extended handle world. The
binder coordinate is retained through the post-path and only then
abstracted. Alpha conversion transports that very path.\<close>
definition ri_weak_bout_at :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow> ri_handle \<Rightarrow> 'd ri_conf_class \<Rightarrow> bool" where
  "ri_weak_bout_at k G H T X u K a Y \<longleftrightarrow>
    (\<exists>A B. ri_sem_tau_star k G H T X A \<and> ri_bout_class_step k G H T A u K a B \<and>
      ri_sem_tau_star k G (H(a := Some K)) T B Y)"

lemma ri_weak_bout_at_parts:
  assumes weak_at: "ri_weak_bout_at k G H T X u K a Y"
  shows "a \<notin> dom H" "Y \<in> ri_config_carrier G (H(a := Some K)) T"
proof -
  from weak_at obtain A B where visible_at: "ri_bout_class_step k G H T A u K a B"
    and post_at: "ri_sem_tau_star k G (H(a := Some K)) T B Y" unfolding ri_weak_bout_at_def by (elim exE conjE)
  show "a \<notin> dom H" by (fact visible_at[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  show "Y \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_sem_tau_star_carriers(2), fact post_at)
qed

lemma ri_weak_bout_at_alpha:
  fixes G :: "'d::fs ri_nctx"
  assumes weak_at: "ri_weak_bout_at k G H T X u K a Y" and alpha_at: "ri_handle_res_alpha G H T K a Y b Z"
  shows "ri_weak_bout_at k G H T X u K b Z"
proof -
  from weak_at obtain A B where pre_at: "ri_sem_tau_star k G H T X A" and visible_at: "ri_bout_class_step k G H T A u K a B"
    and post_at: "ri_sem_tau_star k G (H(a := Some K)) T B Y" unfolding ri_weak_bout_at_def by (elim exE conjE)
  have fresh_a: "a \<notin> dom H" by (rule ri_handle_res_alpha_parts(1), fact alpha_at)
  have fresh_b: "b \<notin> dom H" by (rule ri_handle_res_alpha_parts(2), fact alpha_at)
  have act_end: "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) Y Z"
    by (rule ri_handle_res_alpha_parts(3), fact alpha_at)
  have ex_mid: "\<exists>V. ri_handle_res_alpha G H T K a B b V"
    by (rule ri_handle_res_alpha_total, fact fresh_a, fact fresh_b, rule ri_bout_class_target, fact visible_at)
  from ex_mid obtain V where alpha_mid: "ri_handle_res_alpha G H T K a B b V" by (elim exE)
  have act_mid: "ri_world_action G (H(a := Some K)) T G (H(b := Some K)) id (ri_single_move a b) B V"
    by (rule ri_handle_res_alpha_parts(3), fact alpha_mid)
  have visible_new: "ri_bout_class_step k G H T A u K b V" by (rule ri_bout_class_alpha, fact visible_at, fact alpha_mid)
  have post_new: "ri_sem_tau_star k G (H(b := Some K)) T V Z" by (rule ri_sem_tau_world_iff[THEN iffD1], fact act_mid, fact act_end, fact post_at)
  show ?thesis unfolding ri_weak_bout_at_def
    by (rule exI[where x=A], rule exI[where x=V], rule conjI, fact pre_at, rule conjI, fact visible_new, fact post_new)
qed

definition ri_weak_bout_res :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow>
    'd ri_conf_class \<Rightarrow> ri_reference \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_handle_res_class_type \<Rightarrow> bool" where
  "ri_weak_bout_res k G H T X u K C \<longleftrightarrow>
    (\<exists>a Y. ri_weak_bout_at k G H T X u K a Y \<and> C = ri_handle_res_class G H T K a Y)"

lemma ri_weak_bout_res_target:
  assumes weak_at: "ri_weak_bout_res k G H T X u K C"
  shows "C \<in> ri_handle_res_carrier G H T K"
proof -
  from weak_at obtain a Y where raw_at: "ri_weak_bout_at k G H T X u K a Y" and cls_eq: "C = ri_handle_res_class G H T K a Y"
    unfolding ri_weak_bout_res_def by (elim exE conjE)
  show ?thesis unfolding cls_eq by (rule ri_handle_res_carrier_intro, rule ri_weak_bout_at_parts(1), fact raw_at, rule ri_weak_bout_at_parts(2), fact raw_at)
qed

lemma ri_weak_bout_res_open_iff:
  assumes carrier_at: "C \<in> ri_handle_res_carrier G H T K" and open_at: "ri_handle_res_open G H T K C b Z"
  shows "ri_weak_bout_res k G H T X u K C \<longleftrightarrow> ri_weak_bout_at k G H T X u K b Z"
proof (rule iffI)
  assume weak_at: "ri_weak_bout_res k G H T X u K C"
  from weak_at obtain a Y where raw_at: "ri_weak_bout_at k G H T X u K a Y" and cls_eq: "C = ri_handle_res_class G H T K a Y"
    unfolding ri_weak_bout_res_def by (elim exE conjE)
  have alpha_at: "ri_handle_res_alpha G H T K a Y b Z" by (fact open_at[unfolded cls_eq ri_handle_res_open_rep])
  show "ri_weak_bout_at k G H T X u K b Z" by (rule ri_weak_bout_at_alpha, fact raw_at, fact alpha_at)
next
  assume weak_at: "ri_weak_bout_at k G H T X u K b Z"
  have cls_eq: "C = ri_handle_res_class G H T K b Z" by (rule ri_handle_res_open_data(3), fact carrier_at, fact open_at)
  show "ri_weak_bout_res k G H T X u K C" unfolding ri_weak_bout_res_def cls_eq
    by (rule exI[where x=b], rule exI[where x=Z], rule conjI, fact weak_at, rule refl)
qed

lemma ri_bout_res_is_weak:
  assumes step_at: "ri_bout_res_step k G H T X u K C"
  shows "ri_weak_bout_res k G H T X u K C"
proof -
  from step_at obtain a Y where raw_at: "ri_bout_class_step k G H T X u K a Y" and cls_eq: "C = ri_handle_res_class G H T K a Y"
    unfolding ri_bout_res_step_def by (elim exE conjE)
  from raw_at obtain c P where rep_at: "ri_config_rep G H T c P" and src_eq: "X = ri_config_class G H T c P"
    unfolding ri_bout_class_step_def by (elim exE conjE)
  have src_carrier: "X \<in> ri_config_carrier G H T" unfolding src_eq by (rule ri_config_class_member, fact rep_at)
  have target_carrier: "Y \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_bout_class_target, fact raw_at)
  have weak_at: "ri_weak_bout_at k G H T X u K a Y" unfolding ri_weak_bout_at_def
    by (rule exI[where x=X], rule exI[where x=Y], rule conjI, rule ri_sem_tau_star_refl, fact src_carrier,
        rule conjI, fact raw_at, rule ri_sem_tau_star_refl, fact target_carrier)
  show ?thesis unfolding ri_weak_bout_res_def cls_eq
    by (rule exI[where x=a], rule exI[where x=Y], rule conjI, fact weak_at, rule refl)
qed

lemma ri_weak_bout_at_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes rep_at: "ri_config_rep G H T c P" and ref_at: "u \<in> ri_refs G H" and fresh_at: "a \<notin> dom H"
  shows "ri_weak_bout_at k G H T (ri_config_class G H T c P) u K a Y \<longleftrightarrow>
    (\<exists>A m B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B \<and>
      ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q \<and>
      Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q)"
proof (rule iffI)
  assume weak_at: "ri_weak_bout_at k G H T (ri_config_class G H T c P) u K a Y"
  from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T (ri_config_class G H T c P) U"
    and visible_at: "ri_bout_class_step k G H T U u K a V" and post_at: "ri_sem_tau_star k G (H(a := Some K)) T V Y"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  have ex_pre: "\<exists>A. ri_red_star k (ri_chart_env G H c) T P A \<and> ri_config_rep G H T c A \<and> U = ri_config_class G H T c A"
    by (rule ri_sem_tau_star_raw_forward, fact rep_at, fact pre_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from ex_pre obtain A where raw_pre: "ri_red_star k (ri_chart_env G H c) T P A" and rep_mid: "ri_config_rep G H T c A"
    and mid_eq: "U = ri_config_class G H T c A" by (elim exE conjE)
  have ex_vis: "\<exists>m B. ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B \<and>
    V = ri_config_class G (H(a := Some K)) T (c(a := m)) B"
    by (rule ri_bout_class_step_rep[THEN iffD1], fact rep_mid, fact ref_at, fact fresh_at, fact visible_at[unfolded mid_eq])
  from ex_vis obtain m B where raw_vis: "ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B"
    and vis_eq: "V = ri_config_class G (H(a := Some K)) T (c(a := m)) B" by (elim exE conjE)
  have rep_post: "ri_config_rep G (H(a := Some K)) T (c(a := m)) B" by (rule ri_bout_endpoint, fact rep_mid, fact fresh_at, fact raw_vis)
  have ex_post: "\<exists>Q. ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q \<and>
    Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q"
    by (rule ri_sem_tau_star_rep[THEN iffD1], fact rep_post, fact post_at[unfolded vis_eq])
  from ex_post obtain Q where raw_post: "ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q"
    and end_eq: "Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q" by (elim exE conjE)
  show "\<exists>A m B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B \<and>
      ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q \<and>
      Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q"
    by (rule exI[where x=A], rule exI[where x=m], rule exI[where x=B], rule exI[where x=Q],
        rule conjI, fact raw_pre, rule conjI, fact raw_vis, rule conjI, fact raw_post, fact end_eq)
next
  assume ex_at: "\<exists>A m B Q. ri_red_star k (ri_chart_env G H c) T P A \<and>
      ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B \<and>
      ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q \<and>
      Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q"
  from ex_at obtain A m B Q where raw_pre: "ri_red_star k (ri_chart_env G H c) T P A"
    and raw_vis: "ri_lts k (ri_chart_env G H c) T A (RIABOut (ri_realize_ref c u) m K) B"
    and raw_post: "ri_red_star k (ri_chart_env G (H(a := Some K)) (c(a := m))) T B Q"
    and end_eq: "Y = ri_config_class G (H(a := Some K)) T (c(a := m)) Q" by (elim exE conjE)
  have rep_mid: "ri_config_rep G H T c A" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact rep_at, rule conjI, rule ri_config_rep_chart, fact rep_at,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact rep_at, fact raw_pre)
  have rep_post: "ri_config_rep G (H(a := Some K)) T (c(a := m)) B" by (rule ri_bout_endpoint, fact rep_mid, fact fresh_at, fact raw_vis)
  have visible_at: "ri_bout_class_step k G H T (ri_config_class G H T c A) u K a (ri_config_class G (H(a := Some K)) T (c(a := m)) B)"
    by (rule ri_bout_class_step_rep[THEN iffD2], fact rep_mid, fact ref_at, fact fresh_at, rule exI[where x=m], rule exI[where x=B], rule conjI, fact raw_vis, rule refl)
  show "ri_weak_bout_at k G H T (ri_config_class G H T c P) u K a Y" unfolding ri_weak_bout_at_def end_eq
    by (rule exI[where x="ri_config_class G H T c A"], rule exI[where x="ri_config_class G (H(a := Some K)) T (c(a := m)) B"],
        rule conjI, rule ri_sem_tau_star_raw_reverse, fact rep_at, fact raw_pre, rule conjI, fact visible_at,
        rule ri_sem_tau_star_raw_reverse, fact rep_post, fact raw_post)
qed

end
