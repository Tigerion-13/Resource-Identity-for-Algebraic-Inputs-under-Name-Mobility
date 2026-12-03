theory RI_Causal_Local_Progress
  imports RI_Causal_Complete_Tau RI_NWSS_Finite_Unary
begin

lemma ri_causal_local_tau_match:
  assumes child_obs: "ri_nwss_obligations k R G H T X Y"
    and step_at: "ri_sem_tau k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B"
proof -
  have tau_at: "ri_nwss_tau_at k R G H T X Y"
    by (rule ri_nwss_obligations_parts(1), fact child_obs)
  have all_at: "\<forall>A. ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (fact tau_at[unfolded ri_nwss_tau_at_def])
  have impl_at: "ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (rule all_at[THEN spec])
  show ?thesis by (rule mp, fact impl_at, fact step_at)
qed

lemma ri_causal_local_out_match:
  assumes child_obs: "ri_nwss_obligations k R G H T X Y"
    and label_at: "ri_sem_output_label l" and step_at: "ri_nb_class_step k G H T X l A"
  shows "\<exists>B. ri_sem_weak_out k G H T Y l B \<and> R G H T A B"
proof -
  have field_at: "ri_nwss_out_at k R G H T X Y" by (rule ri_nwss_obligations_parts(4), fact child_obs)
  show ?thesis using field_at label_at step_at unfolding ri_nwss_out_at_def by blast
qed

lemma ri_causal_local_bout_match:
  assumes child_obs: "ri_nwss_obligations k R G H T X Y"
    and step_at: "ri_bout_res_step k G H T X u K C" and fresh_at: "a \<notin> dom H"
  shows "\<exists>D A B. ri_weak_bout_res k G H T Y u K D \<and> ri_handle_res_open G H T K C a A \<and>
    ri_handle_res_open G H T K D a B \<and> R G (H(a := Some K)) T A B"
proof -
  have field_at: "ri_nwss_bout_at k R G H T X Y" by (rule ri_nwss_obligations_parts(5), fact child_obs)
  show ?thesis using field_at step_at fresh_at unfolding ri_nwss_bout_at_def by blast
qed

definition ri_causal_unary_closed :: "'d::fs ri_nwss_family \<Rightarrow> bool" where
  "ri_causal_unary_closed R \<longleftrightarrow>
    (\<forall>G H T n h K X Y U V. R (G(n := Some K)) H T X Y \<longrightarrow>
      ri_promotion G H T n h K X U \<longrightarrow> ri_promotion G H T n h K Y V \<longrightarrow> R G (H(h := Some K)) T U V) \<and>
    (\<forall>G H T h K X Y U V. R G (H(h := Some K)) T X Y \<longrightarrow>
      ri_handle_seal G H T h K X U \<longrightarrow> ri_handle_seal G H T h K Y V \<longrightarrow> R G H T U V)"

lemma ri_causal_target_prom:
  assumes closed: "ri_causal_unary_closed R" and rel: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "R G (H(h := Some K)) T U V"
  using closed rel px py unfolding ri_causal_unary_closed_def by blast

lemma ri_causal_target_seal:
  assumes closed: "ri_causal_unary_closed R" and rel: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "R G H T U V"
  using closed rel sx sy unfolding ri_causal_unary_closed_def by blast

lemma ri_causal_unary_closure_closed:
  "ri_causal_unary_closed (ri_unary_closure R)"
  unfolding ri_causal_unary_closed_def
  by (blast intro: ri_unary_closure_prom ri_unary_closure_seal)

end
