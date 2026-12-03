theory RI_Seal_Tau_Forward
  imports RI_NWSS_Seal_Own_Matching
begin

text \<open>Forward Seal transport of an actual internal path. This is not
reflection: an arbitrary transition from a sealed configuration still
requires the original owner-aware inversion theorem.\<close>
lemma ri_seal_tau_star_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and run_at: "ri_sem_tau_star k G (H(h := Some K)) T X Y"
  shows "\<exists>V. ri_sem_tau_star k G H T U V \<and> ri_handle_seal G H T h K Y V"
proof -
  from sealed obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sealed, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have ex_at: "\<exists>Q. ri_red_star k ?J T P Q \<and> Y = ri_config_class G (H(h := Some K)) T c Q"
    by (rule ri_sem_tau_star_rep[THEN iffD1], fact cp, fact run_at[unfolded xx])
  from ex_at obtain Q where path_at: "ri_red_star k ?J T P Q"
    and yy: "Y = ri_config_class G (H(h := Some K)) T c Q" by (elim exE conjE)
  have cq: "ri_config_rep G (H(h := Some K)) T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact cp, fact path_at)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact small_at)
  have raw_new: "ri_red_star k ?E T (RIPNew (c h) K P) (RIPNew (c h) K Q)"
    by (rule ri_seal_red_star_new, rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at,
        rule ri_world_finite_parts(2), fact world_at, rule ri_world_finite_parts(3), fact world_at,
        fact nf, fact path_at[unfolded env_eq])
  let ?V = "ri_config_class G H T c (RIPNew (c h) K Q)"
  have run_new: "ri_sem_tau_star k G H T U ?V" unfolding uu
    by (rule ri_sem_tau_star_raw_reverse, fact small_at, fact raw_new)
  have seal_new: "ri_handle_seal G H T h K Y ?V" unfolding yy
    by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact run_new, fact seal_new)
qed

lemma ri_seal_tau_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and edge_at: "ri_sem_tau k G (H(h := Some K)) T X Y"
  shows "\<exists>V. ri_sem_tau k G H T U V \<and> ri_handle_seal G H T h K Y V"
proof -
  from sealed obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sealed, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have ex_at: "\<exists>Q. ri_red k ?J T P Q \<and> Y = ri_config_class G (H(h := Some K)) T c Q"
    by (rule ri_sem_tau_rep[THEN iffD1], fact cp, fact edge_at[unfolded xx])
  from ex_at obtain Q where raw_at: "ri_red k ?J T P Q" and yy: "Y = ri_config_class G (H(h := Some K)) T c Q"
    by (elim exE conjE)
  have cq: "ri_config_rep G (H(h := Some K)) T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp, rule ri_red_subject, fact raw_at)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact small_at)
  have raw_new: "ri_red k ?E T (RIPNew (c h) K P) (RIPNew (c h) K Q)"
    by (rule ri_red.ActNew, rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at,
        rule ri_world_finite_parts(2), fact world_at, rule ri_world_finite_parts(3), fact world_at,
        fact nf, fact raw_at[unfolded env_eq])
  let ?V = "ri_config_class G H T c (RIPNew (c h) K Q)"
  have edge_new: "ri_sem_tau k G H T U ?V" unfolding uu
    by (rule ri_sem_tau_rep[THEN iffD2], fact small_at, rule exI[where x="RIPNew (c h) K Q"], rule conjI, fact raw_new, rule refl)
  have seal_new: "ri_handle_seal G H T h K Y ?V" unfolding yy by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact edge_new, fact seal_new)
qed

end
