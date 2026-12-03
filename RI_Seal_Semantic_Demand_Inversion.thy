theory RI_Seal_Semantic_Demand_Inversion
  imports RI_Seal_Raw_Demand_Inversion
begin

lemma ri_seal_demand_inversion:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U"
    and st: "ri_sem_demand_class_step k G H T U d M"
  shows "\<exists>A. ri_sem_demand_class_step k G (H(h := Some K)) T X d A \<and>
    ri_handle_seal G H (ri_sem_demand_target G H T d) h K A M"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  let ?D = "ri_sem_demand_target G H T d"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have chart_small: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact chart)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have ok: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have big_ok: "ri_sem_demand_ok G (H(h := Some K)) T d" by (rule ri_seal_demand_ok, fact ok, fact hf)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T d = ?D" by (rule ri_seal_demand_target, fact ok, fact hf)
  have raw_tgt: "ri_demand_target ?E T (ri_realize_demand c d) = ?D" by (rule ri_sem_demand_target_realize, fact chart_small, fact ok)
  have ex_at: "\<exists>Q. ri_lts k ?E T (RIPNew (c h) K P) (RIADemand (ri_realize_demand c d)) Q \<and>
      M = ri_config_class G H ?D c Q"
    by (rule ri_sem_demand_class_step_rep[THEN iffD1], fact small_at, fact ok, fact st[unfolded uu])
  from ex_at obtain Q where raw_at: "ri_lts k ?E T (RIPNew (c h) K P) (RIADemand (ri_realize_demand c d)) Q"
    and mm: "M = ri_config_class G H ?D c Q" by (elim exE conjE)
  from ri_seal_raw_demand_inversion[OF nf raw_at] obtain S where
    child: "ri_lts k (?E(c h := Some K)) T P (RIADemand (ri_realize_demand c d)) S"
    and post_mid: "ri_sc ?E (ri_demand_target ?E T (ri_realize_demand c d)) Q (RIPNew (c h) K S)" by (elim exE conjE)
  have post_at: "ri_sc ?E ?D Q (RIPNew (c h) K S)" by (fact post_mid[unfolded raw_tgt])
  have child_at: "ri_lts k ?J T P (RIADemand (ri_realize_demand c d)) S" unfolding env_eq by (fact child)
  let ?A = "ri_config_class G (H(h := Some K)) ?D c S"
  have step_at: "ri_sem_demand_class_step k G (H(h := Some K)) T X d ?A" unfolding xx
    by (rule ri_sem_demand_class_step_rep[THEN iffD2], fact cp, fact big_ok,
        rule exI[where x=S], rule conjI, fact child_at, unfold tgt_eq, rule refl)
  have cs_mid: "ri_config_rep G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T d) c S"
    by (rule ri_sem_demand_endpoint, fact cp, fact big_ok, fact child_at)
  have cs: "ri_config_rep G (H(h := Some K)) ?D c S" by (fact cs_mid[unfolded tgt_eq])
  have cq: "ri_config_rep G H ?D c Q" by (rule ri_sem_demand_endpoint, fact small_at, fact ok, fact raw_at)
  have orb: "ri_config_orbit G H ?D c Q c (RIPNew (c h) K S)" by (rule ri_config_orbit_sc, fact cq, fact post_at)
  have eq_at: "ri_config_class G H ?D c Q = ri_config_class G H ?D c (RIPNew (c h) K S)"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have seal_at: "ri_handle_seal G H ?D h K ?A M" unfolding mm eq_at by (rule ri_handle_sealI, fact hf, fact cs)
  show ?thesis by (rule exI[where x="?A"], rule conjI, fact step_at, fact seal_at)
qed

end
