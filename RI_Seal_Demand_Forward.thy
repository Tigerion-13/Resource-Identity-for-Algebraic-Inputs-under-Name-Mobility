theory RI_Seal_Demand_Forward
  imports RI_Seal_Demand_Typing
begin

lemma ri_seal_demand_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and ok: "ri_sem_demand_ok G H T d"
    and st: "ri_sem_demand_class_step k G (H(h := Some K)) T X d A"
  shows "\<exists>M. ri_sem_demand_class_step k G H T U d M \<and>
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
  have big_ok: "ri_sem_demand_ok G (H(h := Some K)) T d" by (rule ri_seal_demand_ok, fact ok, fact hf)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T d = ?D" by (rule ri_seal_demand_target, fact ok, fact hf)
  have ex_at: "\<exists>Q. ri_lts k ?J T P (RIADemand (ri_realize_demand c d)) Q \<and>
      A = ri_config_class G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T d) c Q"
    by (rule ri_sem_demand_class_step_rep[THEN iffD1], fact cp, fact big_ok, fact st[unfolded xx])
  from ex_at obtain Q where raw_at: "ri_lts k ?J T P (RIADemand (ri_realize_demand c d)) Q"
    and aa: "A = ri_config_class G (H(h := Some K)) ?D c Q" unfolding tgt_eq by (elim exE conjE)
  have avoid: "c h \<notin> ri_demand_subjects (ri_realize_demand c d)"
    by (rule ri_seal_demand_avoids, fact ok, fact chart_small, fact nf)
  have raw_ok: "ri_demand_ok ?E T (ri_realize_demand c d)" by (rule ri_sem_demand_realize_ok, fact chart_small, fact ok)
  have raw_new: "ri_lts k ?E T (RIPNew (c h) K P) (RIADemand (ri_realize_demand c d)) (RIPNew (c h) K Q)"
    by (rule ri_seal_raw_demand_forward, fact nf, fact avoid, fact raw_ok, fact raw_at[unfolded env_eq])
  let ?M = "ri_config_class G H ?D c (RIPNew (c h) K Q)"
  have new_step: "ri_sem_demand_class_step k G H T U d ?M" unfolding uu
    by (rule ri_sem_demand_class_step_rep[THEN iffD2], fact small_at, fact ok,
        rule exI[where x="RIPNew (c h) K Q"], rule conjI, fact raw_new, rule refl)
  have cq_mid: "ri_config_rep G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T d) c Q"
    by (rule ri_sem_demand_endpoint, fact cp, fact big_ok, fact raw_at)
  have cq: "ri_config_rep G (H(h := Some K)) ?D c Q" by (fact cq_mid[unfolded tgt_eq])
  have seal_at: "ri_handle_seal G H ?D h K A ?M" unfolding aa by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?M"], rule conjI, fact new_step, fact seal_at)
qed

text \<open>A value-only substitution can cross a restriction without
changing its owner. This applies to both full discharge and partial fill.\<close>
lemma ri_seal_value_graph_new:
  assumes nf: "n \<notin> dom G"
    and graph: "ri_proc_subst (G(n := Some K)) T (G(n := Some K)) U id s P Q"
  shows "ri_proc_subst G T G U id s (RIPNew n K P) (RIPNew n K Q)"
proof -
  have pair_big: "ri_subst_pair (G(n := Some K)) T (G(n := Some K)) U id s"
    by (rule ri_proc_subst_pair, fact graph)
  have fg: "finite (dom G)" using ri_subst_pair_finite(1)[OF pair_big] unfolding ri_scope_dom_update by simp
  have val_at: "ri_typed_vsubst T U s" by (rule ri_subst_pair_value, fact pair_big)
  have pair_small: "ri_subst_pair G T G U id s" unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, fact fg, fact val_at)
  have id_at: "id(n := n) = id" by (rule ri_id_update_self)
  have graph_at: "ri_proc_subst (G(n := Some K)) T (G(n := Some K)) U (id(n := n)) s P Q"
    unfolding id_at by (fact graph)
  show ?thesis by (rule ri_proc_subst.PSNew, fact pair_small, fact nf, fact nf, fact graph_at)
qed

end
