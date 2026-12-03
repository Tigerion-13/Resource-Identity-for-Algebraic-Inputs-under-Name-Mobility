theory RI_Seal_Demand_Discharge
  imports RI_Seal_Demand_Forward
begin

text \<open>The same assignment is used on both sides. The raw graph is
closed using PSNew, not by a claim of extensional substitution equality.\<close>
lemma ri_seal_demand_discharge_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H (ri_sem_demand_target G H T d) h K X U"
    and ok: "ri_sem_demand_ok G H T d"
    and dis_at: "ri_sem_discharge G (H(h := Some K)) T d v X Y"
  shows "\<exists>V. ri_sem_discharge G H T d v U V \<and> ri_handle_seal G H T h K Y V"
proof -
  let ?D = "ri_sem_demand_target G H T d"
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) ?D c P"
    and xx: "X = ri_config_class G (H(h := Some K)) ?D c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T d = ?D" by (rule ri_seal_demand_target, fact ok, fact hf)
  have big_ok: "ri_sem_demand_ok G (H(h := Some K)) T d" by (rule ri_seal_demand_ok, fact ok, fact hf)
  have big_rep: "ri_dres_rep G (H(h := Some K)) T d c P"
    unfolding ri_dres_rep_def tgt_eq by (rule conjI, fact big_ok, fact cp)
  have x_at: "X = ri_config_class G (H(h := Some K)) (ri_sem_demand_target G (H(h := Some K)) T d) c P"
    unfolding tgt_eq by (fact xx)
  from ri_sem_discharge_rep[OF dis_at big_rep x_at] obtain Q where graph: "ri_sem_discharge_raw G (H(h := Some K)) T d v c P Q"
    and yy: "Y = ri_config_class G (H(h := Some K)) T c Q" by (elim exE conjE)
  have world_big: "ri_world_wf G (H(h := Some K)) T" by (fact dis_at[unfolded ri_sem_discharge_def, THEN conjunct1])
  have pay_big: "ri_sem_supply_ok G (H(h := Some K)) T d v" by (fact dis_at[unfolded ri_sem_discharge_def, THEN conjunct2, THEN conjunct1])
  have pay: "ri_sem_supply_ok G H T d v" by (rule ri_seal_supply_iff[THEN iffD1], fact ok, fact hf, fact pay_big)
  have cq: "ri_config_rep G (H(h := Some K)) T c Q" by (rule ri_sem_discharge_raw_endpoint, fact world_big, fact big_rep, fact graph)
  have small_q: "ri_config_rep G H T c (RIPNew (c h) K Q)" by (rule ri_config_seal_rep, fact cq, fact hf)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact small_q)
  have small_p: "ri_config_rep G H ?D c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have small_rep: "ri_dres_rep G H T d c (RIPNew (c h) K P)" unfolding ri_dres_rep_def
    by (rule conjI, fact ok, fact small_p)
  have uu: "U = ri_config_class G H ?D c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have raw_big: "ri_proc_subst (?E(c h := Some K)) ?D (?E(c h := Some K)) T id (ri_demand_subst (dom d) v) P Q"
    by (fact graph[unfolded ri_sem_discharge_raw_def tgt_eq env_eq])
  have raw_small: "ri_sem_discharge_raw G H T d v c (RIPNew (c h) K P) (RIPNew (c h) K Q)"
    unfolding ri_sem_discharge_raw_def by (rule ri_seal_value_graph_new, fact nf, fact raw_big)
  let ?V = "ri_config_class G H T c (RIPNew (c h) K Q)"
  have new_dis: "ri_sem_discharge G H T d v U ?V" unfolding uu
    by (rule ri_sem_dischargeI, fact world, fact pay, fact small_rep, fact raw_small)
  have seal_at: "ri_handle_seal G H T h K Y ?V" unfolding yy by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_dis, fact seal_at)
qed

lemma ri_seal_demand_challenge_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and ok: "ri_sem_demand_ok G H T d"
    and ch_at: "ri_demand_challenge G (H(h := Some K)) T d v X Y"
  shows "\<exists>V. ri_demand_challenge G H T d v U V \<and> ri_handle_seal G H T h K Y V"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  from ch_at obtain zs where big_ok: "ri_sem_demand_ok G (H(h := Some K)) T d"
    and big_pay: "ri_sem_supply_ok G (H(h := Some K)) T d v" and enum_at: "distinct zs" "set zs = dom d"
    unfolding ri_demand_challenge_def by (elim exE conjE)
  let ?B = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  let ?Q = "RIPPar ?B P"
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have yy: "Y = ri_config_class G (H(h := Some K)) T c ?Q"
    by (rule ri_demand_challenge_rep, fact ch_at, fact cp, fact xx, fact enum_at(1), fact enum_at(2))
  have cq: "ri_config_rep G (H(h := Some K)) T c ?Q"
    by (rule ri_demand_challenge_rep_wf, fact cp, fact big_ok, fact big_pay, fact enum_at(2))
  have small_p: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have pay: "ri_sem_supply_ok G H T d v" by (rule ri_seal_supply_iff[THEN iffD1], fact ok, fact hf, fact big_pay)
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have cb: "ri_config_rep G H T c ?B" by (rule ri_sem_provider_rep, rule ri_config_rep_world, fact small_p,
      rule ri_config_rep_chart, fact small_p, fact ok, fact pay, fact enum_at(2))
  have bw: "ri_proc_wf ?E T ?B" by (rule ri_config_rep_proc, fact cb)
  note names_sub = ri_proc_wf_names[OF bw]
  have avoid: "c h \<notin> ri_proc_names ?B"
  proof
    assume hit: "c h \<in> ri_proc_names ?B"
    have hit_env: "c h \<in> dom ?E"
      by (rule subsetD[OF names_sub hit])
    show False by (fact notE[OF nf hit_env])
  qed
  have bw_big: "ri_proc_wf (?E(c h := Some K)) T ?B" by (rule ri_owner_weaken_one, fact bw, fact nf)
  have pw: "ri_proc_wf (?E(c h := Some K)) T P" by (fact ri_config_rep_proc[OF cp, unfolded env_eq])
  have sc_at: "ri_sc ?E T (RIPNew (c h) K ?Q) (RIPPar ?B (RIPNew (c h) K P))"
    by (rule ri_sc_extrusion, fact nf, fact avoid, fact bw_big, fact pw)
  have new_rep: "ri_config_rep G H T c (RIPNew (c h) K ?Q)" by (rule ri_config_seal_rep, fact cq, fact hf)
  have orb: "ri_config_orbit G H T c (RIPNew (c h) K ?Q) c (RIPPar ?B (RIPNew (c h) K P))"
    by (rule ri_config_orbit_sc, fact new_rep, fact sc_at)
  have eq_at: "ri_config_class G H T c (RIPNew (c h) K ?Q) = ri_config_class G H T c (RIPPar ?B (RIPNew (c h) K P))"
    by (rule ri_config_class_eq[THEN iffD2], fact new_rep, rule ri_config_orbit_rep(2), fact orb, fact orb)
  let ?V = "ri_config_class G H T c (RIPPar ?B (RIPNew (c h) K P))"
  have new_ch: "ri_demand_challenge G H T d v U ?V" unfolding uu
    by (rule ri_demand_challengeI, fact small_p, fact ok, fact pay, fact enum_at(1), fact enum_at(2))
  have mid_seal: "ri_handle_seal G H T h K Y (ri_config_class G H T c (RIPNew (c h) K ?Q))" unfolding yy
    by (rule ri_handle_sealI, fact hf, fact cq)
  have seal_at: "ri_handle_seal G H T h K Y ?V" by (fact mid_seal[unfolded eq_at])
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact new_ch, fact seal_at)
qed

end
