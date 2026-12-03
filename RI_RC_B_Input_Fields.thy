theory RI_RC_B_Input_Fields
  imports RI_RC_B_Supplied_Matching RI_Pack_Fresh_Public_Inputs RI_Causal_Fresh_Challenge_Absorption
begin

lemma ri_rc_b_known_match:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c P) u K C"
    and decl: "ri_ref_kind G H w = Some K"
  shows "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and>
    ri_known_challenge G H T u w K (ri_config_class G H T c Q) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
proof -
  let ?S = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w) :: 'd ri_proc"
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have packet: "ri_config_rep G H T c (RIPPar ?S P)"
    by (rule ri_known_challenge_rep_wf, fact cp, fact chan, fact decl)
  have sw: "ri_proc_wf (ri_chart_env G H c) T ?S"
    by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact packet)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_known_receive_res_exists_unique[OF cc decl] obtain A where recv_at: "ri_known_receive_res G H T K w C A" by blast
  have chp0: "ri_known_challenge G H T u w K (ri_config_class G H T c P)
    (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P))"
    by (rule ri_known_challengeI, fact cp, fact chan, fact decl)
  have chq0: "ri_known_challenge G H T u w K (ri_config_class G H T c Q)
    (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) Q))"
    by (rule ri_known_challengeI, fact cq, fact chan, fact decl)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S P)) A"
    by (rule ri_known_challenge_completion, fact step_at, fact recv_at, fact chp0)
  from ri_rc_b_supplied_match[OF rel cp cq sw attack] obtain Z where
    run_at: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S Q)) Z"
    and rr: "ri_pack_candidate k G H T A Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x="ri_config_class G H T c (RIPPar ?S Q)"], rule exI[where x=Z],
    rule conjI, fact recv_at, rule conjI, fact chq0, rule conjI, fact run_at, fact rr)
qed

theorem ri_rc_b_demand_match:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and step_at: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d A"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
    ri_demand_challenge G H T d v (ri_config_class G H T c Q) C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_pack_candidate k G H T B Z"
proof -
  have dem: "ri_sem_demand_ok G H T d" by (fact step_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have fd: "finite (dom d)" by (fact dem[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  from ri_sem_provider_enum[OF fd] obtain zs where dist: "distinct zs" and enum_at: "set zs = dom d" by (elim exE conjE)
  let ?S = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF world_at]
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_sem_provider_rep, fact world_at, rule ri_config_rep_chart, fact cp, fact dem, fact pay, fact enum_at)
  have sw: "ri_proc_wf (ri_chart_env G H c) T ?S" by (rule ri_config_rep_proc, fact cs)
  from ri_sem_demand_class_step_rep[OF cp dem, THEN iffD1, OF step_at] obtain W where
    raw: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) W"
    and aeq: "A = ri_config_class G H (ri_sem_demand_target G H T d) c W" by (elim exE conjE)
  have cw: "ri_config_rep G H (ri_sem_demand_target G H T d) c W" by (rule ri_sem_demand_endpoint, fact cp, fact dem, fact raw)
  have ac: "A \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)" unfolding aeq by (rule ri_config_class_member, fact cw)
  from ri_sem_discharge_total[OF world_at dem pay ac] obtain B where dis: "ri_sem_discharge G H T d v A B" by (elim exE)
  have chp: "ri_demand_challenge G H T d v (ri_config_class G H T c P) (ri_config_class G H T c (RIPPar ?S P))"
    by (rule ri_demand_challengeI, fact cp, fact dem, fact pay, fact dist, fact enum_at)
  have chq: "ri_demand_challenge G H T d v (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?S Q))"
    by (rule ri_demand_challengeI, fact cq, fact dem, fact pay, fact dist, fact enum_at)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S P)) B"
    by (rule ri_demand_challenge_completion, fact step_at, fact dis, fact chp)
  from ri_rc_b_supplied_match[OF rel cp cq sw attack] obtain Z where
    run_at: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S Q)) Z" and rr: "ri_pack_candidate k G H T B Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule exI[where x="ri_config_class G H T c (RIPPar ?S Q)"], rule exI[where x=Z],
    rule conjI, fact dis, rule conjI, fact chq, rule conjI, fact run_at, fact rr)
qed

theorem ri_rc_b_fresh_match_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c (P)) u K C"
    and df: "d \<notin> dom G"
  shows "\<exists>A B Z. ri_fresh_receive G H T K C A \<and>
    ri_fresh_challenge G H T u d K (ri_config_class G H T c (Q)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have um: "u \<in> ri_refs G H" by (fact step_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF cp um, THEN iffD1, OF step_at] obtain n X where
    raw: "ri_lts k ?E T P (RIANIn ?a n K) X"
    and ce: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c X)" by (elim exE conjE)
  have cx: "ri_config_rep (G(n := Some K)) H T c X" by (rule ri_nin_raw_open_at(1), fact cp, fact raw)
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cp, fact raw)
  have open_at: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c X)"
    unfolding ce by (rule ri_nin_raw_open_at(3), fact cp, fact raw)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  have aux: "\<exists>e. e \<notin> {} \<and> e \<notin> dom ?E \<and> e \<noteq> n \<and> ri_lts k (?E(e := Some K)) T P (RIANIn ?a n K) X"
    by (rule ri_lts_nin_auxiliary_name, fact raw, simp)
  from aux obtain e where ef: "e \<notin> dom ?E" and en: "e \<noteq> n" by (elim exE conjE)
  let ?J = "G(e := Some K)"
  let ?D = "?E(e := Some K)"
  let ?S = "RIPNOut ?a e :: 'd ri_proc"
  have efg: "e \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact ef)
  have env: "ri_chart_env ?J H c = ?D" by (rule ri_chart_public_single_env, fact ef)
  from ri_fresh_receive_subst[OF cx nf ef] obtain W where
    graph: "ri_proc_subst (?E(n := Some K)) T ?D T (id(n := e)) RI_X X W"
    and cw: "ri_config_rep ?J H T c W"
    and closed_eq: "ri_config_class G H T c (RIPNew n K X) = ri_config_class G H T c (RIPNew e K W)"
    by (elim exE conjE)
  have ne: "n \<noteq> e" by (rule not_sym, fact en)
  have raw_big: "ri_lts k ?D T P (RIANIn ?a n K) X"
    by (rule ri_causal_fresh_input_graph_open(1), fact raw, fact ef, fact ne, fact graph)
  have graph_big: "ri_proc_subst (?D(n := Some K)) T ?D T (id(n := e)) RI_X X W"
    by (rule ri_causal_fresh_input_graph_open(2), fact raw, fact ef, fact ne, fact graph)
  have decl: "?D e = Some K" by simp
  have red: "ri_red k ?D T (RIPPar ?S P) W"
    by (rule ri_lts_nin_full_red, fact raw_big, fact decl, fact graph_big)
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_causal_public_open_rep(1), fact cp, fact ef)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact ef)
  have px: "ri_public_extension G H T ?J (ri_config_class G H T c P) (ri_config_class ?J H T c P)"
    by (rule ri_causal_public_open_rep(2), fact cp, fact ef)
  have qx: "ri_public_extension G H T ?J (ri_config_class G H T c Q) (ri_config_class ?J H T c Q)"
    by (rule ri_causal_public_open_rep(2), fact cq, fact ef)
  have mon: "ri_nwss_mon_at (ri_pack_candidate k) G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_pack_candidate_mon, fact rel)
  have relj: "ri_pack_candidate k ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    using mon px qx unfolding ri_nwss_mon_at_def by blast
  have cs: "ri_config_rep ?J H T c ?S"
    by (rule ri_causal_rep_from_wf, fact cpj, unfold env, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_red_source, fact red)
  have srcp: "ri_config_rep ?J H T c (RIPPar ?S P)" by (rule ri_cpar_rep, fact cs, fact cpj)
  have srcq: "ri_config_rep ?J H T c (RIPPar ?S Q)" by (rule ri_cpar_rep, fact cs, fact cqj)
  have red_sem: "ri_red k (ri_chart_env ?J H c) T (RIPPar ?S P) W" unfolding env by (fact red)
  have attack: "ri_sem_tau k ?J H T (ri_config_class ?J H T c (RIPPar ?S P)) (ri_config_class ?J H T c W)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact srcp, rule exI[where x=W], rule conjI, fact red_sem, rule refl)
  have sw: "ri_proc_wf (ri_chart_env ?J H c) T ?S" by (rule ri_config_rep_proc, fact cs)
  from ri_rc_b_supplied_match[OF relj cpj cqj sw attack] obtain Z0 where
    run: "ri_sem_tau_star k ?J H T (ri_config_class ?J H T c (RIPPar ?S Q)) Z0"
    and end_rel: "ri_pack_candidate k ?J H T (ri_config_class ?J H T c W) Z0" by (elim exE conjE)
  from ri_causal_name_close_star[OF srcq ef run] obtain Z where
    closed_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPNew e K (RIPPar ?S Q))) Z"
    and close_z: "ri_name_close_at G H T e K Z0 Z" by (elim exE conjE)
  have close_w: "ri_name_close_at G H T e K (ri_config_class ?J H T c W) (ri_config_class G H T c (RIPNew e K W))"
    by (rule ri_name_close_atI, fact efg, fact cw)
  have final_rel: "ri_pack_candidate k G H T (ri_config_class G H T c (RIPNew e K W)) Z"
    by (rule ri_pack_candidate_public_close, fact end_rel, fact close_w, fact close_z)
  have close_x: "ri_name_close_at G H T n K (ri_config_class (G(n := Some K)) H T c X) (ri_config_class G H T c (RIPNew n K X))"
    by (rule ri_name_close_atI, fact nf, fact cx)
  have recv_n: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew n K X))" unfolding ri_fresh_receive_def
    by (rule conjI, fact cc, rule exI[where x=n], rule exI[where x="ri_config_class (G(n := Some K)) H T c X"], rule conjI, fact open_at, fact close_x)
  have recv_e: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew e K W))" by (fact recv_n[unfolded closed_eq])
  have ch_e: "ri_fresh_challenge G H T u e K (ri_config_class G H T c Q) (ri_config_class G H T c (RIPNew e K (RIPPar ?S Q)))"
    by (rule ri_fresh_challengeI, fact cq, fact chan, fact ef)
  have car_q: "ri_config_class G H T c Q \<in> ri_config_carrier G H T" by (rule ri_config_class_member, fact cq)
  from ri_fresh_challenge_exists_unique[OF car_q chan df] obtain B where
    ch_d: "ri_fresh_challenge G H T u d K (ri_config_class G H T c Q) B" by blast
  have be: "B = ri_config_class G H T c (RIPNew e K (RIPPar ?S Q))"
    by (rule ri_fresh_challenge_index_equal, fact car_q, fact ch_d, fact ch_e)
  have run_d: "ri_sem_tau_star k G H T B Z" unfolding be by (fact closed_run)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPNew e K W)"], rule exI[where x=B], rule exI[where x=Z],
    rule conjI, fact recv_e, rule conjI, fact ch_d, rule conjI, fact run_d, fact final_rel)
qed


theorem ri_pack_candidate_nin:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_nin_at k (ri_pack_candidate k) G H T X Y"
proof -
  from rel obtain c P Q where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    unfolding ri_pack_candidate_def by blast
  have rel_at: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (fact rel[unfolded xx yy])
  show ?thesis unfolding ri_nwss_nin_at_def
  proof (intro allI impI conjI)
    fix u K C w
    assume step_at: "ri_nin_res_step k G H T X u K C" and decl: "ri_ref_kind G H w = Some K"
    show "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and> ri_known_challenge G H T u w K Y B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
      unfolding yy by (rule ri_rc_b_known_match, fact rel_at, fact cp, fact cq, fact step_at[unfolded xx], fact decl)
  next
    fix u K C d
    assume step_at: "ri_nin_res_step k G H T X u K C" and df: "d \<notin> dom G"
    show "\<exists>A B Z. ri_fresh_receive G H T K C A \<and> ri_fresh_challenge G H T u d K Y B \<and>
      ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
      unfolding yy by (rule ri_rc_b_fresh_match_rep, fact cp, fact cq, fact rel_at, fact step_at[unfolded xx], fact df)
  qed
qed

theorem ri_pack_candidate_vin:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_vin_at k (ri_pack_candidate k) G H T X Y"
proof -
  from rel obtain c P Q where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    unfolding ri_pack_candidate_def by blast
  have rel_at: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)" by (fact rel[unfolded xx yy])
  show ?thesis unfolding ri_nwss_vin_at_def
  proof (intro allI impI)
    fix d A v
    assume step_at: "ri_sem_demand_class_step k G H T X d A" and pay: "ri_sem_supply_ok G H T d v"
    show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and> ri_demand_challenge G H T d v Y C \<and>
      ri_sem_tau_star k G H T C Z \<and> ri_pack_candidate k G H T B Z"
      unfolding yy by (rule ri_rc_b_demand_match, fact rel_at, fact cp, fact cq, fact step_at[unfolded xx], fact pay)
  qed
qed

end
