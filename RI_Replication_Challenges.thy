theory RI_Replication_Challenges
  imports RI_Replication_Image
begin

lemma ri_rep_known_challenge:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C"
    and decl: "ri_ref_kind G H w = Some K"
  shows "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and>
    ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_rep_image k G H T A Z"
proof -
  let ?S = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w) :: 'd ri_proc"
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have both: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have csp: "ri_config_rep G H T c (RIPPar ?S F)" by (rule ri_known_challenge_rep_wf, fact cf, fact chan, fact decl)
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_causal_rep_from_wf, fact cf, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact csp)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_known_receive_res_exists_unique[OF cc decl] obtain A where recv_at: "ri_known_receive_res G H T K w C A" by blast
  have chp: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep P) F))
      (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep P) F)))"
    by (rule ri_known_challengeI, fact both, fact chan, fact decl)
  have chq: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar (RIPRep Q) L))
      (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L)))"
    by (rule ri_known_challengeI, fact bothq, fact chan, fact decl)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep P) F))) A"
    by (rule ri_known_challenge_completion, fact step_at, fact recv_at, fact chp)
  from ri_rep_supplied_tau[OF cp cq cf cl bodies fronts cs attack] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L))) Z"
    and end_rel: "ri_rep_image k G H T A Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x="ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L))"],
    rule exI[where x=Z], rule conjI, fact recv_at, rule conjI, fact chq, rule conjI, fact run, fact end_rel)
qed


theorem ri_rep_demand_challenge:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and step_at: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) d A"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
    ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep Q) L)) C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_rep_image k G H T B Z"
proof -
  have dem: "ri_sem_demand_ok G H T d" by (fact step_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have fd: "finite (dom d)" by (fact dem[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  from ri_sem_provider_enum[OF fd] obtain zs where dist: "distinct zs" and enum_at: "set zs = dom d" by (elim exE conjE)
  let ?S = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  have both: "ri_config_rep G H T c (RIPPar (RIPRep P) F)" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c (RIPPar (RIPRep Q) L)" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cf)
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_sem_provider_rep, fact world, rule ri_config_rep_chart, fact cf, fact dem, fact pay, fact enum_at)
  from ri_sem_demand_class_step_rep[OF both dem, THEN iffD1, OF step_at] obtain W where
    raw: "ri_lts k (ri_chart_env G H c) T (RIPPar (RIPRep P) F) (RIADemand (ri_realize_demand c d)) W"
    and aeq: "A = ri_config_class G H (ri_sem_demand_target G H T d) c W" by (elim exE conjE)
  have cw: "ri_config_rep G H (ri_sem_demand_target G H T d) c W"
    by (rule ri_sem_demand_endpoint, fact both, fact dem, fact raw)
  have ac: "A \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    unfolding aeq by (rule ri_config_class_member, fact cw)
  from ri_sem_discharge_total[OF world dem pay ac] obtain B where dis: "ri_sem_discharge G H T d v A B" by (elim exE)
  have chp: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep P) F))
      (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep P) F)))"
    by (rule ri_demand_challengeI, fact both, fact dem, fact pay, fact dist, fact enum_at)
  have chq: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar (RIPRep Q) L))
      (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L)))"
    by (rule ri_demand_challengeI, fact bothq, fact dem, fact pay, fact dist, fact enum_at)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep P) F))) B"
    by (rule ri_demand_challenge_completion, fact step_at, fact dis, fact chp)
  from ri_rep_supplied_tau[OF cp cq cf cl bodies fronts cs attack] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L))) Z"
    and end_rel: "ri_rep_image k G H T B Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule exI[where x="ri_config_class G H T c (RIPPar ?S (RIPPar (RIPRep Q) L))"],
    rule exI[where x=Z], rule conjI, fact dis, rule conjI, fact chq, rule conjI, fact run, fact end_rel)
qed


theorem ri_rep_fresh_challenge:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and cf: "ri_config_rep G H T c F" and cl: "ri_config_rep G H T c L"
    and bodies: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and fronts: "ri_nwss_equiv k G H T (ri_config_class G H T c F) (ri_config_class G H T c L)"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar (RIPRep P) F)) u K C"
    and df: "d \<notin> dom G"
  shows "\<exists>A B Z. ri_fresh_receive G H T K C A \<and>
    ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPPar (RIPRep Q) L)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_rep_image k) G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  let ?FP = "RIPPar (RIPRep P) F"
  let ?FQ = "RIPPar (RIPRep Q) L"
  have both: "ri_config_rep G H T c ?FP" by (rule ri_cpar_rep, rule ri_rep_config, fact cp, fact cf)
  have bothq: "ri_config_rep G H T c ?FQ" by (rule ri_cpar_rep, rule ri_rep_config, fact cq, fact cl)
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have um: "u \<in> ri_refs G H" by (fact step_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF both um, THEN iffD1, OF step_at] obtain n X where
    raw: "ri_lts k ?E T ?FP (RIANIn ?a n K) X"
    and ce: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c X)" by (elim exE conjE)
  have cx: "ri_config_rep (G(n := Some K)) H T c X" by (rule ri_nin_raw_open_at(1), fact both, fact raw)
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact both, fact raw)
  have open_at: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c X)"
    unfolding ce by (rule ri_nin_raw_open_at(3), fact both, fact raw)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  have aux: "\<exists>e. e \<notin> {} \<and> e \<notin> dom ?E \<and> e \<noteq> n \<and> ri_lts k (?E(e := Some K)) T ?FP (RIANIn ?a n K) X"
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
  have raw_big: "ri_lts k ?D T ?FP (RIANIn ?a n K) X"
    by (rule ri_causal_fresh_input_graph_open(1), fact raw, fact ef, fact ne, fact graph)
  have graph_big: "ri_proc_subst (?D(n := Some K)) T ?D T (id(n := e)) RI_X X W"
    by (rule ri_causal_fresh_input_graph_open(2), fact raw, fact ef, fact ne, fact graph)
  have decl: "?D e = Some K" by simp
  have red: "ri_red k ?D T (RIPPar ?S ?FP) W"
    by (rule ri_lts_nin_full_red, fact raw_big, fact decl, fact graph_big)
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_causal_public_open_rep(1), fact cp, fact ef)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact ef)
  have cfj: "ri_config_rep ?J H T c F" by (rule ri_causal_public_open_rep(1), fact cf, fact ef)
  have clj: "ri_config_rep ?J H T c L" by (rule ri_causal_public_open_rep(1), fact cl, fact ef)
  have bodiesj: "ri_nwss_equiv k ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact bodies,
      rule ri_causal_public_open_rep(2), fact cp, fact ef,
      rule ri_causal_public_open_rep(2), fact cq, fact ef)
  have frontsj: "ri_nwss_equiv k ?J H T (ri_config_class ?J H T c F) (ri_config_class ?J H T c L)"
    by (rule ri_nwss_mon_apply, rule ri_nwss_equiv_is_nwss, fact fronts,
      rule ri_causal_public_open_rep(2), fact cf, fact ef,
      rule ri_causal_public_open_rep(2), fact cl, fact ef)
  have cs: "ri_config_rep ?J H T c ?S"
    by (rule ri_causal_rep_from_wf, fact cpj, unfold env, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_red_source, fact red)
  have srcp: "ri_config_rep ?J H T c (RIPPar ?S ?FP)" by (rule ri_cpar_rep, fact cs, rule ri_cpar_rep, rule ri_rep_config, fact cpj, fact cfj)
  have srcq: "ri_config_rep ?J H T c (RIPPar ?S ?FQ)" by (rule ri_cpar_rep, fact cs, rule ri_cpar_rep, rule ri_rep_config, fact cqj, fact clj)
  have red_sem: "ri_red k (ri_chart_env ?J H c) T (RIPPar ?S ?FP) W" unfolding env by (fact red)
  have attack: "ri_sem_tau k ?J H T (ri_config_class ?J H T c (RIPPar ?S ?FP)) (ri_config_class ?J H T c W)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact srcp, rule exI[where x=W], rule conjI, fact red_sem, rule refl)
  from ri_rep_supplied_tau[OF cpj cqj cfj clj bodiesj frontsj cs attack] obtain Z0 where
    run: "ri_sem_tau_star k ?J H T (ri_config_class ?J H T c (RIPPar ?S ?FQ)) Z0"
    and end_rel: "ri_rep_image k ?J H T (ri_config_class ?J H T c W) Z0" by (elim exE conjE)
  from ri_causal_name_close_star[OF srcq ef run] obtain Z where
    closed_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPNew e K (RIPPar ?S ?FQ))) Z"
    and close_z: "ri_name_close_at G H T e K Z0 Z" by (elim exE conjE)
  have close_w: "ri_name_close_at G H T e K (ri_config_class ?J H T c W) (ri_config_class G H T c (RIPNew e K W))"
    by (rule ri_name_close_atI, fact efg, fact cw)
  have final_rel: "ri_unary_closure (ri_rep_image k) G H T (ri_config_class G H T c (RIPNew e K W)) Z"
    by (rule ri_cpar_unary_common_close, rule ri_unary_closure_base, fact end_rel, fact close_w, fact close_z)
  have close_x: "ri_name_close_at G H T n K (ri_config_class (G(n := Some K)) H T c X) (ri_config_class G H T c (RIPNew n K X))"
    by (rule ri_name_close_atI, fact nf, fact cx)
  have recv_n: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew n K X))" unfolding ri_fresh_receive_def
    by (rule conjI, fact cc, rule exI[where x=n], rule exI[where x="ri_config_class (G(n := Some K)) H T c X"], rule conjI, fact open_at, fact close_x)
  have recv_e: "ri_fresh_receive G H T K C (ri_config_class G H T c (RIPNew e K W))" by (fact recv_n[unfolded closed_eq])
  have ch_e: "ri_fresh_challenge G H T u e K (ri_config_class G H T c ?FQ) (ri_config_class G H T c (RIPNew e K (RIPPar ?S ?FQ)))"
    by (rule ri_fresh_challengeI, fact bothq, fact chan, fact ef)
  have car_q: "ri_config_class G H T c ?FQ \<in> ri_config_carrier G H T" by (rule ri_config_class_member, fact bothq)
  from ri_fresh_challenge_exists_unique[OF car_q chan df] obtain B where
    ch_d: "ri_fresh_challenge G H T u d K (ri_config_class G H T c ?FQ) B" by blast
  have be: "B = ri_config_class G H T c (RIPNew e K (RIPPar ?S ?FQ))"
    by (rule ri_fresh_challenge_index_equal, fact car_q, fact ch_d, fact ch_e)
  have run_d: "ri_sem_tau_star k G H T B Z" unfolding be by (fact closed_run)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPNew e K W)"], rule exI[where x=B], rule exI[where x=Z],
    rule conjI, fact recv_e, rule conjI, fact ch_d, rule conjI, fact run_d, fact final_rel)
qed

end
