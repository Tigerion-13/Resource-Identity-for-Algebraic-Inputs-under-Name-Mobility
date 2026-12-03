theory RI_Causal_Challenge_Absorption
  imports RI_Causal_Budget_One_Tau
begin

text \<open>A supplied environmental challenge is part of the common
spectator, not an additional layer of the relation. The actual completed
attack is matched at the already proved one-parallel Tau theorem.\<close>
lemma ri_cpar_supplied_tau_unary:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and cs: "ri_config_rep G H T c S"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar S (RIPPar F P))) A"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar S (RIPPar F Q))) Z \<and>
    ri_unary_closure (ri_cpar_image R) G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  have csp: "ri_config_rep G H T c (RIPPar S F)" by (rule ri_cpar_rep, fact cs, fact cf)
  have ap: "ri_sc ?E T (RIPPar (RIPPar S F) P) (RIPPar S (RIPPar F P))"
    by (rule ri_sc_par_assoc_wf, rule ri_config_rep_proc, fact cs, rule ri_config_rep_proc, fact cf, rule ri_config_rep_proc, fact cp)
  have aq: "ri_sc ?E T (RIPPar (RIPPar S F) Q) (RIPPar S (RIPPar F Q))"
    by (rule ri_sc_par_assoc_wf, rule ri_config_rep_proc, fact cs, rule ri_config_rep_proc, fact cf, rule ri_config_rep_proc, fact cq)
  have ep: "ri_config_class G H T c (RIPPar (RIPPar S F) P) = ri_config_class G H T c (RIPPar S (RIPPar F P))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact csp, fact cp, fact ap)
  have eq: "ri_config_class G H T c (RIPPar (RIPPar S F) Q) = ri_config_class G H T c (RIPPar S (RIPPar F Q))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact csp, fact cq, fact aq)
  have at: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPPar S F) P)) A"
    unfolding ep by (fact attack)
  from ri_cpar_nwss_tau_unary[OF nw csp cp cq rel at] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar (RIPPar S F) Q)) Z"
    and end_rel: "ri_unary_closure (ri_cpar_image R) G H T A Z" by (elim exE conjE)
  have path: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar S (RIPPar F Q))) Z"
    by (fact run[unfolded eq])
  show ?thesis by (rule exI[where x=Z], rule conjI, fact path, fact end_rel)
qed

lemma ri_cpar_known_challenge_unary:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPPar F P)) u K C"
    and decl: "ri_ref_kind G H w = Some K"
  shows "\<exists>A B Z. ri_known_receive_res G H T K w C A \<and>
    ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar F Q)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_unary_closure (ri_cpar_image R) G H T A Z"
proof -
  let ?S = "RIPNOut (ri_realize_ref c u) (ri_realize_ref c w) :: 'd ri_proc"
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have both: "ri_config_rep G H T c (RIPPar F P)" by (rule ri_cpar_rep, fact cf, fact cp)
  have bothq: "ri_config_rep G H T c (RIPPar F Q)" by (rule ri_cpar_rep, fact cf, fact cq)
  have csp: "ri_config_rep G H T c (RIPPar ?S P)" by (rule ri_known_challenge_rep_wf, fact cp, fact chan, fact decl)
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_causal_rep_from_wf, fact cp, rule ri_completion_wf_par_components[THEN conjunct1], rule ri_config_rep_proc, fact csp)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_known_receive_res_exists_unique[OF cc decl] obtain A where recv_at: "ri_known_receive_res G H T K w C A" by blast
  have chp: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar F P))
      (ri_config_class G H T c (RIPPar ?S (RIPPar F P)))"
    by (rule ri_known_challengeI, fact both, fact chan, fact decl)
  have chq: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar ?S (RIPPar F Q)))"
    by (rule ri_known_challengeI, fact bothq, fact chan, fact decl)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar F P))) A"
    by (rule ri_known_challenge_completion, fact step_at, fact recv_at, fact chp)
  from ri_cpar_supplied_tau_unary[OF nw cf cp cq cs rel attack] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar F Q))) Z"
    and end_rel: "ri_unary_closure (ri_cpar_image R) G H T A Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x="ri_config_class G H T c (RIPPar ?S (RIPPar F Q))"],
    rule exI[where x=Z], rule conjI, fact recv_at, rule conjI, fact chq, rule conjI, fact run, fact end_rel)
qed

theorem ri_cpar_demand_challenge_unary:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and step_at: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPPar F P)) d A"
    and pay: "ri_sem_supply_ok G H T d v"
  shows "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
    ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar F Q)) C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_unary_closure (ri_cpar_image R) G H T B Z"
proof -
  have dem: "ri_sem_demand_ok G H T d" by (fact step_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have fd: "finite (dom d)" by (fact dem[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  from ri_sem_provider_enum[OF fd] obtain zs where dist: "distinct zs" and enum_at: "set zs = dom d" by (elim exE conjE)
  let ?S = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  have both: "ri_config_rep G H T c (RIPPar F P)" by (rule ri_cpar_rep, fact cf, fact cp)
  have bothq: "ri_config_rep G H T c (RIPPar F Q)" by (rule ri_cpar_rep, fact cf, fact cq)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have cs: "ri_config_rep G H T c ?S"
    by (rule ri_sem_provider_rep, fact world, rule ri_config_rep_chart, fact cp, fact dem, fact pay, fact enum_at)
  from ri_sem_demand_class_step_rep[OF both dem, THEN iffD1, OF step_at] obtain W where
    raw: "ri_lts k (ri_chart_env G H c) T (RIPPar F P) (RIADemand (ri_realize_demand c d)) W"
    and aeq: "A = ri_config_class G H (ri_sem_demand_target G H T d) c W" by (elim exE conjE)
  have cw: "ri_config_rep G H (ri_sem_demand_target G H T d) c W"
    by (rule ri_sem_demand_endpoint, fact both, fact dem, fact raw)
  have ac: "A \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)"
    unfolding aeq by (rule ri_config_class_member, fact cw)
  from ri_sem_discharge_total[OF world dem pay ac] obtain B where dis: "ri_sem_discharge G H T d v A B" by (elim exE)
  have chp: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar F P))
      (ri_config_class G H T c (RIPPar ?S (RIPPar F P)))"
    by (rule ri_demand_challengeI, fact both, fact dem, fact pay, fact dist, fact enum_at)
  have chq: "ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar ?S (RIPPar F Q)))"
    by (rule ri_demand_challengeI, fact bothq, fact dem, fact pay, fact dist, fact enum_at)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar F P))) B"
    by (rule ri_demand_challenge_completion, fact step_at, fact dis, fact chp)
  from ri_cpar_supplied_tau_unary[OF nw cf cp cq cs rel attack] obtain Z where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S (RIPPar F Q))) Z"
    and end_rel: "ri_unary_closure (ri_cpar_image R) G H T B Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule exI[where x="ri_config_class G H T c (RIPPar ?S (RIPPar F Q))"],
    rule exI[where x=Z], rule conjI, fact dis, rule conjI, fact chq, rule conjI, fact run, fact end_rel)
qed

lemma ri_cpar_nwss_vin_field_unary:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_nwss_vin_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)" and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show ?thesis unfolding x y ri_nwss_vin_at_def
  proof (intro allI impI)
    fix d A v assume st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPPar F P)) d A"
      and pay: "ri_sem_supply_ok G H T d v"
    show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
      ri_demand_challenge G H T d v (ri_config_class G H T c (RIPPar F Q)) C \<and>
      ri_sem_tau_star k G H T C Z \<and> ri_unary_closure (ri_cpar_image R) G H T B Z"
      by (rule ri_cpar_demand_challenge_unary, fact nw, fact cf, fact cp, fact cq, fact rel, fact st, fact pay)
  qed
qed

end
