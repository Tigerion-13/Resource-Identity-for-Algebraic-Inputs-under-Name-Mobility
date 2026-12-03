theory RI_Pack_Public_Inputs
  imports RI_Pack_Public_Close
begin

lemma ri_pack_supplied_public_tau:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q" and sw: "ri_proc_wf G T S"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar S P)) A"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar S Q)) Z \<and> ri_pack_candidate k G H T A Z"
proof -
  have pair_at: "ri_pack_candidate k G H T (ri_config_class G H T c (RIPPar S P)) (ri_config_class G H T c (RIPPar S Q))"
    by (rule ri_pack_candidate_public_par, fact rel, fact cp, fact cq, fact sw)
  have field_at: "ri_nwss_tau_at k (ri_pack_candidate k) G H T (ri_config_class G H T c (RIPPar S P)) (ri_config_class G H T c (RIPPar S Q))"
    by (rule ri_pack_candidate_tau, fact pair_at)
  show ?thesis using field_at attack unfolding ri_nwss_tau_at_def by blast
qed

lemma ri_pack_known_public_match:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c P) (RIPublic a) K C"
    and decl: "G b = Some K"
  shows "\<exists>A B Z. ri_known_receive_res G H T K (RIPublic b) C A \<and>
    ri_known_challenge G H T (RIPublic a) (RIPublic b) K (ri_config_class G H T c Q) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
proof -
  let ?u = "RIPublic a"
  let ?w = "RIPublic b"
  let ?S = "RIPNOut a b :: 'd ri_proc"
  have chan: "ri_ref_kind G H ?u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have chan_at: "G a = Some RINameKind" by (fact chan[unfolded ri_ref_kind.simps])
  have dec: "ri_ref_kind G H ?w = Some K" unfolding ri_ref_kind.simps by (fact decl)
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cp]]
  have sw: "ri_proc_wf G T ?S" by (rule ri_proc_wf.WFNOut, fact fin(1), fact fin(3), fact chan_at, fact decl)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_known_receive_res_exists_unique[OF cc dec] obtain A where recv_at: "ri_known_receive_res G H T K ?w C A" by blast
  have chp0: "ri_known_challenge G H T ?u ?w K (ri_config_class G H T c P)
    (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c ?u) (ri_realize_ref c ?w)) P))"
    by (rule ri_known_challengeI, fact cp, fact chan, fact dec)
  have chq0: "ri_known_challenge G H T ?u ?w K (ri_config_class G H T c Q)
    (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c ?u) (ri_realize_ref c ?w)) Q))"
    by (rule ri_known_challengeI, fact cq, fact chan, fact dec)
  have chp: "ri_known_challenge G H T ?u ?w K (ri_config_class G H T c P) (ri_config_class G H T c (RIPPar ?S P))"
    by (fact chp0[unfolded ri_realize_ref.simps])
  have chq: "ri_known_challenge G H T ?u ?w K (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?S Q))"
    by (fact chq0[unfolded ri_realize_ref.simps])
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S P)) A"
    by (rule ri_known_challenge_completion, fact step_at, fact recv_at, fact chp)
  from ri_pack_supplied_public_tau[OF rel cp cq sw attack] obtain Z where
    run_at: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S Q)) Z"
    and rr: "ri_pack_candidate k G H T A Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x="ri_config_class G H T c (RIPPar ?S Q)"], rule exI[where x=Z],
    rule conjI, fact recv_at, rule conjI, fact chq, rule conjI, fact run_at, fact rr)
qed

lemma ri_pack_public_supply_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and pay: "ri_sem_supply_ok G H T d v"
    and pub: "\<And>z u. d z = Some u \<Longrightarrow> \<exists>a. u = RIPublic a"
    and sub: "set zs \<subseteq> dom d"
  shows "ri_proc_wf G T (ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc)"
proof -
  have raw: "ri_demand_assignment G T (ri_realize_demand c d) v"
  proof (unfold ri_demand_assignment_def, intro allI impI)
    fix z :: ri_vvar and a :: ri_name
    assume at: "ri_realize_demand c d z = Some a"
    obtain u where row: "d z = Some u" and eq: "a = ri_realize_ref c u" using at unfolding ri_realize_demand_def by (cases "d z") auto
    from pub[OF row] obtain b where ub: "u = RIPublic b" by (elim exE)
    from ri_sem_supply_row[OF pay row] obtain D where kind: "ri_ref_kind G H u = Some (RIValueKind D)" and adm: "ri_value_adm T (v z) D" by (elim exE conjE)
    have ab: "a = b" by (fact eq[unfolded ub ri_realize_ref.simps])
    have dec: "G a = Some (RIValueKind D)" unfolding ab by (fact kind[unfolded ub ri_ref_kind.simps])
    show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (v z) D" by (rule exI[where x=D], rule conjI, fact dec, fact adm)
  qed
  have ds: "set zs \<subseteq> dom (ri_realize_demand c d)" unfolding ri_realize_demand_dom by (fact sub)
  show ?thesis by (rule ri_demand_providers_wf, fact fg, fact ft, fact raw, fact ds)
qed

text \<open>All supplied indices are retained, including several indices
  naming the same public subject. No injectivity of the demand map is used.\<close>
theorem ri_pack_demand_public_match:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and step_at: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d A"
    and pay: "ri_sem_supply_ok G H T d v"
    and pub: "\<And>z u. d z = Some u \<Longrightarrow> \<exists>a. u = RIPublic a"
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
  have sw: "ri_proc_wf G T ?S"
    by (rule ri_pack_public_supply_wf[where H=H], fact fin(1), fact fin(3), fact pay, rule pub, assumption, unfold enum_at, rule subset_refl)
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
  from ri_pack_supplied_public_tau[OF rel cp cq sw attack] obtain Z where
    run_at: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S Q)) Z" and rr: "ri_pack_candidate k G H T B Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule exI[where x="ri_config_class G H T c (RIPPar ?S Q)"], rule exI[where x=Z],
    rule conjI, fact dis, rule conjI, fact chq, rule conjI, fact run_at, fact rr)
qed

end
