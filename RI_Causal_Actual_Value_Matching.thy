theory RI_Causal_Actual_Value_Matching
  imports RI_Causal_Demand_Abstraction
begin

text \<open>One actual supplied demand, with its original terminal SC.
  Invoke the child's VIn field on that residual. The defender is the
  actual finite Tau path required by VIn, not a weak demand transition.
  A zero-length defender path is permitted and SC is not counted as Tau.\<close>
lemma ri_cpar_actual_demand_match:
  fixes G :: "'d::fs ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q"
    and ok: "ri_demand_ok (ri_chart_env G H c) T delta"
    and pay: "ri_demand_assignment (ri_chart_env G H c) T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (ri_demand_providers delta nu zs) S)"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIADemand delta) B"
    and graph: "ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T delta)
      (ri_chart_env G H c) T id (ri_demand_subst (dom delta) nu) B Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V"
    and field: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>d Q'. ri_sem_demand_ok G H T d \<and> ri_realize_demand c d = delta \<and>
    ri_sem_supply_ok G H T d nu \<and>
    ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d
      (ri_config_class G H (ri_sem_demand_target G H T d) c B) \<and>
    ri_sem_discharge G H T d nu (ri_config_class G H (ri_sem_demand_target G H T d) c B)
      (ri_config_class G H T c Y) \<and>
    ri_red_star k (ri_chart_env G H c) T (RIPPar (ri_demand_providers delta nu zs) Q) Q' \<and>
    R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar S Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar S Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?Packet = "ri_demand_providers delta nu zs :: 'd ri_proc"
  let ?Y = "ri_config_class G H T c Y"
  from ri_causal_semantic_demand_receive[OF cp ok ne pay step graph] obtain d where
    sem: "ri_sem_demand_ok G H T d" and real: "ri_realize_demand c d = delta"
    and dom_eq: "dom d = dom delta" and supply_ok: "ri_sem_supply_ok G H T d nu"
    and input: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d
      (ri_config_class G H (ri_sem_demand_target G H T d) c B)"
    and recv: "ri_sem_discharge G H T d nu (ri_config_class G H (ri_sem_demand_target G H T d) c B) ?Y"
    and cy: "ri_config_rep G H T c Y" by (elim exE conjE)
  let ?C = "ri_config_class G H (ri_sem_demand_target G H T d) c B"
  have enum: "set zs = dom d" by (rule trans, fact sz, fact dom_eq[symmetric])
  have parts: "ri_proc_wf ?G T ?Packet \<and> ri_proc_wf ?G T S"
    by (rule ri_completion_wf_par_components, rule ri_sc_target, fact exposed)
  have cs: "ri_config_rep G H T c S" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cf, rule conjI, rule ri_config_rep_chart, fact cf, fact parts[THEN conjunct2])
  have co: "ri_config_rep G H T c ?Packet" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cf, rule conjI, rule ri_config_rep_chart, fact cf, fact parts[THEN conjunct1])
  have ex: "\<exists>A0 C0 Z. ri_sem_discharge G H T d nu ?C A0 \<and>
    ri_demand_challenge G H T d nu (ri_config_class G H T c Q) C0 \<and>
    ri_sem_tau_star k G H T C0 Z \<and> R G H T A0 Z"
    using field input supply_ok unfolding ri_nwss_vin_at_def by blast
  from ex obtain A0 C0 Z where recv0: "ri_sem_discharge G H T d nu ?C A0"
    and challenge: "ri_demand_challenge G H T d nu (ri_config_class G H T c Q) C0"
    and run: "ri_sem_tau_star k G H T C0 Z" and rel: "R G H T A0 Z" by (elim exE conjE)
  have ae: "A0 = ?Y" by (rule ri_sem_discharge_unique, fact recv0, fact recv)
  have ce0: "C0 = ri_config_class G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) nu zs) Q)"
    by (rule ri_demand_challenge_rep, fact challenge, fact cq, rule refl, fact dz, fact enum)
  have ce: "C0 = ri_config_class G H T c (RIPPar ?Packet Q)" by (fact ce0[unfolded real])
  have packet_q: "ri_config_rep G H T c (RIPPar ?Packet Q)" by (rule ri_cpar_rep, fact co, fact cq)
  have rex: "\<exists>Q'. ri_red_star k ?G T (RIPPar ?Packet Q) Q' \<and> Z = ri_config_class G H T c Q'"
    by (rule ri_sem_tau_star_rep[THEN iffD1], fact packet_q, fact run[unfolded ce])
  from rex obtain Q' where raw: "ri_red_star k ?G T (RIPPar ?Packet Q) Q'"
    and ze: "Z = ri_config_class G H T c Q'" by (elim exE conjE)
  have cq': "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact packet_q, fact raw)
  have related: "R G H T ?Y (ri_config_class G H T c Q')" by (fact rel[unfolded ae ze])
  have pre: "ri_sc ?G T (RIPPar F Q) (RIPPar S (RIPPar ?Packet Q))"
    by (rule ri_cpar_selected_source, fact exposed, rule ri_config_rep_proc, fact cq)
  have source_eq: "ri_config_class G H T c (RIPPar F Q) = ri_config_class G H T c (RIPPar S (RIPPar ?Packet Q))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cq, fact pre)
  have lifted: "ri_red_star k ?G T (RIPPar S (RIPPar ?Packet Q)) (RIPPar S Q')"
    by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cs, fact raw)
  have defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q'))"
    unfolding source_eq by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cs, fact packet_q, fact lifted)
  have te: "ri_config_class G H T c (RIPPar S Y) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, fact cy, fact terminal)
  have rel0: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S Y)) (ri_config_class G H T c (RIPPar S Q'))"
    by (rule ri_cpar_imageI, fact cs, fact cy, fact cq', fact related)
  have rel_end: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar S Q'))"
    by (fact rel0[unfolded te])
  show ?thesis by (rule exI[where x=d], rule exI[where x=Q'], rule conjI, fact sem, rule conjI, fact real,
      rule conjI, fact supply_ok, rule conjI, fact input, rule conjI, fact recv, rule conjI, fact raw,
      rule conjI, fact related, rule conjI, fact defender, fact rel_end)
qed

end
