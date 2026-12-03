theory RI_Causal_Spectator_VSync
  imports RI_Causal_Packet_Replay
begin

text \<open>Complete the actual supplied receiver after replaying the
  entire indexed packet. The same residual S from the source extraction
  is related to the final defender residual; Y is the original receive
  endpoint and is now the common spectator.\<close>
lemma ri_cpar_spectator_demand_match:
  fixes G :: "'d::fs ri_nctx"
  assumes field: "\<And>X Z. R G H T X Z \<Longrightarrow> ri_nwss_out_at k R G H T X Z"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (ri_demand_providers delta nu zs) S)"
    and pay: "ri_demand_assignment (ri_chart_env G H c) T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIADemand delta) B"
    and graph: "ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T delta)
      (ri_chart_env G H c) T id (ri_demand_subst (dom delta) nu) B Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (ri_demand_providers delta nu zs) Q')) \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar Y Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?K = "ri_demand_providers delta nu zs :: 'd ri_proc"
  have ex: "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (rule ri_causal_packet_replay, (rule field; assumption), fact cp, fact cq, fact exposed, fact rel)
  from ex obtain Q' where cq': "ri_config_rep G H T c Q'"
    and rel': "R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q')"
    and replay: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (elim exE conjE)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF exposed]]
  have wk: "ri_proc_wf ?G T ?K" by (fact parts[THEN conjunct1])
  have ws: "ri_proc_wf ?G T S" by (fact parts[THEN conjunct2])
  have wf: "ri_proc_wf ?G T F" by (rule ri_config_rep_proc, fact cf)
  have wq: "ri_proc_wf ?G T Q'" by (rule ri_config_rep_proc, fact cq')
  have ck: "ri_config_rep G H T c ?K" by (rule ri_causal_rep_from_wf, fact cp, fact wk)
  have cs: "ri_config_rep G H T c S" by (rule ri_causal_rep_from_wf, fact cp, fact ws)
  have replay_lift: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPPar F (RIPPar ?K Q')))"
    by (rule ri_causal_sem_star_par, fact cf, fact cq, rule ri_cpar_rep, fact ck, fact cq', fact replay)
  have sc: "ri_sc ?G T (RIPPar F (RIPPar ?K Q')) (RIPPar (RIPPar ?K F) Q')"
    by (rule ri_sc.SCTrans, rule ri_sc_par_swap_heads, fact wf, fact wk, fact wq,
        rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact wk, fact wf, fact wq)
  have source_eq: "ri_config_class G H T c (RIPPar F (RIPPar ?K Q')) =
    ri_config_class G H T c (RIPPar (RIPPar ?K F) Q')"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, rule ri_cpar_rep, fact ck, fact cq', fact sc)
  have recv: "ri_red k ?G T (RIPPar ?K F) Y"
    by (rule ri_lts_demand_full_red, fact step, fact pay, fact dz, fact sz, fact graph)
  have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_red_rep, rule ri_cpar_rep, fact ck, fact cf, fact recv)
  have raw: "ri_red k ?G T (RIPPar (RIPPar ?K F) Q') (RIPPar Y Q')"
    by (rule ri_red.ActLeft, fact recv, fact wq)
  have final_step: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPPar ?K F) Q'))
    (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_sem_tau_rep[THEN iffD2], rule ri_cpar_rep, rule ri_cpar_rep, fact ck, fact cf, fact cq',
        rule exI[where x="RIPPar Y Q'"], rule conjI, fact raw, rule refl)
  have defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_sem_tau_star_trans, fact replay_lift[unfolded source_eq], rule ri_sem_tau_star_one, fact final_step)
  have end_sc: "ri_sc ?G T (RIPPar Y S) V"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cy, fact ws, fact terminal)
  have end_eq: "ri_config_class G H T c (RIPPar Y S) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cy, fact cs, fact end_sc)
  have rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar Y S)) (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_cpar_imageI, fact cy, fact cs, fact cq', fact rel')
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact rel', rule conjI, fact replay,
      rule conjI, fact defender, fact rel_end[unfolded end_eq])
qed

end
