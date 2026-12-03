theory RI_Causal_Packet_Replay
  imports RI_Causal_Output_Replay
begin

text \<open>Consume the attacker's indexed provider list as observations,
  but retain every matched defender provider as a parallel component.
  The child Out contract is needed at every related residual, not just
  the initial pair. This is a local matching contract, not Common Parallel.\<close>
theorem ri_causal_packet_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes field: "\<And>X Y. R G H T X Y \<Longrightarrow> ri_nwss_out_at k R G H T X Y"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (ri_demand_providers delta nu zs) S)"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (ri_demand_providers delta nu zs) Q'))"
  using cp cq exposed rel
proof (induction zs arbitrary: P Q)
  case Nil
  let ?G = "ri_chart_env G H c"
  have ex: "ri_sc ?G T P (RIPPar RIPZero S)"
    by (fact Nil.prems(3)[unfolded ri_demand_providers_def ri_test_list.simps])
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF ex]]
  have wz: "ri_proc_wf ?G T RIPZero" by (fact parts[THEN conjunct1])
  have ws: "ri_proc_wf ?G T S" by (fact parts[THEN conjunct2])
  have wq: "ri_proc_wf ?G T Q" by (rule ri_config_rep_proc, fact Nil.prems(2))
  have sc: "ri_sc ?G T P S"
    by (rule ri_sc.SCTrans, fact ex, rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact wz, fact ws, rule ri_sc_par_unit, fact ws)
  have pe: "ri_config_class G H T c P = ri_config_class G H T c S"
    by (rule ri_cpar_sc_class, fact Nil.prems(1), fact sc)
  have cz: "ri_config_rep G H T c RIPZero" by (rule ri_causal_rep_from_wf, fact Nil.prems(2), fact wz)
  have qsc: "ri_sc ?G T (RIPPar RIPZero Q) Q"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact wz, fact wq, rule ri_sc_par_unit, fact wq)
  have qe: "ri_config_class G H T c (RIPPar RIPZero Q) = ri_config_class G H T c Q"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cz, fact Nil.prems(2), fact qsc)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar RIPZero Q))"
    unfolding qe by (rule ri_sem_tau_star_refl, rule ri_config_class_member, fact Nil.prems(2))
  show ?case unfolding ri_demand_providers_def ri_test_list.simps
    by (rule exI[where x=Q], rule conjI, fact Nil.prems(2), rule conjI, fact Nil.prems(4)[unfolded pe], fact run)
next
  case (Cons z zs)
  let ?G = "ri_chart_env G H c"
  let ?O = "RIPVOut (the (delta z)) (nu z) :: 'd ri_proc"
  let ?K = "ri_demand_providers delta nu zs :: 'd ri_proc"
  have packet_eq: "ri_demand_providers delta nu (z # zs) = RIPPar ?O ?K"
    unfolding ri_demand_providers_def ri_test_list.simps by (rule refl)
  have ex: "ri_sc ?G T P (RIPPar (RIPPar ?O ?K) S)" by (fact Cons.prems(3)[unfolded packet_eq])
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF ex]]
  note inner = ri_completion_wf_par_components[OF parts[THEN conjunct1]]
  have wo: "ri_proc_wf ?G T ?O" by (fact inner[THEN conjunct1])
  have wk: "ri_proc_wf ?G T ?K" by (fact inner[THEN conjunct2])
  have ws: "ri_proc_wf ?G T S" by (fact parts[THEN conjunct2])
  have co: "ri_config_rep G H T c ?O" by (rule ri_causal_rep_from_wf, fact Cons.prems(1), fact wo)
  have ck: "ri_config_rep G H T c ?K" by (rule ri_causal_rep_from_wf, fact Cons.prems(1), fact wk)
  have cs: "ri_config_rep G H T c S" by (rule ri_causal_rep_from_wf, fact Cons.prems(1), fact ws)
  have exp1: "ri_sc ?G T P (RIPPar ?O (RIPPar ?K S))"
    by (rule ri_sc.SCTrans, fact ex, rule ri_sc_par_assoc_wf, fact wo, fact wk, fact ws)
  have out_at: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule field, fact Cons.prems(4))
  from ri_causal_replay_one[OF Cons.prems(1,2) exp1 out_at] obtain Q1 where
    cq1: "ri_config_rep G H T c Q1" and rel1: "R G H T (ri_config_class G H T c (RIPPar ?K S)) (ri_config_class G H T c Q1)"
    and run1: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?O Q1))"
    by (elim exE conjE)
  have cp1: "ri_config_rep G H T c (RIPPar ?K S)" by (rule ri_cpar_rep, fact ck, fact cs)
  have exp_rest: "ri_sc ?G T (RIPPar ?K S) (RIPPar ?K S)"
    by (rule ri_sc.SCRef, rule ri_config_rep_proc, fact cp1)
  from Cons.IH[OF cp1 cq1 exp_rest rel1] obtain Q' where cq': "ri_config_rep G H T c Q'"
    and rel': "R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q')"
    and run2: "ri_sem_tau_star k G H T (ri_config_class G H T c Q1) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (elim exE conjE)
  have lift: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?O Q1))
    (ri_config_class G H T c (RIPPar ?O (RIPPar ?K Q')))"
    by (rule ri_causal_sem_star_par, fact co, fact cq1, rule ri_cpar_rep, fact ck, fact cq', fact run2)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c Q)
    (ri_config_class G H T c (RIPPar ?O (RIPPar ?K Q')))"
    by (rule ri_sem_tau_star_trans, fact run1, fact lift)
  have eq: "ri_config_class G H T c (RIPPar (RIPPar ?O ?K) Q') = ri_config_class G H T c (RIPPar ?O (RIPPar ?K Q'))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, rule ri_cpar_rep, fact co, fact ck, fact cq',
        rule ri_sc_par_assoc_wf, fact wo, fact wk, rule ri_config_rep_proc, fact cq')
  have run_final: "ri_sem_tau_star k G H T (ri_config_class G H T c Q)
    (ri_config_class G H T c (RIPPar (ri_demand_providers delta nu (z # zs)) Q'))"
    unfolding packet_eq eq by (rule run)
  have result_package: "ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (ri_demand_providers delta nu (z # zs)) Q'))"
    by (rule conjI, fact cq', rule conjI, fact rel', fact run_final)
  show ?case by (rule exI[where x=Q'], fact result_package)
qed

end
