theory RI_Causal_Private_Right_Matching
  imports RI_Causal_Bound_Replay
begin

lemma ri_cpar_actual_private_input_match:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and mf: "m \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T F (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_causal R G H T (ri_config_class G H T c V) Z"
proof -
  let ?J = "G(m := Some K)"
  let ?E = "ri_chart_env G H c"
  let ?D = "?E(m := Some K)"
  let ?Out = "RIPNOut a m :: 'd ri_proc"
  have nf: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cq, fact mf)
  have env: "ri_chart_env ?J H c = ?D" by (rule ri_chart_public_single_env, fact mf)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact mf)
  have cs: "ri_config_rep ?J H T c S"
    by (rule ri_causal_rep_from_wf, fact cqj, unfold env,
      fact ri_lts_subject[OF bout, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have cy: "ri_config_rep ?J H T c Y"
    by (rule ri_causal_rep_from_wf, fact cqj, unfold env, rule ri_proc_subst_target, fact graph)
  from ri_causal_open_input_match[OF nw cp cq rel mf nm step graph] obtain Q' where
    cq': "ri_config_rep ?J H T c Q'"
    and related: "R ?J H T (ri_config_class ?J H T c Y) (ri_config_class ?J H T c Q')"
    and path: "ri_red_star k ?D T (RIPPar ?Out Q) Q'" by (elim exE conjE)
  have inner_run: "ri_red_star k ?D T (RIPPar S (RIPPar ?Out Q)) (RIPPar S Q')"
    by (rule ri_cpar_red_star_right, fact ri_config_rep_proc[OF cs, unfolded env], fact path)
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cq]]
  have outer_run: "ri_red_star k ?E T (RIPNew m K (RIPPar S (RIPPar ?Out Q))) (RIPNew m K (RIPPar S Q'))"
    by (rule ri_seal_red_star_new, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf, fact inner_run)
  have expose: "ri_sc ?E T (RIPPar F Q) (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_causal_bout_par_expose, fact bout, rule ri_config_rep_proc, fact cq)
  have src: "ri_config_rep G H T c (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_causal_rep_from_wf, fact cq, rule ri_sc_target, fact expose)
  have eq: "ri_config_class G H T c (RIPPar F Q) = ri_config_class G H T c (RIPNew m K (RIPPar S (RIPPar ?Out Q)))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cq, fact expose)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    unfolding eq by (rule ri_sem_tau_star_raw_reverse, fact src, fact outer_run)
  have causal_at: "ri_causal R ?J H T (ri_config_class ?J H T c Y) (ri_config_class ?J H T c Q')"
    by (rule ri_causal_base_nwss, fact nw, fact related)
  have closed: "ri_causal R G H T (ri_config_class G H T c (RIPNew m K (RIPPar S Y)))
      (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    by (rule ri_causal_common_par_close, fact nf, fact cy, fact cq', fact cs, fact causal_at)
  have end_eq: "ri_config_class G H T c (RIPNew m K (RIPPar S Y)) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_name_close_rep_wf, fact nf, rule ri_cpar_rep, fact cs, fact cy, fact terminal)
  have final_rel: "ri_causal R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    by (fact closed[unfolded end_eq])
  show ?thesis by (rule exI, rule conjI, fact run, fact final_rel)
qed

theorem ri_cpar_record_private_ncom_right_match:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_causal R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_private_ncom_raw[OF red leaf sender receiver mf] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and nf: "n \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T F (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_private_input_match, fact nw, fact cf, fact cp, fact cq, fact rel,
    fact mf, fact nm, fact bout, fact step, fact graph, fact terminal)
qed

end
