theory RI_Name_Prefix_Fresh
  imports RI_Name_Prefix_Challenge
begin

text \<open>The fresh challenge index is arbitrary and need not be the actual
binder of either prefix. Completion uses the already verified finite
avoidance theorem; the two closed continuations are compared before any
weak suffix is chosen.\<close>
theorem ri_nin_prefix_fresh_field:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
    and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C"
    and df: "d \<notin> dom G"
  shows "\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
    ri_fresh_challenge G H T u d L (ri_config_class G H T c (RIPNIn a b K Q)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_nwss_equiv k G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?D = "ri_name_res_class G H T K b (ri_config_class (G(b := Some K)) H T c Q)"
  have um: "u \<in> ri_refs G H" by (fact st[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF cp um, THEN iffD1, OF st] obtain n X where
    edge: "ri_lts k ?E T (RIPNIn a b K P) (RIANIn (ri_realize_ref c u) n L) X"
    and ce: "C = ri_name_res_class G H T L n (ri_config_class (G(n := Some L)) H T c X)" by (elim exE conjE)
  have lab: "ri_realize_ref c u = a \<and> L = K" by (rule ri_isolated_nin_label_exact, fact edge)
  note ae = lab[THEN conjunct1]
  note ke = lab[THEN conjunct2]
  note raw = edge[unfolded ae ke]
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cp, fact raw)
  have ne: "n \<notin> dom ?E" by (fact ri_lts_label[OF raw, unfolded ri_action_wf.simps, THEN conjunct2])
  have nc: "ri_config_rep (G(n := Some K)) H T c X" by (rule ri_nin_raw_open_at(1), fact cp, fact raw)
  have ox: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c X)"
    unfolding ce ke by (rule ri_nin_raw_open_at(3), fact cp, fact raw)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact st[unfolded ke])
  let ?A = "ri_config_class G H T c (RIPNew n K X)"
  have recv: "ri_fresh_receive G H T K C ?A" unfolding ri_fresh_receive_def
    by (rule conjI, fact cc, rule exI[where x=n], rule exI[where x="ri_config_class (G(n := Some K)) H T c X"],
        rule conjI, fact ox, rule ri_name_close_atI, fact nf, fact nc)
  note wf = ri_root_nwss_typed[OF rel]
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have ch: "?E a = Some RINameKind" by (fact ri_lts_label[OF raw, unfolded ri_action_wf.simps, THEN conjunct1])
  have def_edge: "ri_lts k ?E T (RIPNIn a b K Q) (RIANIn a b K) Q"
    by (rule ri_nin_prefix_direct, fact wf(2), fact ch, fact bf)
  have def_label: "ri_lts k ?E T (RIPNIn a b K Q) (RIANIn (ri_realize_ref c u) b K) Q"
    unfolding ae by (fact def_edge)
  have step_q: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K Q)) u K ?D"
    by (rule ri_nin_res_step_rep[THEN iffD2], fact cq, fact um, rule exI[where x=b], rule exI[where x=Q], rule conjI, fact def_label, rule refl)
  have bc: "ri_config_rep (G(b := Some K)) H T c Q" by (rule ri_nin_raw_open_at(1), fact cq, fact def_edge)
  have bg: "b \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cq, fact def_edge)
  have ob: "ri_name_res_open G H T K ?D b (ri_config_class (G(b := Some K)) H T c Q)"
    by (rule ri_nin_raw_open_at(3), fact cq, fact def_edge)
  have dc: "?D \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_q)
  let ?Z = "ri_config_class G H T c (RIPNew b K Q)"
  have recv_q: "ri_fresh_receive G H T K ?D ?Z" unfolding ri_fresh_receive_def
    by (rule conjI, fact dc, rule exI[where x=b], rule exI[where x="ri_config_class (G(b := Some K)) H T c Q"],
        rule conjI, fact ob, rule ri_name_close_atI, fact bg, fact bc)
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact st)
  from ri_fresh_challenge_exists_unique[where K=K, OF ri_config_class_member[OF cq] chan df] obtain B where
    chy: "ri_fresh_challenge G H T u d K (ri_config_class G H T c (RIPNIn a b K Q)) B" by (elim ex1E)
  have run: "ri_sem_tau k G H T B ?Z" by (rule ri_fresh_challenge_completion, fact step_q, fact recv_q, fact chy)
  have sc: "ri_sc (?E(n := Some K)) T X ((atom b \<rightleftharpoons> atom n) \<bullet> P)"
    by (rule ri_isolated_nin_residual, fact raw, fact bf, fact wf(1))
  have alpha: "RIPNew b K P = RIPNew n K ((atom b \<rightleftharpoons> atom n) \<bullet> P)"
    by (rule ri_new_typed_alpha, fact wf(1), fact ne)
  have closed: "ri_sc ?E T (RIPNew n K X) (RIPNew b K P)"
    unfolding alpha by (rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact ne, fact sc)
  have ca: "ri_config_rep G H T c (RIPNew n K X)" by (rule ri_name_close_rep_wf, fact nf, fact nc)
  have cz: "ri_config_rep G H T c (RIPNew b K Q)" by (rule ri_name_close_rep_wf, fact bg, fact bc)
  have ca_intended: "ri_config_rep G H T c (RIPNew b K P)" by (rule ri_causal_rep_from_wf, fact cp, rule ri_sc_target, fact closed)
  have eq: "?A = ri_config_class G H T c (RIPNew b K P)" by (rule ri_cpar_sc_class, fact ca, fact closed)
  have closed_rel: "ri_root_nwss k ?E T (RIPNew b K P) (RIPNew b K Q)" by (rule ri_root_nwss_new, fact bf, fact rel)
  have rr: "ri_nwss_equiv k G H T ?A ?Z"
    unfolding eq by (rule ri_root_nwss_promote_chart, fact ca_intended, fact cz, fact closed_rel)
  show ?thesis unfolding ke
    by (rule exI[where x="?A"], rule exI[where x=B], rule exI[where x="?Z"], rule conjI, fact recv,
        rule conjI, fact chy, rule conjI, rule ri_sem_tau_star_one, fact run, fact rr)
qed

end
