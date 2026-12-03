theory RI_Name_Prefix_Challenge
  imports RI_Root_Finite_Promotion
begin

lemma ri_nin_prefix_rep:
  fixes G :: "'d::fs ri_nctx"
  assumes world: "ri_world_wf G H T" and chart: "ri_chart_ok G H c"
    and ch: "ri_chart_env G H c a = Some RINameKind" and bf: "b \<notin> dom (ri_chart_env G H c)"
    and wf: "ri_proc_wf ((ri_chart_env G H c)(b := Some K)) T P"
  shows "ri_config_rep G H T c (RIPNIn a b K P)"
  unfolding ri_config_rep_def
  by (rule conjI, fact world, rule conjI, fact chart, rule ri_proc_wf.WFNIn,
      rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world, rule ri_world_finite_parts(2), fact world,
      rule ri_world_finite_parts(3), fact world, fact ch, fact bf, fact wf)

lemma ri_nin_prefix_direct:
  assumes pw: "ri_proc_wf (G(b := Some K)) T P" and ch: "G a = Some RINameKind"
    and bf: "b \<notin> dom G"
  shows "ri_lts k G T (RIPNIn a b K P) (RIANIn a b K) P"
proof -
  note fin = ri_proc_wf_finite[OF pw]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  have wf: "ri_proc_wf G T (RIPNIn a b K P)"
    by (rule ri_proc_wf.WFNIn, fact fg, fact fin[THEN conjunct2], fact ch, fact bf, fact pw)
  have ok: "ri_lts_ok G T (RIPNIn a b K P) (RIANIn a b K) P"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact wf, rule conjI, rule conjI, fact ch, fact bf, fact pw)
  show ?thesis by (rule ri_lts.LNIn, fact ch, fact bf, fact ok)
qed

text \<open>At an actual attacking residual, the original continuation is
compared by a noninjective graph, not by an assumed cancellation law.
The defender consumes precisely the supplied known reference (public or
handle) in one step.\<close>
theorem ri_nin_prefix_known_field:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPNIn a b K P)"
    and cq: "ri_config_rep G H T c (RIPNIn a b K Q)"
    and bf: "b \<notin> dom (ri_chart_env G H c)"
    and rel: "ri_root_nwss k ((ri_chart_env G H c)(b := Some K)) T P Q"
    and st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPNIn a b K P)) u L C"
    and decl: "ri_ref_kind G H w = Some L"
  shows "\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
    ri_known_challenge G H T u w L (ri_config_class G H T c (RIPNIn a b K Q)) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_nwss_equiv k G H T A Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?m = "ri_realize_ref c w"
  have um: "u \<in> ri_refs G H" by (fact st[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF cp um, THEN iffD1, OF st] obtain n X where
    edge: "ri_lts k ?E T (RIPNIn a b K P) (RIANIn (ri_realize_ref c u) n L) X"
    and ce: "C = ri_name_res_class G H T L n (ri_config_class (G(n := Some L)) H T c X)" by (elim exE conjE)
  have lab: "ri_realize_ref c u = a \<and> L = K" by (rule ri_isolated_nin_label_exact, fact edge)
  note ae = lab[THEN conjunct1]
  note ke = lab[THEN conjunct2]
  note raw = edge[unfolded ae ke]
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cp, fact raw)
  have nc: "ri_config_rep (G(n := Some K)) H T c X" by (rule ri_nin_raw_open_at(1), fact cp, fact raw)
  have ox: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c X)"
    unfolding ce ke by (rule ri_nin_raw_open_at(3), fact cp, fact raw)
  have wm: "w \<in> ri_refs G H" using decl unfolding ri_refs_declared by simp
  have md: "?E ?m = Some K" by (rule trans, rule ri_chart_ref_at, rule ri_config_rep_chart, fact cp, fact wm, fact decl[unfolded ke])
  note wf = ri_root_nwss_typed[OF rel]
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have ch: "?E a = Some RINameKind" by (fact ri_lts_label[OF raw, unfolded ri_action_wf.simps, THEN conjunct1])
  from ri_proc_name_receive[OF wf(1) fin[THEN conjunct1] bf md] obtain A where
    ga: "ri_proc_subst (?E(b := Some K)) T ?E T (id(b := ?m)) RI_X P A" and aw: "ri_proc_wf ?E T A" by (elim exE conjE)
  from ri_root_nwss_ncom_continuation[where G="?E" and n=b and a=a and b="?m", OF rel ch bf md ga] obtain B where
    gb: "ri_proc_subst (?E(b := Some K)) T ?E T (id(b := ?m)) RI_X Q B"
    and run: "ri_red k ?E T (RIPPar (RIPNOut a ?m) (RIPNIn a b K Q)) B"
    and rr: "ri_root_nwss k ?E T A B" by (elim exE conjE)
  from ri_known_receive_raw_total[OF nf decl[unfolded ke] nc] obtain Y where
    gy: "ri_known_receive_raw G H T n K w c X Y" and cy: "ri_config_rep G H T c Y" by (elim exE conjE)
  have sc: "ri_sc ?E T Y A"
    by (rule ri_isolated_nin_receive_exact, fact raw, fact bf, fact md, fact ga, fact gy[unfolded ri_known_receive_raw_def])
  have ca: "ri_config_rep G H T c A" by (rule ri_causal_rep_from_wf, fact cp, fact aw)
  have cb: "ri_config_rep G H T c B" by (rule ri_causal_rep_from_wf, fact cq, rule ri_root_nwss_typed(2), fact rr)
  have eq: "ri_config_class G H T c Y = ri_config_class G H T c A" by (rule ri_cpar_sc_class, fact cy, fact sc)
  have kc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact st[unfolded ke])
  have recv: "ri_known_receive_res G H T K w C (ri_config_class G H T c Y)"
    unfolding ri_known_receive_res_def
    by (rule conjI, fact kc, rule exI[where x=n], rule exI[where x="ri_config_class (G(n := Some K)) H T c X"],
        rule conjI, fact ox, rule ri_known_receiveI, fact nf, fact decl[unfolded ke], fact nc, fact gy)
  have chan: "ri_ref_kind G H u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact st)
  let ?S = "RIPPar (RIPNOut a ?m) (RIPNIn a b K Q)"
  have chq: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPNIn a b K Q)) (ri_config_class G H T c ?S)"
  proof -
    have orig: "ri_known_challenge G H T u w K (ri_config_class G H T c (RIPNIn a b K Q))
      (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) ?m) (RIPNIn a b K Q)))"
      by (rule ri_known_challengeI, fact cq, fact chan, fact decl[unfolded ke])
    show ?thesis by (fact orig[unfolded ae])
  qed
  have cs: "ri_config_rep G H T c ?S" by (rule ri_causal_rep_from_wf, fact cq, rule ri_red_source, fact run)
  have sem: "ri_sem_tau k G H T (ri_config_class G H T c ?S) (ri_config_class G H T c B)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact cs, rule exI[where x=B], rule conjI, fact run, rule refl)
  have end_rel: "ri_nwss_equiv k G H T (ri_config_class G H T c Y) (ri_config_class G H T c B)"
    unfolding eq by (rule ri_root_nwss_promote_chart, fact ca, fact cb, fact rr)
  show ?thesis unfolding ke
    by (rule exI[where x="ri_config_class G H T c Y"], rule exI[where x="ri_config_class G H T c ?S"],
        rule exI[where x="ri_config_class G H T c B"], rule conjI, fact recv, rule conjI, fact chq,
        rule conjI, rule ri_sem_tau_star_one, fact sem, fact end_rel)
qed

end
