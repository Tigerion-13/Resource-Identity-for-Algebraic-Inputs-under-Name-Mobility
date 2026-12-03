theory RI_Causal_Private_Left_Matching
  imports RI_Causal_Private_Right_Matching
begin

text \<open>Use the bound-output field at a common fresh handle. Replay
  the actual opened suffix only AFTER placing the receiver under the same
  scope and performing the actual name-input substitution.\<close>
lemma ri_cpar_actual_private_output_match:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and mf: "m \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T P (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_causal R G H T (ri_config_class G H T c V) Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?D = "?E(m := Some K)"
  let ?Out = "RIPNOut a m :: 'd ri_proc"
  have ga: "?E a = Some RINameKind" by (fact ri_lts_label[OF bout, unfolded ri_action_wf.simps, THEN conjunct1])
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] ga] obtain u where
    ua: "ri_realize_ref c u = a" and uk: "ri_ref_kind G H u = Some RINameKind" by (elim exE conjE)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using uk by simp
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
  obtain h :: ri_handle where ah: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
  have hf: "h \<notin> dom H" using ah by auto
  let ?H = "H(h := Some K)"
  let ?c = "c(h := m)"
  let ?S = "ri_config_class G ?H T ?c S"
  let ?C = "ri_handle_res_class G H T K h ?S"
  have cs: "ri_config_rep G ?H T ?c S" by (rule ri_bout_endpoint, fact cp, fact hf, fact bout)
  have vis: "ri_bout_class_step k G H T (ri_config_class G H T c P) u K h ?S"
    by (rule ri_bout_class_step_rep[OF cp um hf, THEN iffD2], rule exI[where x=m], rule exI[where x=S],
      rule conjI, fact bout[folded ua], rule refl)
  have strong_at: "ri_bout_res_step k G H T (ri_config_class G H T c P) u K ?C"
    unfolding ri_bout_res_step_def by (rule exI[where x=h], rule exI[where x="?S"], rule conjI, fact vis, rule refl)
  have carrier: "?C \<in> ri_handle_res_carrier G H T K"
    by (rule ri_handle_res_carrier_intro, fact hf, rule ri_config_class_member, fact cs)
  have open_at: "ri_handle_res_open G H T K ?C h ?S"
    unfolding ri_handle_res_open_rep by (rule ri_handle_res_alpha_refl, fact hf, rule ri_config_class_member, fact cs)
  from ri_nwss_bout_match[OF nw rel strong_at hf] obtain D A Z where
    weak_at: "ri_weak_bout_res k G H T (ri_config_class G H T c Q) u K D"
    and oa: "ri_handle_res_open G H T K ?C h A"
    and oz: "ri_handle_res_open G H T K D h Z" and related: "R G ?H T A Z" by (elim exE conjE)
  have uniq: "\<exists>!U. ri_handle_res_open G H T K ?C h U" by (rule ri_handle_res_open_total_unique, fact carrier, fact hf)
  have ae: "A = ?S" using uniq oa open_at by blast
  have weak_open: "ri_weak_bout_at k G H T (ri_config_class G H T c Q) u K h Z"
    by (rule ri_weak_bout_res_open_iff[THEN iffD1], rule ri_weak_bout_res_target, fact weak_at, fact oz, fact weak_at)
  from ri_causal_weak_bout_fixed[OF cq um hf mf weak_open] obtain M N Q' where
    pre: "ri_red_star k ?E T Q M" and visible: "ri_lts k ?E T M (RIABOut (ri_realize_ref c u) m K) N"
    and tail_at: "ri_red_star k ?D T N Q'" and cq': "ri_config_rep G ?H T ?c Q'"
    and ze: "Z = ri_config_class G ?H T ?c Q'" by (elim exE conjE)
  have cm: "ri_config_rep G H T c M" by (rule ri_cpar_star_rep, fact cq, fact pre)
  have bout_m: "ri_lts k ?E T M (RIABOut a m K) N" by (fact visible[unfolded ua])
  have cn: "ri_config_rep G ?H T ?c N" by (rule ri_bout_endpoint, fact cm, fact hf, fact bout_m)
  have env: "ri_chart_env G ?H ?c = ?D" by (rule ri_chart_handle_single_env, rule ri_config_rep_chart, fact cp, fact hf, fact mf)
  have cy: "ri_config_rep G ?H T ?c Y"
    by (rule ri_causal_rep_from_wf, fact cs, unfold env, rule ri_proc_subst_target, fact graph)
  have raw_in: "ri_lts k ?D T F (RIANIn a n K) X"
    by (rule ri_causal_fresh_input_graph_open(1), fact step, fact mf, fact nm, fact graph)
  have raw_graph: "ri_proc_subst (?D(n := Some K)) T ?D T (id(n := m)) RI_X X Y"
    by (rule ri_causal_fresh_input_graph_open(2), fact step, fact mf, fact nm, fact graph)
  have comm_at: "ri_red k ?D T (RIPPar ?Out F) Y"
    by (rule ri_lts_nin_full_red, fact raw_in, rule fun_upd_same, fact raw_graph)
  have edge: "ri_red k ?D T (RIPPar N (RIPPar ?Out F)) (RIPPar N Y)"
    by (rule ri_red.ActRight, fact ri_config_rep_proc[OF cn, unfolded env], fact comm_at)
  have suffix: "ri_red_star k ?D T (RIPPar N Y) (RIPPar Q' Y)"
    by (rule ri_cpar_red_star_left, fact ri_config_rep_proc[OF cy, unfolded env], fact tail_at)
  have one_at: "ri_red_star k ?D T (RIPPar N (RIPPar ?Out F)) (RIPPar N Y)"
    by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_refl, fact edge)
  have inside: "ri_red_star k ?D T (RIPPar N (RIPPar ?Out F)) (RIPPar Q' Y)"
    by (rule rtranclp_trans, fact one_at, fact suffix)
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cf]]
  have outside: "ri_red_star k ?E T (RIPNew m K (RIPPar N (RIPPar ?Out F))) (RIPNew m K (RIPPar Q' Y))"
    by (rule ri_seal_red_star_new, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf, fact inside)
  have exposure: "ri_sc ?E T (RIPPar F M) (RIPNew m K (RIPPar N (RIPPar ?Out F)))"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cf, rule ri_config_rep_proc, fact cm,
        rule ri_causal_bout_par_expose, fact bout_m, rule ri_config_rep_proc, fact cf)
  have src: "ri_config_rep G H T c (RIPNew m K (RIPPar N (RIPPar ?Out F)))"
    by (rule ri_causal_rep_from_wf, fact cf, rule ri_sc_target, fact exposure)
  have eq: "ri_config_class G H T c (RIPPar F M) = ri_config_class G H T c (RIPNew m K (RIPPar N (RIPPar ?Out F)))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cm, fact exposure)
  have pre_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F M))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cf, fact cq,
        rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact pre)
  have middle_run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F M))
      (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    unfolding eq by (rule ri_sem_tau_star_raw_reverse, fact src, fact outside)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    by (rule ri_sem_tau_star_trans, fact pre_run, fact middle_run)
  have child: "ri_causal R G ?H T ?S (ri_config_class G ?H T ?c Q')"
    by (rule ri_causal_base_nwss, fact nw, fact related[unfolded ae ze])
  have par_at: "ri_causal R G ?H T (ri_config_class G ?H T ?c (RIPPar Y S)) (ri_config_class G ?H T ?c (RIPPar Y Q'))"
    by (rule ri_causal.CPar, fact child, fact cs, fact cq', fact cy)
  have hm: "?c h = m" by (rule fun_upd_same)
  have sx: "ri_handle_seal G H T h K (ri_config_class G ?H T ?c (RIPPar Y S)) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y S)))"
    using ri_handle_sealI[OF hf ri_cpar_rep[OF cy cs]] unfolding hm by assumption
  have sy: "ri_handle_seal G H T h K (ri_config_class G ?H T ?c (RIPPar Y Q')) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')))"
    using ri_handle_sealI[OF hf ri_cpar_rep[OF cy cq']] unfolding hm by assumption
  have closed: "ri_causal R G H T (ri_config_class G H T ?c (RIPNew m K (RIPPar Y S))) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')))"
    by (rule ri_causal.CSeal, fact par_at, fact sx, fact sy)
  have chart_points: "\<forall>g\<in>dom H. (0::perm) \<bullet> (?c g) = c g"
  proof (rule ballI)
    fix g assume gd: "g \<in> dom H"
    have gh: "g \<noteq> h" using gd hf by auto
    show "(0::perm) \<bullet> (?c g) = c g" using gh by (simp add: permute_zero)
  qed
  have same_chart: "ri_chart_refresh G H T ?c c 0"
    unfolding ri_chart_refresh_def
    by (rule conjI, rule ri_base_fixes_zero, rule conjI, fact chart_points, rule ri_name_only_zero)
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cf)
  have cs_closed: "ri_config_rep G H T ?c (RIPNew m K (RIPPar Y S))"
    using ri_config_seal_rep[OF ri_cpar_rep[OF cy cs] hf] unfolding hm by assumption
  have cq_closed: "ri_config_rep G H T ?c (RIPNew m K (RIPPar Y Q'))"
    using ri_config_seal_rep[OF ri_cpar_rep[OF cy cq'] hf] unfolding hm by assumption
  have os: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y S)) c (0 \<bullet> RIPNew m K (RIPPar Y S))"
    by (rule ri_config_refresh_rep, fact cs_closed, fact chart, fact same_chart)
  have oq: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y Q')) c (0 \<bullet> RIPNew m K (RIPPar Y Q'))"
    by (rule ri_config_refresh_rep, fact cq_closed, fact chart, fact same_chart)
  have os0: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y S)) c (RIPNew m K (RIPPar Y S))"
    by (fact os[unfolded permute_zero])
  have oq0: "ri_config_orbit G H T ?c (RIPNew m K (RIPPar Y Q')) c (RIPNew m K (RIPPar Y Q'))"
    by (fact oq[unfolded permute_zero])
  have eqs: "ri_config_class G H T ?c (RIPNew m K (RIPPar Y S)) = ri_config_class G H T c (RIPNew m K (RIPPar Y S))"
    by (rule ri_config_class_eq[THEN iffD2], fact cs_closed, rule ri_config_orbit_rep(2), fact os0, fact os0)
  have eqq: "ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')) = ri_config_class G H T c (RIPNew m K (RIPPar Y Q'))"
    by (rule ri_config_class_eq[THEN iffD2], fact cq_closed, rule ri_config_orbit_rep(2), fact oq0, fact oq0)
  have scs: "ri_sc ?E T (RIPNew m K (RIPPar Y S)) V"
    by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf,
      rule ri_sc_par_comm_wf, fact ri_config_rep_proc[OF cy, unfolded env], fact ri_config_rep_proc[OF cs, unfolded env], fact terminal)
  have scq: "ri_sc ?E T (RIPNew m K (RIPPar Y Q')) (RIPNew m K (RIPPar Q' Y))"
    by (rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf,
      rule ri_sc_par_comm_wf, fact ri_config_rep_proc[OF cy, unfolded env], fact ri_config_rep_proc[OF cq', unfolded env])
  have cps: "ri_config_rep G H T c (RIPNew m K (RIPPar Y S))" by (rule ri_causal_rep_from_wf, fact cf, rule ri_sc_source, fact scs)
  have cpq: "ri_config_rep G H T c (RIPNew m K (RIPPar Y Q'))" by (rule ri_causal_rep_from_wf, fact cf, rule ri_sc_source, fact scq)
  have es: "ri_config_class G H T c (RIPNew m K (RIPPar Y S)) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, fact cps, fact scs)
  have eq_end: "ri_config_class G H T c (RIPNew m K (RIPPar Y Q')) = ri_config_class G H T c (RIPNew m K (RIPPar Q' Y))"
    by (rule ri_cpar_sc_class, fact cpq, fact scq)
  have final_rel: "ri_causal R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    by (fact closed[unfolded eqs eqq es eq_end])
  show ?thesis by (rule exI, rule conjI, fact run, fact final_rel)
qed

theorem ri_cpar_record_private_ncom_left_match:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
    and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_causal R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_private_ncom_raw_swapped[OF red leaf sender receiver mf] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and nf: "n \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T P (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_private_output_match, fact nw, fact cf, fact cp, fact cq, fact rel,
    fact mf, fact nm, fact bout, fact step, fact graph, fact terminal)
qed

end
