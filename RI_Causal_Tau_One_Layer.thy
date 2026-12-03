theory RI_Causal_Tau_One_Layer
  imports RI_Causal_Local_Seal_BOut
begin

lemma ri_cpar_unary_common_close:
  fixes G :: "'d::fs ri_nctx"
  assumes rel_at: "ri_unary_closure R (G(n := Some K)) H T X Y"
    and cx: "ri_name_close_at G H T n K X U" and cy: "ri_name_close_at G H T n K Y V"
  shows "ri_unary_closure R G H T U V"
proof -
  from cx obtain c P where cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    unfolding ri_name_close_at_def by (elim conjE exE)
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T"
    unfolding xx by (rule ri_config_class_member, fact cp)
  have wf: "ri_world_wf (G(n := Some K)) H T" by (rule ri_config_carrier_world, fact xc)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact wf)
  have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
  obtain h :: ri_handle where ah: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
  have hf: "h \<notin> dom H" using ah by auto
  from ri_close_prom_seal_reverse[OF cx hf] obtain A where px: "ri_promotion G H T n h K X A"
    and sx: "ri_handle_seal G H T h K A U" by (elim exE conjE)
  from ri_close_prom_seal_reverse[OF cy hf] obtain B where py: "ri_promotion G H T n h K Y B"
    and sy: "ri_handle_seal G H T h K B V" by (elim exE conjE)
  have middle: "ri_unary_closure R G (H(h := Some K)) T A B"
    by (rule ri_unary_closure_prom, fact rel_at, fact px, fact py)
  show ?thesis by (rule ri_unary_closure_seal, fact middle, fact sx, fact sy)
qed

lemma ri_cpar_unary_common_par_close:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G"
    and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and cq: "ri_config_rep (G(n := Some K)) H T c Q"
    and cf: "ri_config_rep (G(n := Some K)) H T c F"
    and rel_at: "R (G(n := Some K)) H T
      (ri_config_class (G(n := Some K)) H T c P) (ri_config_class (G(n := Some K)) H T c Q)"
  shows "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c (RIPNew n K (RIPPar F P)))
    (ri_config_class G H T c (RIPNew n K (RIPPar F Q)))"
proof -
  have par_at: "ri_unary_closure (ri_cpar_image R) (G(n := Some K)) H T
    (ri_config_class (G(n := Some K)) H T c (RIPPar F P))
    (ri_config_class (G(n := Some K)) H T c (RIPPar F Q))"
    by (rule ri_unary_closure_base, rule ri_cpar_imageI, fact cf, fact cp, fact cq, fact rel_at)
  have cx: "ri_name_close_at G H T n K
    (ri_config_class (G(n := Some K)) H T c (RIPPar F P))
    (ri_config_class G H T c (RIPNew n K (RIPPar F P)))"
    by (rule ri_name_close_atI, fact nf, rule ri_cpar_rep, fact cf, fact cp)
  have cy: "ri_name_close_at G H T n K
    (ri_config_class (G(n := Some K)) H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPNew n K (RIPPar F Q)))"
    by (rule ri_name_close_atI, fact nf, rule ri_cpar_rep, fact cf, fact cq)
  show ?thesis by (rule ri_cpar_unary_common_close, fact par_at, fact cx, fact cy)
qed

lemma ri_cpar_actual_private_input_match_unary:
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
    ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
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
  have closed: "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c (RIPNew m K (RIPPar S Y)))
      (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    by (rule ri_cpar_unary_common_par_close, fact nf, fact cy, fact cq', fact cs, fact related)
  have end_eq: "ri_config_class G H T c (RIPNew m K (RIPPar S Y)) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_name_close_rep_wf, fact nf, rule ri_cpar_rep, fact cs, fact cy, fact terminal)
  have final_rel: "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPNew m K (RIPPar S Q')))"
    by (fact closed[unfolded end_eq])
  show ?thesis by (rule exI, rule conjI, fact run, fact final_rel)
qed

theorem ri_cpar_record_private_ncom_right_match_unary:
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
    ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_private_ncom_raw[OF red leaf sender receiver mf] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and nf: "n \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T F (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_private_input_match_unary, fact nw, fact cf, fact cp, fact cq, fact rel,
    fact mf, fact nm, fact bout, fact step, fact graph, fact terminal)
qed

lemma ri_cpar_actual_private_output_match_unary:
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
    ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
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
  have par_at: "ri_unary_closure (ri_cpar_image R) G ?H T (ri_config_class G ?H T ?c (RIPPar Y S)) (ri_config_class G ?H T ?c (RIPPar Y Q'))"
    by (rule ri_unary_closure_base, rule ri_cpar_imageI, fact cy, fact cs, fact cq', fact related[unfolded ae ze])
  have hm: "?c h = m" by (rule fun_upd_same)
  have sx: "ri_handle_seal G H T h K (ri_config_class G ?H T ?c (RIPPar Y S)) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y S)))"
    using ri_handle_sealI[OF hf ri_cpar_rep[OF cy cs]] unfolding hm by assumption
  have sy: "ri_handle_seal G H T h K (ri_config_class G ?H T ?c (RIPPar Y Q')) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')))"
    using ri_handle_sealI[OF hf ri_cpar_rep[OF cy cq']] unfolding hm by assumption
  have closed: "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T ?c (RIPNew m K (RIPPar Y S))) (ri_config_class G H T ?c (RIPNew m K (RIPPar Y Q')))"
    by (rule ri_unary_closure_seal, fact par_at, fact sx, fact sy)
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
  have final_rel: "ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPNew m K (RIPPar Q' Y)))"
    by (fact closed[unfolded eqs eqq es eq_end])
  show ?thesis by (rule exI, rule conjI, fact run, fact final_rel)
qed

theorem ri_cpar_record_private_ncom_left_match_unary:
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
    ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_private_ncom_raw_swapped[OF red leaf sender receiver mf] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and nf: "n \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and bout: "ri_lts k (ri_chart_env G H c) T P (RIABOut a m K) S"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPNew m K (RIPPar S Y)) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_private_output_match_unary, fact nw, fact cf, fact cp, fact cq, fact rel,
    fact mf, fact nm, fact bout, fact step, fact graph, fact terminal)
qed

theorem ri_cpar_nwss_tau_unary:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_unary_closure (ri_cpar_image R) G H T X Z"
proof -
  from ri_cpar_nwss_tau_or_private_crossing_record[OF nw cf cp cq rel attack] show ?thesis
  proof (rule disjE)
    assume matched: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_cpar_image R G H T X Z"
    from matched obtain Z where run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z"
      and image_at: "ri_cpar_image R G H T X Z" by (elim exE conjE)
    have end_rel: "ri_unary_closure (ri_cpar_image R) G H T X Z" by (rule ri_unary_closure_base, fact image_at)
    show ?thesis by (rule exI[where x=Z], rule conjI, fact run, fact end_rel)
  next
    assume private_at: "\<exists>V r J U L W a m n K A B i j.
      X = ri_config_class G H T c V \<and>
      ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      m \<notin> dom (ri_chart_env G H c) \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
    from private_at obtain V r J U L W a m n K A B i j where
      eq: "X = ri_config_class G H T c V"
      and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
      and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
      and mf: "m \<notin> dom (ri_chart_env G H c)"
      and sides: "(ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)" by (elim exE conjE)
    from sides have result_at: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
      ri_unary_closure (ri_cpar_image R) G H T (ri_config_class G H T c V) Z"
    proof (rule disjE)
      assume lr: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
      show ?thesis by (rule ri_cpar_record_private_ncom_right_match_unary, fact nw, fact cf, fact cp, fact cq, fact rel,
        fact red, fact leaf, fact lr[THEN conjunct1], fact lr[THEN conjunct2], fact mf)
    next
      assume rl: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
      show ?thesis by (rule ri_cpar_record_private_ncom_left_match_unary, fact nw, fact cf, fact cp, fact cq, fact rel,
        fact red, fact leaf, fact rl[THEN conjunct1], fact rl[THEN conjunct2], fact mf)
    qed
    show ?thesis unfolding eq by (fact result_at)
  qed
qed

lemma ri_cpar_nwss_tau_field_unary:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_nwss_tau_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)"
    and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show ?thesis unfolding x y ri_nwss_tau_at_def
  proof (intro allI impI)
    fix A assume attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) A"
    show "\<exists>B. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) B \<and> ri_unary_closure (ri_cpar_image R) G H T A B"
      by (rule ri_cpar_nwss_tau_unary, fact nw, fact cf, fact cp, fact cq, fact rel, fact attack)
  qed
qed

end
