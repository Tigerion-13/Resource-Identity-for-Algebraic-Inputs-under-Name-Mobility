theory RI_Causal_Fresh_Input_Open
  imports RI_Causal_Private_Close
begin

text \<open>Do not close the receiving derivative before adding the sender's
  residual. Use public monotonicity followed by the known-input clause in
  the enlarged world. This preserves the actual fresh-receive graph.\<close>
lemma ri_causal_public_open_rep:
  assumes cp: "ri_config_rep G H T c P" and mf: "m \<notin> dom (ri_chart_env G H c)"
  shows "ri_config_rep (G(m := Some K)) H T c P"
    and "ri_public_extension G H T (G(m := Some K)) (ri_config_class G H T c P)
      (ri_config_class (G(m := Some K)) H T c P)"
proof -
  have nf: "m \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact mf)
  have ex_at: "ri_ctx_extends G (G(m := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  have fin: "finite (dom (G(m := Some K)))"
    by (rule ri_ctx_update_finite, rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have chart: "ri_chart_ok (G(m := Some K)) H c" by (rule ri_chart_public_single, rule ri_config_rep_chart, fact cp, fact mf)
  show "ri_config_rep (G(m := Some K)) H T c P"
    by (rule ri_config_public_rep, fact cp, fact ex_at, fact fin, fact chart)
  show "ri_public_extension G H T (G(m := Some K)) (ri_config_class G H T c P)
      (ri_config_class (G(m := Some K)) H T c P)"
    unfolding ri_public_extension_def
    by (rule conjI, fact ex_at, rule conjI, fact fin, rule exI[where x=c], rule exI[where x=P],
        rule conjI, fact cp, rule conjI, fact chart, rule conjI, rule refl, rule refl)
qed

lemma ri_causal_fresh_input_graph_open:
  assumes step: "ri_lts k G T P (RIANIn a n K) X"
    and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and graph: "ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
  shows "ri_lts k (G(m := Some K)) T P (RIANIn a n K) X"
    and "ri_proc_subst ((G(m := Some K))(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
proof -
  let ?J = "G(m := Some K)"
  have nf: "n \<notin> dom G" by (fact ri_lts_label[OF step, unfolded ri_action_wf.simps, THEN conjunct2])
  show "ri_lts k ?J T P (RIANIn a n K) X"
    by (rule ri_lts_nin_weaken_one, fact step, fact mf, rule not_sym, fact nm)
  note fin = ri_proc_wf_finite[OF ri_lts_source[OF step]]
  have nb: "n \<notin> dom ?J" using nf nm unfolding ri_scope_dom_update by auto
  have pair_at: "ri_subst_pair (?J(n := Some K)) T ?J T (id(n := m)) RI_X"
    by (rule ri_name_completion_pair, rule ri_ctx_update_finite, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact nb, rule fun_upd_same)
  show "ri_proc_subst (?J(n := Some K)) T ?J T (id(n := m)) RI_X X Y"
    by (rule ri_proc_subst_context_extension, fact graph, fact pair_at,
      rule ri_ctx_extends_update_same, rule ri_ctx_fresh_extend, fact mf,
      simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_maps_agree_def)
qed

lemma ri_causal_open_input_match:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and mf: "m \<notin> dom (ri_chart_env G H c)" and nm: "n \<noteq> m"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T ((ri_chart_env G H c)(m := Some K)) T (id(n := m)) RI_X X Y"
  shows "\<exists>Q'. ri_config_rep (G(m := Some K)) H T c Q' \<and>
    R (G(m := Some K)) H T (ri_config_class (G(m := Some K)) H T c Y) (ri_config_class (G(m := Some K)) H T c Q') \<and>
    ri_red_star k ((ri_chart_env G H c)(m := Some K)) T (RIPPar (RIPNOut a m) Q) Q'"
proof -
  let ?J = "G(m := Some K)"
  let ?E = "ri_chart_env G H c"
  have env: "ri_chart_env ?J H c = ?E(m := Some K)" by (rule ri_chart_public_single_env, fact mf)
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_causal_public_open_rep(1), fact cp, fact mf)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact mf)
  have mon: "ri_nwss_mon_at R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_nwss_obligations_parts(8), rule ri_nwss_parts(4), fact nw, fact rel)
  have px: "ri_public_extension G H T ?J (ri_config_class G H T c P) (ri_config_class ?J H T c P)"
    by (rule ri_causal_public_open_rep(2), fact cp, fact mf)
  have qx: "ri_public_extension G H T ?J (ri_config_class G H T c Q) (ri_config_class ?J H T c Q)"
    by (rule ri_causal_public_open_rep(2), fact cq, fact mf)
  have relj: "R ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    using mon[unfolded ri_nwss_mon_at_def] px qx by blast
  have stepj: "ri_lts k (ri_chart_env ?J H c) T P (RIANIn a n K) X"
    unfolding env by (rule ri_causal_fresh_input_graph_open(1), fact step, fact mf, fact nm, fact graph)
  have graphj: "ri_proc_subst ((ri_chart_env ?J H c)(n := Some K)) T (ri_chart_env ?J H c) T (id(n := m)) RI_X X Y"
    unfolding env by (rule ri_causal_fresh_input_graph_open(2), fact step, fact mf, fact nm, fact graph)
  have ga: "ri_chart_env ?J H c a = Some RINameKind"
    by (fact ri_lts_label[OF stepj, unfolded ri_action_wf.simps, THEN conjunct1])
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cpj] ga] obtain u where
    ua: "ri_realize_ref c u = a" and uk: "ri_ref_kind ?J H u = Some RINameKind" by (elim exE conjE)
  have um: "u \<in> ri_refs ?J H" unfolding ri_refs_declared using uk by simp
  have mk: "ri_ref_kind ?J H (RIPublic m) = Some K" by simp
  let ?A = "ri_config_class (?J(n := Some K)) H T c X"
  let ?C = "ri_name_res_class ?J H T K n ?A"
  let ?Y = "ri_config_class ?J H T c Y"
  note opened = ri_nin_raw_open_at[OF cpj stepj]
  have input: "ri_nin_res_step k ?J H T (ri_config_class ?J H T c P) u K ?C"
    by (rule ri_nin_res_step_rep[OF cpj um, THEN iffD2], rule exI[where x=n], rule exI[where x=X],
        rule conjI, fact stepj[folded ua], rule refl)
  have raw: "ri_known_receive_raw ?J H T n K (RIPublic m) c X Y"
    unfolding ri_known_receive_raw_def ri_realize_ref.simps by (fact graphj)
  have recv0: "ri_known_receive ?J H T n K (RIPublic m) ?A ?Y"
    by (rule ri_known_receiveI, fact opened(2), fact mk, fact opened(1), fact raw)
  have recv: "ri_known_receive_res ?J H T K (RIPublic m) ?C ?Y"
    unfolding ri_known_receive_res_def
    by (rule conjI, rule ri_name_res_carrier_intro, fact opened(2), rule ri_config_class_member, fact opened(1),
        rule exI[where x=n], rule exI[where x="?A"], rule conjI, fact opened(3), fact recv0)
  have field: "ri_nwss_nin_at k R ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    by (rule ri_nwss_obligations_parts(2), rule ri_nwss_parts(4), fact nw, fact relj)
  have ex: "\<exists>A B Z. ri_known_receive_res ?J H T K (RIPublic m) ?C A \<and>
    ri_known_challenge ?J H T u (RIPublic m) K (ri_config_class ?J H T c Q) B \<and>
    ri_sem_tau_star k ?J H T B Z \<and> R ?J H T A Z"
    using field input mk unfolding ri_nwss_nin_at_def by blast
  from ex obtain A B Z where recv1: "ri_known_receive_res ?J H T K (RIPublic m) ?C A"
    and ch: "ri_known_challenge ?J H T u (RIPublic m) K (ri_config_class ?J H T c Q) B"
    and run: "ri_sem_tau_star k ?J H T B Z" and related: "R ?J H T A Z" by (elim exE conjE)
  have ae: "A = ?Y" by (rule ri_known_receive_res_unique, fact recv1, fact recv)
  have be0: "B = ri_config_class ?J H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c (RIPublic m))) Q)"
    by (rule ri_known_challenge_rep, fact ch, fact cqj, rule refl)
  have be: "B = ri_config_class ?J H T c (RIPPar (RIPNOut a m) Q)"
    by (fact be0[unfolded ua ri_realize_ref.simps])
  have packet0: "ri_config_rep ?J H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c (RIPublic m))) Q)"
    by (rule ri_known_challenge_rep_wf, fact cqj, fact uk, fact mk)
  have cpacket: "ri_config_rep ?J H T c (RIPPar (RIPNOut a m) Q)"
    by (fact packet0[unfolded ua ri_realize_ref.simps])
  from ri_sem_tau_star_rep[OF cpacket, THEN iffD1, OF run[unfolded be]] obtain Q' where
    path: "ri_red_star k (ri_chart_env ?J H c) T (RIPPar (RIPNOut a m) Q) Q'"
    and ze: "Z = ri_config_class ?J H T c Q'" by (elim exE conjE)
  have cq': "ri_config_rep ?J H T c Q'" by (rule ri_cpar_star_rep, fact cpacket, fact path)
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact related[unfolded ae ze], fact path[unfolded env])
qed

end
