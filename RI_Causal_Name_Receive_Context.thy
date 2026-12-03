theory RI_Causal_Name_Receive_Context
  imports RI_Causal_Name_Replay
begin

lemma ri_causal_receive_passive:
  assumes wf: "ri_proc_wf G T P" and nf: "n \<notin> dom G" and gm: "G m = Some K"
  shows "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P P"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have pair_at: "ri_subst_pair (G(n := Some K)) T G T (id(n := m)) RI_X"
    by (rule ri_name_completion_pair, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact nf, fact gm)
  have ext_at: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  have agree_at: "ri_maps_agree G T id RI_X (id(n := m)) RI_X" using nf unfolding ri_maps_agree_def by (auto simp: fun_upd_apply)
  show ?thesis
    by (rule ri_proc_subst_context_extension, rule ri_proc_subst_identity, fact wf, fact pair_at, fact ext_at,
        simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, fact agree_at)
qed

text \<open>Transport the original receive graph through the localized active
context. In particular, the graph is not replaced by a fresh totality
witness. The name map can identify n with an existing name m.\<close>
lemma ri_causal_receive_context:
  assumes ctx: "ri_act_wf G T C J U" and nf: "n \<notin> dom J" and gm: "G m = Some K"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
  shows "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X (ri_act_plug C A) (ri_act_plug C B)"
  using ctx nf gm graph
proof (induction rule: ri_act_wf.induct)
  case AHole show ?case unfolding ri_act_plug.simps by (fact AHole.prems(3))
next
  case (ALeft G T C J U P)
  have inner: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ALeft.IH, fact ALeft.prems(1), fact ALeft.prems(2), fact ALeft.prems(3))
  have nf0: "n \<notin> dom G" using ri_prefix_context_dom[OF ALeft.hyps(1)] ALeft.prems(1) by blast
  have passive_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P P"
    by (rule ri_causal_receive_passive, fact ALeft.hyps(2), fact nf0, fact ALeft.prems(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact inner, fact inner, fact passive_graph)
next
  case (ARight G T P C J U)
  have inner: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ARight.IH, fact ARight.prems(1), fact ARight.prems(2), fact ARight.prems(3))
  have nf0: "n \<notin> dom G" using ri_prefix_context_dom[OF ARight.hyps(2)] ARight.prems(1) by blast
  have passive_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P P"
    by (rule ri_causal_receive_passive, fact ARight.hyps(1), fact nf0, fact ARight.prems(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact inner, fact passive_graph, fact inner)
next
  case (ANew G T r L C J U)
  let ?E = "G(r := Some L)"
  have nf_big: "n \<notin> dom ?E" using ri_prefix_context_dom[OF ANew.hyps(4)] ANew.prems(1) by blast
  have nf0: "n \<notin> dom G" and rn: "r \<noteq> n" using nf_big unfolding ri_scope_dom_update by auto
  have gm_big: "?E m = Some K" by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact ANew.hyps(3), fact ANew.prems(2))
  have inner: "ri_proc_subst (?E(n := Some K)) T ?E T (id(n := m)) RI_X (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ANew.IH, fact ANew.prems(1), fact gm_big, fact ANew.prems(3))
  have env_eq: "?E(n := Some K) = (G(n := Some K))(r := Some L)" by (rule ri_sc_update_comm, fact rn)
  have map_eq: "((id(n := m))(r := r)) = id(n := m)"
    by (rule ext, simp add: fun_upd_apply rn)
  have rf_big: "r \<notin> dom (G(n := Some K))" using rn ANew.hyps(3) unfolding ri_scope_dom_update by simp
  have pair_at: "ri_subst_pair (G(n := Some K)) T G T (id(n := m)) RI_X"
    by (rule ri_name_completion_pair, fact ANew.hyps(1), fact ANew.hyps(2), fact nf0, fact ANew.prems(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_subst.PSNew, fact pair_at, fact rf_big, fact ANew.hyps(3), unfold map_eq, fact inner[unfolded env_eq])
qed

lemma ri_causal_nin_context:
  assumes ctx: "ri_act_wf G T C J U" and nf: "n \<notin> dom J" and ga: "G a = Some RINameKind"
    and aw: "ri_proc_wf (J(n := Some K)) U A"
  shows "ri_lts k G T (ri_act_plug C (RIPNIn a n K A)) (RIANIn a n K) (ri_act_plug C A)"
  using ctx nf ga aw
proof (induction rule: ri_act_wf.induct)
  case (AHole G T)
  have src: "ri_proc_wf G T (RIPNIn a n K A)"
    by (rule ri_proc_wf.WFNIn, fact AHole.hyps(1), fact AHole.hyps(2), fact AHole.prems(2), fact AHole.prems(1), fact AHole.prems(3))
  have form: "ri_lts_ok G T (RIPNIn a n K A) (RIANIn a n K) A"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact src, rule conjI, rule conjI, fact AHole.prems(2), fact AHole.prems(1), fact AHole.prems(3))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_lts.LNIn, fact AHole.prems(2), fact AHole.prems(1), fact form)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps
    by (rule ri_nin_rebuild_par, rule ALeft.IH, fact ALeft.prems(1), fact ALeft.prems(2), fact ALeft.prems(3), fact ALeft.hyps(2))
next
  case (ARight G T P C J U)
  let ?I = "ri_act_plug C (RIPNIn a n K A)"
  let ?A = "ri_act_plug C A"
  have inner: "ri_lts k G T ?I (RIANIn a n K) ?A"
    by (rule ARight.IH, fact ARight.prems(1), fact ARight.prems(2), fact ARight.prems(3))
  have st: "ri_lts k G T (RIPPar ?I P) (RIANIn a n K) (RIPPar ?A P)"
    by (rule ri_nin_rebuild_par, fact inner, fact ARight.hyps(1))
  have pre: "ri_sc G T (RIPPar P ?I) (RIPPar ?I P)"
    by (rule ri_sc_par_comm_wf, fact ARight.hyps(1), rule ri_lts_source, fact inner)
  have nf0: "n \<notin> dom G" using ri_prefix_context_dom[OF ARight.hyps(2)] ARight.prems(1) by blast
  have ap: "ri_proc_wf (G(n := Some K)) T ?A"
    by (fact ri_lts_subject[OF inner, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have pp: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_owner_weaken_one, fact ARight.hyps(1), fact nf0)
  have post: "ri_sc (G(n := Some K)) T (RIPPar ?A P) (RIPPar P ?A)"
    by (rule ri_sc_par_comm_wf, fact ap, fact pp)
  show ?case unfolding ri_act_plug.simps by (rule ri_nin_rebuild_cong, fact pre, fact st, fact post)
next
  case (ANew G T r L C J U)
  have nf_big: "n \<notin> dom (G(r := Some L))" using ri_prefix_context_dom[OF ANew.hyps(4)] ANew.prems(1) by blast
  have nf0: "n \<notin> dom G" and rn: "r \<noteq> n" using nf_big unfolding ri_scope_dom_update by auto
  have ga_big: "(G(r := Some L)) a = Some RINameKind"
    by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact ANew.hyps(3), fact ANew.prems(2))
  have lab: "ri_action_wf G T (RIANIn a n K)" unfolding ri_action_wf.simps
    by (rule conjI, fact ANew.prems(2), fact nf0)
  show ?case unfolding ri_act_plug.simps
    by (rule ri_nin_rebuild_res, fact ANew.hyps(3), fact lab, fact rn,
      rule ANew.IH, fact ANew.prems(1), fact ga_big, fact ANew.prems(3))
qed

lemma ri_cpar_public_ncom_input:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and known_payload: "m \<in> dom G"
  shows "\<exists>S X Y. G a = Some RINameKind \<and> G m = Some K \<and>
    ri_all_cut G T F i S \<and> ri_sc G T F (RIPPar (RIPNOut a m) S) \<and>
    ri_lts k G T P (RIANIn a n K) X \<and>
    ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and>
    ri_sc G T (RIPPar S Y) V"
proof -
  from ri_cpar_public_ncom_local[OF red leaf sender receiver known_payload] obtain S D where
    ga: "G a = Some RINameKind" and gm: "G m = Some K" and cut: "ri_all_cut G T F i S"
    and exp_at: "ri_sc G T F (RIPPar (RIPNOut a m) S)" and ctx: "ri_act_wf G T D J U"
    and nf: "n \<notin> dom J" and pre: "ri_sc G T P (ri_act_plug D (RIPNIn a n K A))"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
    and terminal: "ri_sc G T (RIPPar S (ri_act_plug D B)) V" by (elim exE conjE)
  have edge: "ri_lts k G T (ri_act_plug D (RIPNIn a n K A)) (RIANIn a n K) (ri_act_plug D A)"
    by (rule ri_causal_nin_context, fact ctx, fact nf, fact ga, rule ri_proc_subst_source, fact graph)
  have step: "ri_lts k G T P (RIANIn a n K) (ri_act_plug D A)"
    by (rule ri_nin_rebuild_cong, fact pre, fact edge, rule ri_sc.SCRef,
      fact ri_lts_subject[OF edge, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have full: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X (ri_act_plug D A) (ri_act_plug D B)"
    by (rule ri_causal_receive_context, fact ctx, fact nf, fact gm, fact graph)
  show ?thesis by (rule exI[where x=S], rule exI[where x="ri_act_plug D A"], rule exI[where x="ri_act_plug D B"],
      rule conjI, fact ga, rule conjI, fact gm, rule conjI, fact cut, rule conjI, fact exp_at,
      rule conjI, fact step, rule conjI, fact full, fact terminal)
qed

end
