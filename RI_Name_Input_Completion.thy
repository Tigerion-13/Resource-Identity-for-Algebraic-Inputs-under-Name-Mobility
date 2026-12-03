theory RI_Name_Input_Completion
  imports RI_NWSS_Tau_Matching
begin

text \<open>Completion of an actual name-input derivation by a declared
output. The target is the actual noninjective receive graph, not an
independently chosen observationally equivalent derivative.\<close>
definition ri_name_completion :: "ri_discipline \<Rightarrow> 'd::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_name \<Rightarrow> ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_name_completion k G T P a n K Q \<longleftrightarrow>
    (\<forall>b. G b = Some K \<longrightarrow>
      (\<exists>R. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q R \<and>
        ri_red k G T (RIPPar (RIPNOut a b) P) R))"

lemma ri_name_completion_at:
  assumes comp_at: "ri_name_completion k G T P a n K Q" and decl_at: "G b = Some K"
  shows "\<exists>R. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q R \<and> ri_red k G T (RIPPar (RIPNOut a b) P) R"
  using comp_at decl_at unfolding ri_name_completion_def by blast

lemma ri_name_completion_pair:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and nf: "n \<notin> dom G" and decl_at: "G b = Some K"
  shows "ri_subst_pair (G(n := Some K)) T G T (id(n := b)) RI_X"
  unfolding ri_subst_pair_def by (rule conjI, rule ri_name_receive_map, fact fg, fact nf, fact decl_at, rule ri_typed_vsubst_id, fact ft)

lemma ri_name_completion_prefix:
  assumes chan_at: "G a = Some RINameKind" and nf: "n \<notin> dom G"
    and form_at: "ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P"
  shows "ri_name_completion k G T (RIPNIn a n K P) a n K P"
proof (unfold ri_name_completion_def, intro allI impI)
  fix b assume decl_at: "G b = Some K"
  have wf_at: "ri_proc_wf (G(n := Some K)) T P" using ri_lts_ok_target[OF form_at] by (simp only: ri_action_nctx.simps ri_action_vctx.simps)
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_lts_ok_source, fact form_at)
  obtain R where graph_at: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P R"
    using ri_proc_name_receive[OF wf_at fg nf decl_at] by (elim exE conjE)
  have red_at: "ri_red k G T (RIPPar (RIPNOut a b) (RIPNIn a n K P)) R"
    by (rule ri_red.Prim, rule ri_prim.NCom, fact chan_at, fact decl_at, fact nf, fact graph_at)
  show "\<exists>R. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P R \<and> ri_red k G T (RIPPar (RIPNOut a b) (RIPNIn a n K P)) R"
    by (rule exI[where x=R], rule conjI, fact graph_at, fact red_at)
qed

lemma ri_name_completion_par:
  assumes comp_at: "ri_name_completion k G T P a n K A" and nf: "n \<notin> dom G" and q_at: "ri_proc_wf G T Q"
  shows "ri_name_completion k G T (RIPPar P Q) a n K (RIPPar A Q)"
proof (unfold ri_name_completion_def, intro allI impI)
  fix b assume decl_at: "G b = Some K"
  obtain R where graph_at: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X A R"
    and red_at: "ri_red k G T (RIPPar (RIPNOut a b) P) R" using ri_name_completion_at[OF comp_at decl_at] by (elim exE conjE)
  note fin_at = ri_proc_wf_finite[OF q_at]
  have fg: "finite (dom G)" by (fact fin_at[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin_at[THEN conjunct2])
  have pair_at: "ri_subst_pair (G(n := Some K)) T G T (id(n := b)) RI_X" by (rule ri_proc_subst_pair, fact graph_at)
  have ext_at: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  have agree_at: "ri_maps_agree G T id RI_X (id(n := b)) RI_X" using nf unfolding ri_maps_agree_def by (auto simp: fun_upd_apply)
  have passive_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q Q"
    by (rule ri_proc_subst_context_extension, rule ri_proc_subst_identity, fact q_at, fact pair_at, fact ext_at,
        simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, fact agree_at)
  have full_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X (RIPPar A Q) (RIPPar R Q)"
    by (rule ri_proc_subst.PSPar, fact pair_at, fact graph_at, fact passive_graph)
  have both_at: "ri_proc_wf G T (RIPPar (RIPNOut a b) P)" by (rule ri_red_source, fact red_at)
  have v_at: "ri_proc_wf G T (RIPNOut a b)" by (rule ri_completion_wf_par_components[THEN conjunct1], fact both_at)
  have p_at: "ri_proc_wf G T P" by (rule ri_completion_wf_par_components[THEN conjunct2], fact both_at)
  have pre_at: "ri_sc G T (RIPPar (RIPNOut a b) (RIPPar P Q)) (RIPPar (RIPPar (RIPNOut a b) P) Q)"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact v_at, fact p_at, fact q_at)
  have mid_at: "ri_red k G T (RIPPar (RIPPar (RIPNOut a b) P) Q) (RIPPar R Q)" by (rule ri_red.ActLeft, fact red_at, fact q_at)
  have end_at: "ri_red k G T (RIPPar (RIPNOut a b) (RIPPar P Q)) (RIPPar R Q)"
    by (rule ri_red.RedCong, fact pre_at, fact mid_at, rule ri_sc.SCRef, rule ri_red_subject, fact mid_at)
  show "\<exists>S. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X (RIPPar A Q) S \<and> ri_red k G T (RIPPar (RIPNOut a b) (RIPPar P Q)) S"
    by (rule exI[where x="RIPPar R Q"], rule conjI, fact full_graph, fact end_at)
qed

lemma ri_name_completion_res:
  fixes G :: "'d::fs ri_nctx"
  assumes comp_at: "ri_name_completion k (G(r := Some L)) T P a n K A"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and rf: "r \<notin> dom G" and nf: "n \<notin> dom G"
    and rn: "r \<noteq> n" and chan_at: "G a = Some RINameKind"
  shows "ri_name_completion k G T (RIPNew r L P) a n K (RIPNew r L A)"
proof (unfold ri_name_completion_def, intro allI impI)
  fix b assume decl_at: "G b = Some K"
  let ?J = "G(r := Some L)"
  have ext_at: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact rf)
  have decl_big: "?J b = Some K" by (rule ri_ctx_extends_at, fact ext_at, fact decl_at)
  obtain R where graph_at: "ri_proc_subst (?J(n := Some K)) T ?J T (id(n := b)) RI_X A R"
    and red_at: "ri_red k ?J T (RIPPar (RIPNOut a b) P) R" using ri_name_completion_at[OF comp_at decl_big] by (elim exE conjE)
  have env_eq: "?J(n := Some K) = (G(n := Some K))(r := Some L)" by (rule ri_sc_update_comm, fact rn)
  have map_eq: "((id(n := b))(r := r)) = id(n := b)" proof (rule ext)
    fix z :: ri_name
    show "((id(n := b))(r := r)) z = (id(n := b)) z" using rn by (simp add: fun_upd_apply)
  qed
  have rf_big: "r \<notin> dom (G(n := Some K))" using rn rf unfolding ri_scope_dom_update by simp
  have pair_at: "ri_subst_pair (G(n := Some K)) T G T (id(n := b)) RI_X" by (rule ri_name_completion_pair, fact fg, fact ft, fact nf, fact decl_at)
  have full_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X (RIPNew r L A) (RIPNew r L R)"
    by (rule ri_proc_subst.PSNew, fact pair_at, fact rf_big, fact rf, unfold map_eq, fact graph_at[unfolded env_eq])
  have v_at: "ri_proc_wf G T (RIPNOut a b)" by (rule ri_proc_wf.WFNOut, fact fg, fact ft, fact chan_at, fact decl_at)
  have names_at: "ri_proc_names (RIPNOut a b :: 'd ri_proc) \<subseteq> dom G" by (rule ri_proc_wf_names, fact v_at)
  have unused_at: "r \<notin> ri_proc_names (RIPNOut a b :: 'd ri_proc)" using names_at rf by blast
  have both_at: "ri_proc_wf ?J T (RIPPar (RIPNOut a b) P)" by (rule ri_red_source, fact red_at)
  have pre_at: "ri_sc G T (RIPPar (RIPNOut a b) (RIPNew r L P)) (RIPNew r L (RIPPar (RIPNOut a b) P))"
    by (rule ri_sc.SCSym, rule ri_sc_extrusion, fact rf, fact unused_at, rule ri_completion_wf_par_components[THEN conjunct1], fact both_at,
        rule ri_completion_wf_par_components[THEN conjunct2], fact both_at)
  have mid_at: "ri_red k G T (RIPNew r L (RIPPar (RIPNOut a b) P)) (RIPNew r L R)" by (rule ri_red.ActNew, fact fg, fact ft, fact rf, fact red_at)
  have end_at: "ri_red k G T (RIPPar (RIPNOut a b) (RIPNew r L P)) (RIPNew r L R)"
    by (rule ri_red.RedCong, fact pre_at, fact mid_at, rule ri_sc.SCRef, rule ri_red_subject, fact mid_at)
  show "\<exists>S. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X (RIPNew r L A) S \<and> ri_red k G T (RIPPar (RIPNOut a b) (RIPNew r L P)) S"
    by (rule exI[where x="RIPNew r L R"], rule conjI, fact full_graph, fact end_at)
qed

lemma ri_name_completion_cong:
  assumes comp_at: "ri_name_completion k G T P0 a n K Q0" and chan_at: "G a = Some RINameKind" and nf: "n \<notin> dom G"
    and pre_at: "ri_sc G T P P0" and post_at: "ri_sc (G(n := Some K)) T Q0 Q"
  shows "ri_name_completion k G T P a n K Q"
proof (unfold ri_name_completion_def, intro allI impI)
  fix b assume decl_at: "G b = Some K"
  obtain R where graph_at: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q0 R"
    and red_at: "ri_red k G T (RIPPar (RIPNOut a b) P0) R" using ri_name_completion_at[OF comp_at decl_at] by (elim exE conjE)
  note fin_at = ri_sc_finite[OF pre_at]
  obtain S where next_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q S"
    using ri_proc_name_receive[OF ri_sc_target[OF post_at] fin_at[THEN conjunct1] nf decl_at] by (elim exE conjE)
  have v_at: "ri_proc_wf G T (RIPNOut a b)" by (rule ri_proc_wf.WFNOut, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact chan_at, fact decl_at)
  have sc_pre: "ri_sc G T (RIPPar (RIPNOut a b) P) (RIPPar (RIPNOut a b) P0)" by (rule ri_sc_par_right, fact v_at, fact pre_at)
  have sc_post: "ri_sc G T R S" by (rule ri_sc_subst, fact post_at, fact graph_at, fact next_graph)
  have end_at: "ri_red k G T (RIPPar (RIPNOut a b) P) S" by (rule ri_red.RedCong, fact sc_pre, fact red_at, fact sc_post)
  show "\<exists>S. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q S \<and> ri_red k G T (RIPPar (RIPNOut a b) P) S"
    by (rule exI[where x=S], rule conjI, fact next_graph, fact end_at)
qed

lemma ri_lts_nin_completion_aux:
  assumes step_at: "ri_lts k G T P l Q" and eq_at: "l = RIANIn a n K"
  shows "ri_name_completion k G T P a n K Q"
  using step_at eq_at
proof (induction arbitrary: a n K rule: ri_lts.induct)
  case (LNIn G0 a0 n0 T0 K0 P0 k0)
  have prefix_at: "ri_name_completion k0 G0 T0 (RIPNIn a0 n0 K0 P0) a0 n0 K0 P0"
    by (rule ri_name_completion_prefix, fact LNIn.hyps(1), fact LNIn.hyps(2), fact LNIn.hyps(3))
  note eqs_at = LNIn.prems[unfolded ri_action.inject]
  show ?case using prefix_at eqs_at by simp
next
  case LVIn then show ?case by simp
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  note label_at = ri_lts_ok_label[OF LPar.hyps(5), unfolded LPar.prems ri_action_wf.simps]
  show ?case by (rule ri_name_completion_par, rule LPar.IH, fact LPar.prems, fact label_at[THEN conjunct2], fact LPar.hyps(2))
next
  case (LRes G0 T0 r0 k0 L0 P0 l0 P1)
  note label_at = ri_lts_ok_label[OF LRes.hyps(6), unfolded LRes.prems ri_action_wf.simps]
  note unused_at = LRes.hyps(5)[unfolded LRes.prems ri_action_names.simps]
  have ne_at: "r0 \<noteq> n" using unused_at by simp
  show ?case by (rule ri_name_completion_res, rule LRes.IH, fact LRes.prems, fact LRes.hyps(1), fact LRes.hyps(2), fact LRes.hyps(3),
      fact label_at[THEN conjunct2], fact ne_at, fact label_at[THEN conjunct1])
next
  case LOpen then show ?case by simp
next
  case LCong
  note label_at = ri_lts_ok_label[OF LCong.hyps(4), unfolded LCong.prems ri_action_wf.simps]
  note post_at = LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps]
  show ?case by (rule ri_name_completion_cong, rule LCong.IH, fact LCong.prems, fact label_at[THEN conjunct1], fact label_at[THEN conjunct2], fact LCong.hyps(1), fact post_at)
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_lts_nin_full_exists:
  assumes step_at: "ri_lts k G T P (RIANIn a n K) Q" and decl_at: "G b = Some K"
  shows "\<exists>R. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q R \<and> ri_red k G T (RIPPar (RIPNOut a b) P) R"
  by (rule ri_name_completion_at, rule ri_lts_nin_completion_aux, fact step_at, rule refl, fact decl_at)

lemma ri_lts_nin_full_red:
  assumes step_at: "ri_lts k G T P (RIANIn a n K) Q" and decl_at: "G b = Some K"
    and graph_at: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q R"
  shows "ri_red k G T (RIPPar (RIPNOut a b) P) R"
proof -
  obtain S where graph_s: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q S"
    and red_at: "ri_red k G T (RIPPar (RIPNOut a b) P) S" using ri_lts_nin_full_exists[OF step_at decl_at] by (elim exE conjE)
  have eq_at: "S = R" by (rule ri_proc_subst_unique, fact graph_s, fact graph_at)
  show ?thesis by (fact red_at[unfolded eq_at])
qed

end
