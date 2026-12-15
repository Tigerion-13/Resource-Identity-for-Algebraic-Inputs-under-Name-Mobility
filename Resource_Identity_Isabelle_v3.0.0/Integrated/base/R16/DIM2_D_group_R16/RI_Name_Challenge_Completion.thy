theory RI_Name_Challenge_Completion
  imports RI_NWSS_Tau_Matching
begin

section \<open>Name Input Completion\<close>

(* Source theory: RI_Name_Input_Completion (v1.1.0). Original body follows. *)

text \<open>Completion of an actual name-input derivation by a declared
output. The target is the actual noninjective receive graph, not an
independently chosen observationally equivalent derivative.\<close>
definition ri_name_completion :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_name \<Rightarrow> ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Name Input Finite Extension\<close>

(* Source theory: RI_Name_Input_Finite_Extension (v1.1.0). Original body follows. *)

text \<open>A finite raw derivation has a finite avoidance set. This does
not assume that a prescribed new public name is absent from all internal
restriction representatives. We will pick an auxiliary fresh name and
then transport the entire closed reduction to the prescribed name.\<close>
lemma ri_nin_extend_formation:
  assumes form_at: "ri_lts_ok G T P (RIANIn a n K) Q"
    and df: "d \<notin> dom G" and dn: "d \<noteq> n"
  shows "ri_lts_ok (G(d := Some L)) T P (RIANIn a n K) Q"
proof -
  let ?J = "G(d := Some L)"
  have src_at: "ri_proc_wf G T P" by (rule ri_lts_ok_source, fact form_at)
  have dst_at: "ri_proc_wf (G(n := Some K)) T Q"
    using ri_lts_ok_target[OF form_at] by (simp only: ri_action_nctx.simps ri_action_vctx.simps)
  note fin_at = ri_proc_wf_finite[OF src_at]
  have ext_at: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact df)
  have src_big: "ri_proc_wf ?J T P" by (rule ri_proc_wf_weaken, fact src_at, rule ri_ctx_update_finite,
      fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact ext_at, simp add: ri_ctx_extends_def)
  have dst_big: "ri_proc_wf (?J(n := Some K)) T Q" by (rule ri_proc_wf_weaken, fact dst_at,
      rule ri_ctx_update_finite, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2],
      rule ri_ctx_extends_update_same, fact ext_at, simp add: ri_ctx_extends_def)
  note label_at = ri_lts_ok_label[OF form_at, unfolded ri_action_wf.simps]
  have chan_big: "?J a = Some RINameKind" by (rule ri_ctx_extends_at, fact ext_at, fact label_at[THEN conjunct1])
  have nf_big: "n \<notin> dom ?J" using label_at[THEN conjunct2] dn unfolding ri_scope_dom_update by auto
  show ?thesis unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps ri_action_wf.simps
    by (rule conjI, fact src_big, rule conjI, rule conjI, fact chan_big, fact nf_big, fact dst_big)
qed

definition ri_nin_finite_extension :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_name \<Rightarrow> ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_nin_finite_extension k G T P a n K Q \<longleftrightarrow>
    (\<exists>F. finite F \<and> insert n (dom G) \<subseteq> F \<and>
      (\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k (G(d := Some L)) T P (RIANIn a n K) Q))"

lemma ri_nin_finite_extension_prefix:
  assumes chan_at: "G a = Some RINameKind" and nf: "n \<notin> dom G"
    and form_at: "ri_lts_ok G T (RIPNIn a n K P) (RIANIn a n K) P"
  shows "ri_nin_finite_extension k G T (RIPNIn a n K P) a n K P"
proof -
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_lts_ok_source, fact form_at)
  show ?thesis unfolding ri_nin_finite_extension_def
  proof (rule exI[where x="insert n (dom G)"], intro conjI allI impI)
    show "finite (insert n (dom G))" using fg by simp
    show "insert n (dom G) \<subseteq> insert n (dom G)" by (rule subset_refl)
    fix d L assume outside_at: "d \<notin> insert n (dom G)"
    have df: "d \<notin> dom G" and dn: "d \<noteq> n" using outside_at by auto+
    have chan_big: "(G(d := Some L)) a = Some RINameKind" by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact df, fact chan_at)
    have nf_big: "n \<notin> dom (G(d := Some L))" using nf dn unfolding ri_scope_dom_update by auto
    show "ri_lts k (G(d := Some L)) T (RIPNIn a n K P) (RIANIn a n K) P"
      by (rule ri_lts.LNIn, fact chan_big, fact nf_big, rule ri_nin_extend_formation, fact form_at, fact df, fact dn)
  qed
qed

lemma ri_nin_finite_extension_par:
  assumes ext_at: "ri_nin_finite_extension k G T P a n K A" and q_at: "ri_proc_wf G T Q"
    and bn_at: "ri_action_bn (RIANIn a n K) \<inter> ri_proc_names Q = {}"
    and bv_at: "ri_action_bv (RIANIn a n K) \<inter> ri_proc_vars Q = {}"
    and form_at: "ri_lts_ok G T (RIPPar P Q) (RIANIn a n K) (RIPPar A Q)"
  shows "ri_nin_finite_extension k G T (RIPPar P Q) a n K (RIPPar A Q)"
proof -
  from ext_at obtain F where fin_at: "finite F" and sub_at: "insert n (dom G) \<subseteq> F"
    and all_at: "\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k (G(d := Some L)) T P (RIANIn a n K) A"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  show ?thesis unfolding ri_nin_finite_extension_def
  proof (rule exI[where x=F], rule conjI, fact fin_at, rule conjI, fact sub_at, intro allI impI)
    fix d L assume outside_at: "d \<notin> F"
    have df: "d \<notin> dom G" and dn: "d \<noteq> n" using sub_at outside_at by auto+
    note fin_q = ri_proc_wf_finite[OF q_at]
    have q_big: "ri_proc_wf (G(d := Some L)) T Q" by (rule ri_proc_wf_weaken, fact q_at,
        rule ri_ctx_update_finite, fact fin_q[THEN conjunct1], fact fin_q[THEN conjunct2], rule ri_ctx_fresh_extend, fact df, simp add: ri_ctx_extends_def)
    have st_at: "ri_lts k (G(d := Some L)) T P (RIANIn a n K) A" using all_at outside_at by blast
    show "ri_lts k (G(d := Some L)) T (RIPPar P Q) (RIANIn a n K) (RIPPar A Q)"
      by (rule ri_lts.LPar, fact st_at, fact q_big, fact bn_at, fact bv_at, rule ri_nin_extend_formation, fact form_at, fact df, fact dn)
  qed
qed

lemma ri_nin_finite_extension_res:
  assumes ext_at: "ri_nin_finite_extension k (G(r := Some M)) T P a n K A"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and rf: "r \<notin> dom G"
    and names_at: "r \<notin> ri_action_names (RIANIn a n K)"
    and form_at: "ri_lts_ok G T (RIPNew r M P) (RIANIn a n K) (RIPNew r M A)"
  shows "ri_nin_finite_extension k G T (RIPNew r M P) a n K (RIPNew r M A)"
proof -
  from ext_at obtain F where fin_at: "finite F" and sub_at: "insert n (dom (G(r := Some M))) \<subseteq> F"
    and all_at: "\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k ((G(r := Some M))(d := Some L)) T P (RIANIn a n K) A"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  have sub_small: "insert n (dom G) \<subseteq> F" using sub_at unfolding ri_scope_dom_update by blast
  show ?thesis unfolding ri_nin_finite_extension_def
  proof (rule exI[where x=F], rule conjI, fact fin_at, rule conjI, fact sub_small, intro allI impI)
    fix d L assume outside_at: "d \<notin> F"
    have df: "d \<notin> dom G" and dn: "d \<noteq> n" and rd: "r \<noteq> d"
      using sub_at outside_at unfolding ri_scope_dom_update by auto+
    have rf_big: "r \<notin> dom (G(d := Some L))" using rf rd unfolding ri_scope_dom_update by simp
    have env_eq: "(G(r := Some M))(d := Some L) = (G(d := Some L))(r := Some M)" by (rule ri_sc_update_comm, fact rd)
    have st_at: "ri_lts k ((G(r := Some M))(d := Some L)) T P (RIANIn a n K) A" using all_at outside_at by blast
    show "ri_lts k (G(d := Some L)) T (RIPNew r M P) (RIANIn a n K) (RIPNew r M A)"
      by (rule ri_lts.LRes, rule ri_ctx_update_finite, fact fg, fact ft, fact rf_big, fact st_at[unfolded env_eq],
          fact names_at, rule ri_nin_extend_formation, fact form_at, fact df, fact dn)
  qed
qed

lemma ri_nin_finite_extension_cong:
  assumes ext_at: "ri_nin_finite_extension k G T P0 a n K Q0"
    and pre_at: "ri_sc G T P P0" and post_at: "ri_sc (G(n := Some K)) T Q0 Q"
    and form_at: "ri_lts_ok G T P (RIANIn a n K) Q"
  shows "ri_nin_finite_extension k G T P a n K Q"
proof -
  from ext_at obtain F where fin_at: "finite F" and sub_at: "insert n (dom G) \<subseteq> F"
    and all_at: "\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k (G(d := Some L)) T P0 (RIANIn a n K) Q0"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  note fin_sc = ri_sc_finite[OF pre_at]
  show ?thesis unfolding ri_nin_finite_extension_def
  proof (rule exI[where x=F], rule conjI, fact fin_at, rule conjI, fact sub_at, intro allI impI)
    fix d L assume outside_at: "d \<notin> F"
    have df: "d \<notin> dom G" and dn: "d \<noteq> n" using sub_at outside_at by auto+
    have ext_big: "ri_ctx_extends G (G(d := Some L))" by (rule ri_ctx_fresh_extend, fact df)
    have pre_big: "ri_sc (G(d := Some L)) T P P0" by (rule ri_sc_weaken, fact pre_at,
        rule ri_ctx_update_finite, fact fin_sc[THEN conjunct1], fact fin_sc[THEN conjunct2], fact ext_big, simp add: ri_ctx_extends_def)
    have post_big: "ri_sc ((G(d := Some L))(n := Some K)) T Q0 Q" by (rule ri_sc_weaken, fact post_at,
        rule ri_ctx_update_finite, rule ri_ctx_update_finite, fact fin_sc[THEN conjunct1], fact fin_sc[THEN conjunct2],
        rule ri_ctx_extends_update_same, fact ext_big, simp add: ri_ctx_extends_def)
    have st_at: "ri_lts k (G(d := Some L)) T P0 (RIANIn a n K) Q0" using all_at outside_at by blast
    have post_form: "ri_sc (ri_action_nctx (G(d := Some L)) (RIANIn a n K)) (ri_action_vctx (G(d := Some L)) T (RIANIn a n K)) Q0 Q"
      unfolding ri_action_nctx.simps ri_action_vctx.simps by (fact post_big)
    show "ri_lts k (G(d := Some L)) T P (RIANIn a n K) Q"
      by (rule ri_lts.LCong, fact pre_big, fact st_at, fact post_form,
          rule ri_nin_extend_formation, fact form_at, fact df, fact dn)
  qed
qed

lemma ri_lts_nin_finite_extension_aux:
  assumes st_at: "ri_lts k G T P l Q" and eq_at: "l = RIANIn a n K"
  shows "ri_nin_finite_extension k G T P a n K Q"
  using st_at eq_at
proof (induction arbitrary: a n K rule: ri_lts.induct)
  case (LNIn G0 a0 n0 T0 K0 P0 k0)
  have prefix_at: "ri_nin_finite_extension k0 G0 T0 (RIPNIn a0 n0 K0 P0) a0 n0 K0 P0"
    by (rule ri_nin_finite_extension_prefix, fact LNIn.hyps(1), fact LNIn.hyps(2), fact LNIn.hyps(3))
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
  show ?case by (rule ri_nin_finite_extension_par, rule LPar.IH, fact LPar.prems, fact LPar.hyps(2),
      fact LPar.hyps(3)[unfolded LPar.prems], fact LPar.hyps(4)[unfolded LPar.prems], fact LPar.hyps(5)[unfolded LPar.prems])
next
  case LRes
  show ?case by (rule ri_nin_finite_extension_res, rule LRes.IH, fact LRes.prems, fact LRes.hyps(1), fact LRes.hyps(2), fact LRes.hyps(3),
      fact LRes.hyps(5)[unfolded LRes.prems], fact LRes.hyps(6)[unfolded LRes.prems])
next
  case LOpen then show ?case by simp
next
  case LCong
  show ?case by (rule ri_nin_finite_extension_cong, rule LCong.IH, fact LCong.prems, fact LCong.hyps(1),
      fact LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps], fact LCong.hyps(4)[unfolded LCong.prems])
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_lts_nin_auxiliary_name:
  assumes st_at: "ri_lts k G T P (RIANIn a n K) Q" and fin_at: "finite S"
  shows "\<exists>e. e \<notin> S \<and> e \<notin> dom G \<and> e \<noteq> n \<and> ri_lts k (G(e := Some K)) T P (RIANIn a n K) Q"
proof -
  have ext_at: "ri_nin_finite_extension k G T P a n K Q" by (rule ri_lts_nin_finite_extension_aux, fact st_at, rule refl)
  from ext_at obtain F where finite_at: "finite F" and sub_at: "insert n (dom G) \<subseteq> F"
    and all_at: "\<forall>d L. d \<notin> F \<longrightarrow> ri_lts k (G(d := Some L)) T P (RIANIn a n K) Q"
    unfolding ri_nin_finite_extension_def by (elim exE conjE)
  have fin_atoms: "finite (atom ` (S \<union> F))" using fin_at finite_at by simp
  obtain e :: ri_name where atom_at: "atom e \<notin> atom ` (S \<union> F)" by (rule obtain_at_base[OF fin_atoms])
  have outside_at: "e \<notin> S \<union> F" using atom_at by auto
  have ef: "e \<notin> F" and es: "e \<notin> S" using outside_at by auto+
  have eg: "e \<notin> dom G" and en: "e \<noteq> n" using sub_at ef by auto+
  have raw_at: "ri_lts k (G(e := Some K)) T P (RIANIn a n K) Q" using all_at ef by blast
  show ?thesis by (rule exI[where x=e], rule conjI, fact es, rule conjI, fact eg, rule conjI, fact en, fact raw_at)
qed


section \<open>Name Challenge Completion\<close>

(* Source theory: RI_Name_Challenge_Completion (v1.1.0). Original body follows. *)

lemma ri_nin_raw_open_at:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and st_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) Q"
  shows "ri_config_rep (G(n := Some K)) H T c Q"
    and "n \<notin> dom G"
    and "ri_name_res_open G H T K (ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)) n (ri_config_class (G(n := Some K)) H T c Q)"
proof -
  show rep_at: "ri_config_rep (G(n := Some K)) H T c Q" by (rule ri_nin_endpoint, fact cp, fact st_at)
  have fresh_at: "n \<notin> dom (ri_chart_env G H c)" by (fact ri_lts_label[OF st_at, unfolded ri_action_wf.simps, THEN conjunct2])
  show nf: "n \<notin> dom G" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact fresh_at)
  show "ri_name_res_open G H T K (ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)) n (ri_config_class (G(n := Some K)) H T c Q)"
    unfolding ri_name_res_open_rep by (rule ri_name_res_alpha_refl, fact nf, rule ri_config_class_member, fact rep_at)
qed

lemma ri_nin_step_source_parts:
  assumes st_at: "ri_nin_res_step k G H T X u K C"
  shows "X \<in> ri_config_carrier G H T" "ri_ref_kind G H u = Some RINameKind"
proof -
  from st_at obtain c P n Q where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q" and um: "u \<in> ri_refs G H"
    unfolding ri_nin_res_step_def by (elim exE conjE)
  show "X \<in> ri_config_carrier G H T" unfolding xx by (rule ri_config_class_member, fact cp)
  have chan_at: "ri_chart_env G H c (ri_realize_ref c u) = Some RINameKind" by (fact ri_lts_label[OF raw_at, unfolded ri_action_wf.simps, THEN conjunct1])
  have ref_at: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u" by (rule ri_chart_ref_at, rule ri_config_rep_chart, fact cp, fact um)
  show "ri_ref_kind G H u = Some RINameKind" by (fact chan_at[unfolded ref_at])
qed

lemma ri_known_challenge_completion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st_at: "ri_nin_res_step k G H T X u K C"
    and recv_at: "ri_known_receive_res G H T K w C Z"
    and ch_at: "ri_known_challenge G H T u w K X B"
  shows "ri_sem_tau k G H T B Z"
proof -
  from st_at obtain c P n Q where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q"
    and cc: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)"
    unfolding ri_nin_res_step_def by (elim exE conjE)
  note val_at = ch_at[unfolded ri_known_challenge_def, THEN conjunct2, THEN conjunct1]
  have wm: "w \<in> ri_refs G H" unfolding ri_refs_declared using val_at by simp
  have decl_at: "ri_chart_env G H c (ri_realize_ref c w) = Some K"
    by (subst ri_chart_ref_at, rule ri_config_rep_chart, fact cp, fact wm, fact val_at)
  have rep_q: "ri_config_rep (G(n := Some K)) H T c Q" by (rule ri_nin_raw_open_at(1), fact cp, fact raw_at)
  have open_at: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c Q)"
    unfolding cc by (rule ri_nin_raw_open_at(3), fact cp, fact raw_at)
  have inst_at: "ri_known_receive G H T n K w (ri_config_class (G(n := Some K)) H T c Q) Z"
    by (rule ri_known_receive_res_open, fact recv_at, fact open_at)
  obtain R where graph_at: "ri_known_receive_raw G H T n K w c Q R" and zz: "Z = ri_config_class G H T c R"
    using ri_known_receive_rep[OF inst_at rep_q refl] by (elim exE conjE)
  have red_at: "ri_red k (ri_chart_env G H c) T (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P) R"
    by (rule ri_lts_nin_full_red, fact raw_at, fact decl_at, fact graph_at[unfolded ri_known_receive_raw_def])
  have bb: "B = ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P)"
    by (rule ri_known_challenge_rep, fact ch_at, fact cp, fact xx)
  have rep_b: "ri_config_rep G H T c (RIPPar (RIPNOut (ri_realize_ref c u) (ri_realize_ref c w)) P)"
    by (rule ri_known_challenge_rep_wf, fact cp, rule ri_nin_step_source_parts(2), fact st_at, fact val_at)
  show ?thesis unfolding bb zz by (rule ri_sem_tau_rep[THEN iffD2], fact rep_b, rule exI[where x=R], rule conjI, fact red_at, rule refl)
qed

text \<open>Fresh completion uses a finite avoidance set for the actual
LTS, followed by one simultaneous swap of the CLOSED reduction. In
particular d may coincide with a restriction representative of P or
with the original input binder. No strengthening of the freshness
condition in FV157 is made.\<close>
lemma ri_fresh_challenge_completion_raw:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q"
    and df: "d \<notin> dom (ri_chart_env G H c)"
  shows "\<exists>R. ri_red k (ri_chart_env G H c) T (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P)) R \<and>
    ri_config_class G H T c R = ri_config_class G H T c (RIPNew n K Q)"
proof -
  let ?E = "ri_chart_env G H c"
  let ?a = "ri_realize_ref c u"
  have fg: "finite (dom ?E)" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_config_rep_proc, fact cp)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule ri_config_rep_proc, fact cp)
  have rep_q: "ri_config_rep (G(n := Some K)) H T c Q" by (rule ri_nin_raw_open_at(1), fact cp, fact raw_at)
  have nf: "n \<notin> dom G" by (rule ri_nin_raw_open_at(2), fact cp, fact raw_at)
  have aux_at: "\<exists>e. e \<notin> {d} \<and> e \<notin> dom ?E \<and> e \<noteq> n \<and> ri_lts k (?E(e := Some K)) T P (RIANIn ?a n K) Q"
    by (rule ri_lts_nin_auxiliary_name, fact raw_at, simp)
  from aux_at obtain e where ef: "e \<notin> dom ?E" and en: "e \<noteq> n" and st_big: "ri_lts k (?E(e := Some K)) T P (RIANIn ?a n K) Q" by (elim exE conjE)
  let ?J = "?E(e := Some K)"
  have decl_at: "?J e = Some K" by simp
  have en_big: "n \<notin> dom ?J" by (fact ri_lts_label[OF st_big, unfolded ri_action_wf.simps, THEN conjunct2])
  have graph_ex: "\<exists>R. ri_proc_subst (?E(n := Some K)) T ?J T (id(n := e)) RI_X Q R \<and>
    ri_config_rep (G(e := Some K)) H T c R \<and>
    ri_config_class G H T c (RIPNew n K Q) = ri_config_class G H T c (RIPNew e K R)"
    by (rule ri_fresh_receive_subst, fact rep_q, fact nf, fact ef)
  from graph_ex obtain R where graph_at: "ri_proc_subst (?E(n := Some K)) T ?J T (id(n := e)) RI_X Q R"
    and rep_r: "ri_config_rep (G(e := Some K)) H T c R" and eq_at: "ri_config_class G H T c (RIPNew n K Q) = ri_config_class G H T c (RIPNew e K R)" by (elim exE conjE)
  have pair_at: "ri_subst_pair (?J(n := Some K)) T ?J T (id(n := e)) RI_X"
    by (rule ri_name_completion_pair, rule ri_ctx_update_finite, fact fg, fact ft, fact en_big, fact decl_at)
  have same_maps: "ri_maps_agree (?E(n := Some K)) T (id(n := e)) RI_X (id(n := e)) RI_X" unfolding ri_maps_agree_def by simp
  have graph_big: "ri_proc_subst (?J(n := Some K)) T ?J T (id(n := e)) RI_X Q R"
    by (rule ri_proc_subst_context_extension, fact graph_at, fact pair_at, rule ri_ctx_extends_update_same,
        rule ri_ctx_fresh_extend, fact ef, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, fact same_maps)
  have red_big: "ri_red k ?J T (RIPPar (RIPNOut ?a e) P) R" by (rule ri_lts_nin_full_red, fact st_big, fact decl_at, fact graph_big)
  have closed_at: "ri_red k ?E T (RIPNew e K (RIPPar (RIPNOut ?a e) P)) (RIPNew e K R)"
    by (rule ri_red.ActNew, fact fg, fact ft, fact ef, fact red_big)
  let ?p = "(atom e \<rightleftharpoons> atom d)"
  have env_at: "?p \<bullet> ?E = ?E" by (rule ri_name_swap_outer(1), fact fg, fact ft, fact ef, fact df)
  have val_at: "?p \<bullet> T = T" by (rule ri_name_swap_outer(2), fact fg, fact ft, fact ef, fact df)
  have pe: "?p \<bullet> e = d" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have decl_a: "?E ?a = Some RINameKind" by (fact ri_lts_label[OF raw_at, unfolded ri_action_wf.simps, THEN conjunct1])
  have am: "?a \<in> dom ?E" by (rule domI, fact decl_a)
  have ea: "atom e \<noteq> atom ?a" using ef am by auto
  have da: "atom d \<noteq> atom ?a" using df am by auto
  have pa: "?p \<bullet> ?a = ?a" by (rule ri_swap_fix_atom, fact ea, fact da)
  have pp: "?p \<bullet> P = P" by (rule ri_name_swap_proc_fixed, rule ri_config_rep_proc, fact cp, fact ef, fact df)
  have pr: "?p \<bullet> RIPNew e K R = RIPNew e K R"
    by (rule ri_name_swap_proc_fixed, rule ri_red_subject, fact closed_at, fact ef, fact df)
  have source_move: "?p \<bullet> RIPNew e K (RIPPar (RIPNOut ?a e) P) = RIPNew d K (RIPPar (RIPNOut ?a d) P)"
    unfolding ri_proc.perm_simps permute_pure pe pa pp by (rule refl)
  have final_at: "ri_red k ?E T (RIPNew d K (RIPPar (RIPNOut ?a d) P)) (RIPNew e K R)"
    by (fact ri_red_perm_forward[OF closed_at, where p="?p", unfolded env_at val_at source_move pr])
  show ?thesis by (rule exI[where x="RIPNew e K R"], rule conjI, fact final_at, fact eq_at[symmetric])
qed

lemma ri_fresh_challenge_completion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes st_at: "ri_nin_res_step k G H T X u K C" and recv_at: "ri_fresh_receive G H T K C Z"
    and ch_at: "ri_fresh_challenge G H T u d K X B"
  shows "ri_sem_tau k G H T B Z"
proof -
  have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nin_step_source_parts(1), fact st_at)
  have df: "d \<notin> dom G" by (fact ch_at[unfolded ri_fresh_challenge_def, THEN conjunct1])
  have ex_at: "\<exists>c P Q. ri_config_rep G H T c P \<and> ri_config_rep G H T c Q \<and> X = ri_config_class G H T c P \<and>
    X = ri_config_class G H T c Q \<and> d \<notin> dom (ri_chart_env G H c)" by (rule ri_nwss_pair_fresh_chart, fact xc, fact xc, fact df)
  from ex_at obtain c P where cp: "ri_config_rep G H T c P" and xx: "X = ri_config_class G H T c P" and df_c: "d \<notin> dom (ri_chart_env G H c)" by (elim exE conjE)
  have um: "u \<in> ri_refs G H" by (fact st_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  have step_ex: "\<exists>n Q. ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q \<and>
    C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)"
    by (rule ri_nin_res_step_rep[THEN iffD1], fact cp, fact um, fact st_at[unfolded xx])
  from step_ex obtain n Q where raw_at: "ri_lts k (ri_chart_env G H c) T P (RIANIn (ri_realize_ref c u) n K) Q"
    and cc: "C = ri_name_res_class G H T K n (ri_config_class (G(n := Some K)) H T c Q)" by (elim exE conjE)
  have rep_q: "ri_config_rep (G(n := Some K)) H T c Q" by (rule ri_nin_raw_open_at(1), fact cp, fact raw_at)
  have open_at: "ri_name_res_open G H T K C n (ri_config_class (G(n := Some K)) H T c Q)"
    unfolding cc by (rule ri_nin_raw_open_at(3), fact cp, fact raw_at)
  have close_at: "ri_name_close_at G H T n K (ri_config_class (G(n := Some K)) H T c Q) Z"
    by (rule ri_fresh_receive_open, fact recv_at, fact open_at)
  have zz: "Z = ri_config_class G H T c (RIPNew n K Q)" by (rule ri_name_close_at_rep, fact close_at, fact rep_q, rule refl)
  let ?P = "RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c u) d) P)"
  have bb: "B = ri_config_class G H T c ?P" by (rule ri_fresh_challenge_rep, fact ch_at, fact cp, fact xx, fact df_c)
  obtain R where red_at: "ri_red k (ri_chart_env G H c) T ?P R" and rr: "ri_config_class G H T c R = ri_config_class G H T c (RIPNew n K Q)"
    using ri_fresh_challenge_completion_raw[OF cp raw_at df_c] by (elim exE conjE)
  have rep_b: "ri_config_rep G H T c ?P" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp, rule ri_red_source, fact red_at)
  show ?thesis unfolding bb by (rule ri_sem_tau_rep[THEN iffD2], fact rep_b, rule exI[where x=R], rule conjI, fact red_at, rule trans, fact zz, fact rr[symmetric])
qed

end
