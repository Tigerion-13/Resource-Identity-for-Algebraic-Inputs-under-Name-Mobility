theory RI_Barb_Output_Equivalence
  imports RI_NWSS_Weak_Matching RI_LTS_Introduction
begin

text \<open>FV157 (B.74), exact immediate barb/output correspondence. The
actual active witness supplies an output, and an actual output derivation
supplies an active witness. The subject is never hidden by a restriction.\<close>
fun ri_raw_output_on :: "ri_name \<Rightarrow> 'd ri_action \<Rightarrow> bool" where
  "ri_raw_output_on a (RIAVOut b v) = (a = b)"
| "ri_raw_output_on a (RIANOut b c) = (a = b)"
| "ri_raw_output_on a (RIABOut b c K) = (a = b)"
| "ri_raw_output_on a _ = False"

lemma ri_raw_output_declared:
  assumes label_at: "ri_action_wf G T l" and out_at: "ri_raw_output_on a l"
  shows "a \<in> dom G"
  using label_at out_at by (cases l) (auto intro: domI)

lemma ri_output_prefix_lts:
  assumes wf_at: "ri_proc_wf G T L" and out_at: "ri_output_on a L"
  shows "\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T L l Q"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have zero_at: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2])
  from out_at show ?thesis unfolding ri_output_on_def
  proof (elim disjE exE)
    fix b assume eq_at: "L = RIPNOut a b"
    have wf_out: "ri_proc_wf G T (RIPNOut a b)" by (fact wf_at[unfolded eq_at])
    obtain K where chan_at: "G a = Some RINameKind" and obj_at: "G b = Some K"
      using wf_out by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
    have form_at: "ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero"
      unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
      by (rule conjI, fact wf_out, rule conjI, rule conjI, fact chan_at, rule domI, fact obj_at, fact zero_at)
    have edge_at: "ri_lts k G T L (RIANOut a b) RIPZero" unfolding eq_at
      by (rule ri_lts.LNOut, fact chan_at, fact obj_at, fact form_at)
    show ?thesis by (rule exI[where x="RIANOut a b"], rule exI[where x=RIPZero], rule conjI, simp, fact edge_at)
  next
    fix v assume eq_at: "L = RIPVOut a v"
    have wf_out: "ri_proc_wf G T (RIPVOut a v)" by (fact wf_at[unfolded eq_at])
    obtain D where chan_at: "G a = Some (RIValueKind D)" and adm_at: "ri_value_adm T v D"
      using wf_out by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
    have form_at: "ri_lts_ok G T (RIPVOut a v) (RIAVOut a v) RIPZero"
      unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
      by (rule conjI, fact wf_out, rule conjI, rule exI[where x=D], rule conjI, fact chan_at, fact adm_at, fact zero_at)
    have edge_at: "ri_lts k G T L (RIAVOut a v) RIPZero" unfolding eq_at
      by (rule ri_lts.LVOut, fact chan_at, fact adm_at, fact form_at)
    show ?thesis by (rule exI[where x="RIAVOut a v"], rule exI[where x=RIPZero], rule conjI, simp, fact edge_at)
  qed
qed

lemma ri_lts_source_sc:
  assumes pre_at: "ri_sc G T P U" and edge_at: "ri_lts k G T U l V"
  shows "ri_lts k G T P l V"
proof -
  have dst_at: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) V" by (rule ri_lts_subject, fact edge_at)
  have form_at: "ri_lts_ok G T P l V" unfolding ri_lts_ok_def
    by (rule conjI, rule ri_sc_source, fact pre_at, rule conjI, rule ri_lts_label, fact edge_at, fact dst_at)
  show ?thesis by (rule ri_lts.LCong, fact pre_at, fact edge_at, rule ri_sc.SCRef, fact dst_at, fact form_at)
qed

lemma ri_output_lts_new:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fresh_at: "n \<notin> dom G"
    and pub_at: "a \<in> dom G" and out_at: "ri_raw_output_on a l"
    and edge_at: "ri_lts k (G(n := Some K)) T P l Q"
  shows "\<exists>l' Q'. ri_raw_output_on a l' \<and> ri_lts k G T (RIPNew n K P) l' Q'"
proof -
  have ne_at: "a \<noteq> n" using pub_at fresh_at by blast
  have src_at: "ri_proc_wf G T (RIPNew n K P)" by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact fresh_at, rule ri_lts_source, fact edge_at)
  have lab_at: "ri_action_wf (G(n := Some K)) T l" by (rule ri_lts_label, fact edge_at)
  have dst_at: "ri_proc_wf (ri_action_nctx (G(n := Some K)) l) (ri_action_vctx (G(n := Some K)) T l) Q" by (rule ri_lts_subject, fact edge_at)
  show ?thesis
  proof (cases l)
    case RITau then show ?thesis using out_at by simp
  next
    case RIANIn then show ?thesis using out_at by simp
  next
    case RIADemand then show ?thesis using out_at by simp
  next
    case (RIAVOut b v)
    have eq_at: "b = a" using out_at unfolding RIAVOut by simp
    have lab_small: "ri_action_wf G T l" using lab_at ne_at unfolding RIAVOut eq_at by simp
    have unused_at: "n \<notin> ri_action_names l" using ne_at unfolding RIAVOut eq_at by simp
    have dst_small: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) (RIPNew n K Q)"
      unfolding RIAVOut ri_action_nctx.simps ri_action_vctx.simps
      by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact fresh_at, fact dst_at[unfolded RIAVOut ri_action_nctx.simps ri_action_vctx.simps])
    have form_at: "ri_lts_ok G T (RIPNew n K P) l (RIPNew n K Q)" unfolding ri_lts_ok_def
      by (rule conjI, fact src_at, rule conjI, fact lab_small, fact dst_small)
    have lifted_at: "ri_lts k G T (RIPNew n K P) l (RIPNew n K Q)"
      by (rule ri_lts.LRes, fact fg, fact ft, fact fresh_at, fact edge_at, fact unused_at, fact form_at)
    show ?thesis by (rule exI[where x=l], rule exI[where x="RIPNew n K Q"], rule conjI, fact out_at, fact lifted_at)
  next
    case (RIANOut b c)
    have eq_at: "b = a" using out_at unfolding RIANOut by simp
    have chan_at: "G a = Some RINameKind" using lab_at ne_at unfolding RIANOut eq_at by simp
    show ?thesis
    proof (cases "c = n")
      case True
      have raw_at: "ri_lts k (G(n := Some K)) T P (RIANOut a n) Q" by (fact edge_at[unfolded RIANOut eq_at True])
      have lab_small: "ri_action_wf G T (RIABOut a n K)" using chan_at fresh_at by simp
      have form_at: "ri_lts_ok G T (RIPNew n K P) (RIABOut a n K) Q" unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps
        by (rule conjI, fact src_at, rule conjI, fact lab_small, fact dst_at[unfolded RIANOut ri_action_nctx.simps ri_action_vctx.simps])
      have lifted_at: "ri_lts k G T (RIPNew n K P) (RIABOut a n K) Q" by (rule ri_lts.LOpen, fact fresh_at, fact ne_at, fact raw_at, fact form_at)
      show ?thesis by (rule exI[where x="RIABOut a n K"], rule exI[where x=Q], rule conjI, simp, fact lifted_at)
    next
      case False
      have obj_big: "c \<in> dom (G(n := Some K))" by (fact lab_at[unfolded RIANOut ri_action_wf.simps, THEN conjunct2])
      have obj_at: "c \<in> dom G" using obj_big False unfolding ri_scope_dom_update by simp
      have lab_small: "ri_action_wf G T l" unfolding RIANOut eq_at ri_action_wf.simps by (rule conjI, fact chan_at, fact obj_at)
      have unused_at: "n \<notin> ri_action_names l" using ne_at False unfolding RIANOut eq_at by simp
      have dst_small: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) (RIPNew n K Q)"
        unfolding RIANOut ri_action_nctx.simps ri_action_vctx.simps
        by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact fresh_at, fact dst_at[unfolded RIANOut ri_action_nctx.simps ri_action_vctx.simps])
      have form_at: "ri_lts_ok G T (RIPNew n K P) l (RIPNew n K Q)" unfolding ri_lts_ok_def
        by (rule conjI, fact src_at, rule conjI, fact lab_small, fact dst_small)
      have lifted_at: "ri_lts k G T (RIPNew n K P) l (RIPNew n K Q)"
        by (rule ri_lts.LRes, fact fg, fact ft, fact fresh_at, fact edge_at, fact unused_at, fact form_at)
      show ?thesis by (rule exI[where x=l], rule exI[where x="RIPNew n K Q"], rule conjI, fact out_at, fact lifted_at)
    qed
  next
    case (RIABOut b c L)
    have eq_at: "b = a" using out_at unfolding RIABOut by simp
    have cf_big: "c \<notin> dom (G(n := Some K))" by (fact lab_at[unfolded RIABOut ri_action_wf.simps, THEN conjunct2])
    have cf: "c \<notin> dom G" and cn: "c \<noteq> n" using cf_big unfolding ri_scope_dom_update by simp_all
    have lab_small: "ri_action_wf G T l" using lab_at ne_at cf unfolding RIABOut eq_at by simp
    have unused_at: "n \<notin> ri_action_names l" using ne_at cn unfolding RIABOut eq_at by simp
    have nf: "n \<notin> dom (G(c := Some L))" using cn fresh_at unfolding ri_scope_dom_update by auto
    have fg_big: "finite (dom (G(c := Some L)))" by (rule ri_ctx_update_finite, fact fg)
    have env_eq: "(G(n := Some K))(c := Some L) = (G(c := Some L))(n := Some K)" using cn by (intro ri_sc_update_comm) simp
    have dst_small: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) (RIPNew n K Q)"
      unfolding RIABOut ri_action_nctx.simps ri_action_vctx.simps
      by (rule ri_proc_wf.WFNew, fact fg_big, fact ft, fact nf, fact dst_at[unfolded RIABOut ri_action_nctx.simps ri_action_vctx.simps env_eq])
    have form_at: "ri_lts_ok G T (RIPNew n K P) l (RIPNew n K Q)" unfolding ri_lts_ok_def
      by (rule conjI, fact src_at, rule conjI, fact lab_small, fact dst_small)
    have lifted_at: "ri_lts k G T (RIPNew n K P) l (RIPNew n K Q)"
      by (rule ri_lts.LRes, fact fg, fact ft, fact fresh_at, fact edge_at, fact unused_at, fact form_at)
    show ?thesis by (rule exI[where x=l], rule exI[where x="RIPNew n K Q"], rule conjI, fact out_at, fact lifted_at)
  qed
qed

lemma ri_active_output_lts:
  assumes ctx_at: "ri_act_wf G T A H U" and wf_at: "ri_proc_wf H U L"
    and out_at: "ri_output_on a L" and pub_at: "a \<in> dom G"
  shows "\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T (ri_act_plug A L) l Q"
  using ctx_at wf_at pub_at
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule ri_output_prefix_lts, fact AHole.prems(1), fact out_at)
next
  case (ALeft G0 T0 A0 H0 U0 R)
  obtain l Q where out_mid: "ri_raw_output_on a l" and edge_at: "ri_lts k G0 T0 (ri_act_plug A0 L) l Q"
    using ALeft.IH[OF ALeft.prems] by (elim exE conjE)
  show ?case unfolding ri_act_plug.simps
    by (rule exI[where x=l], rule exI, rule conjI, fact out_mid, rule ri_lts_par_intro, fact edge_at, fact ALeft.hyps(2))
next
  case (ARight G0 T0 R A0 H0 U0)
  obtain l Q where out_mid: "ri_raw_output_on a l" and edge_at: "ri_lts k G0 T0 (ri_act_plug A0 L) l Q"
    using ARight.IH[OF ARight.prems] by (elim exE conjE)
  have pre_at: "ri_sc G0 T0 (RIPPar R (ri_act_plug A0 L)) (RIPPar (ri_act_plug A0 L) R)"
    by (rule ri_sc_par_comm_wf, fact ARight.hyps(1), rule ri_lts_source, fact edge_at)
  have step_at: "ri_lts k G0 T0 (RIPPar (ri_act_plug A0 L) R) l (RIPPar Q R)" by (rule ri_lts_par_intro, fact edge_at, fact ARight.hyps(1))
  show ?case unfolding ri_act_plug.simps
    by (rule exI[where x=l], rule exI[where x="RIPPar Q R"], rule conjI, fact out_mid, rule ri_lts_source_sc, fact pre_at, fact step_at)
next
  case (ANew G0 T0 n K A0 H0 U0)
  have pub_big: "a \<in> dom (G0(n := Some K))" using ANew.prems(2) unfolding ri_scope_dom_update by simp
  obtain l Q where out_mid: "ri_raw_output_on a l" and edge_at: "ri_lts k (G0(n := Some K)) T0 (ri_act_plug A0 L) l Q"
    using ANew.IH[OF ANew.prems(1) pub_big] by (elim exE conjE)
  show ?case unfolding ri_act_plug.simps
    by (rule ri_output_lts_new, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact ANew.prems(2), fact out_mid, fact edge_at)
qed

lemma ri_barb_output_forward:
  assumes barb_at: "ri_barb G T P a"
  shows "\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T P l Q"
proof -
  from barb_at obtain A H U L where pub_at: "a \<in> dom G" and ctx_at: "ri_act_wf G T A H U"
    and wf_at: "ri_proc_wf H U L" and out_at: "ri_output_on a L" and pre_at: "ri_sc G T P (ri_act_plug A L)" by (rule ri_barbE)
  have exists_at: "\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T (ri_act_plug A L) l Q"
    by (rule ri_active_output_lts, fact ctx_at, fact wf_at, fact out_at, fact pub_at)
  from exists_at obtain l Q where out_mid: "ri_raw_output_on a l"
    and edge_at: "ri_lts k G T (ri_act_plug A L) l Q" by (elim exE conjE)
  show ?thesis by (rule exI[where x=l], rule exI[where x=Q], rule conjI, fact out_mid, rule ri_lts_source_sc, fact pre_at, fact edge_at)
qed

lemma ri_barb_par_right:
  assumes hit_at: "ri_barb G T P a" and wf_at: "ri_proc_wf G T Q"
  shows "ri_barb G T (RIPPar P Q) a"
proof -
  from hit_at obtain A H U L where pub_at: "a \<in> dom G" and ctx_at: "ri_act_wf G T A H U"
    and leaf_at: "ri_proc_wf H U L" and out_at: "ri_output_on a L" and sc_at: "ri_sc G T P (ri_act_plug A L)"
    and free_at: "a \<in> ri_proc_names (ri_act_plug A L)" by (rule ri_barbE)
  have ctx_big: "ri_act_wf G T (RIAParL Q # A) H U" by (rule ri_act_wf.ALeft, fact ctx_at, fact wf_at)
  have sc_big: "ri_sc G T (RIPPar P Q) (ri_act_plug (RIAParL Q # A) L)" unfolding ri_act_plug.simps
    by (rule ri_sc_par_left, fact sc_at, fact wf_at)
  have free_big: "a \<in> ri_proc_names (ri_act_plug (RIAParL Q # A) L)" unfolding ri_act_plug.simps ri_names_par by (rule UnI1, fact free_at)
  show ?thesis by (rule ri_barbI, fact pub_at, fact ctx_big, fact leaf_at, fact out_at, fact sc_big, fact free_big)
qed

lemma ri_barb_under_new:
  assumes hit_at: "ri_barb (G(n := Some K)) T P a" and pub_at: "a \<in> dom G"
    and fresh_at: "n \<notin> dom G" and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_barb G T (RIPNew n K P) a"
proof -
  from hit_at obtain A H U L where ctx_at: "ri_act_wf (G(n := Some K)) T A H U"
    and leaf_at: "ri_proc_wf H U L" and out_at: "ri_output_on a L" and sc_at: "ri_sc (G(n := Some K)) T P (ri_act_plug A L)"
    and free_at: "a \<in> ri_proc_names (ri_act_plug A L)" by (rule ri_barbE)
  have ctx_big: "ri_act_wf G T (RIANew n K # A) H U" by (rule ri_act_wf.ANew, fact fg, fact ft, fact fresh_at, fact ctx_at)
  have sc_big: "ri_sc G T (RIPNew n K P) (ri_act_plug (RIANew n K # A) L)" unfolding ri_act_plug.simps
    by (rule ri_sc.SCNew, fact fg, fact ft, fact fresh_at, fact sc_at)
  have ne_at: "a \<noteq> n" using pub_at fresh_at by blast
  have free_big: "a \<in> ri_proc_names (ri_act_plug (RIANew n K # A) L)" using free_at ne_at unfolding ri_act_plug.simps ri_names_new by simp
  show ?thesis by (rule ri_barbI, fact pub_at, fact ctx_big, fact leaf_at, fact out_at, fact sc_big, fact free_big)
qed

lemma ri_lts_output_barb:
  fixes G :: "'d::fs ri_nctx"
  assumes edge_at: "ri_lts k G T P l Q" and out_at: "ri_raw_output_on a l"
  shows "ri_barb G T P a"
  using edge_at out_at
proof (induction rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn then show ?case by simp
next
  case (LVOut G0 a0 D T0 v k0)
  have wf_at: "ri_proc_wf G0 T0 (RIPVOut a0 v)" by (rule ri_lts_ok_source, fact LVOut.hyps(3))
  have out_at: "ri_output_on a (RIPVOut a0 v :: 'd ri_proc)" using LVOut.prems unfolding ri_output_on_def by auto
  show ?case by (rule ri_barb_output, fact wf_at, fact out_at)
next
  case LNOut
  show ?case
    by (rule ri_barb_output, rule ri_lts_ok_source, fact LNOut.hyps(3), insert LNOut.prems, auto simp: ri_output_on_def)
next
  case LPar
  show ?case by (rule ri_barb_par_right, rule LPar.IH, fact LPar.prems, fact LPar.hyps(2))
next
  case (LRes G0 T0 n k0 K P0 l0 P1)
  have pub_at: "a \<in> dom G0" by (rule ri_raw_output_declared, rule ri_lts_ok_label, fact LRes.hyps(6), fact LRes.prems)
  show ?case by (rule ri_barb_under_new, rule LRes.IH, fact LRes.prems, fact pub_at, fact LRes.hyps(3), fact LRes.hyps(1), fact LRes.hyps(2))
next
  case (LOpen n G0 a0 k0 K T0 P0 P1)
  have pub_at: "a \<in> dom G0" by (rule ri_raw_output_declared, rule ri_lts_ok_label, fact LOpen.hyps(4), fact LOpen.prems)
  have inner_at: "ri_raw_output_on a (RIANOut a0 n :: 'd ri_action)" using LOpen.prems by simp
  have hit_at: "ri_barb (G0(n := Some K)) T0 P0 a" by (rule LOpen.IH, fact inner_at)
  note fin_at = ri_proc_wf_finite[OF ri_lts_ok_source[OF LOpen.hyps(4)]]
  show ?case by (rule ri_barb_under_new, fact hit_at, fact pub_at, fact LOpen.hyps(1), fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2])
next
  case LCong
  show ?case by (rule ri_barb_sc, rule ri_sc.SCSym, fact LCong.hyps(1), rule LCong.IH, fact LCong.prems)
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_barb_output_iff:
  "ri_barb G T P a \<longleftrightarrow> (\<exists>l Q. ri_raw_output_on a l \<and> ri_lts k G T P l Q)"
  by (rule iffI, rule ri_barb_output_forward, assumption, elim exE conjE, rule ri_lts_output_barb, assumption, assumption)

end
