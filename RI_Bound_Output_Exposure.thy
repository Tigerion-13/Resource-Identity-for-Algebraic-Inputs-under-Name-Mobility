theory RI_Bound_Output_Exposure
  imports RI_Name_Output_Exposure
begin

text \<open>Exact exposed-owner normal form of an arbitrary raw BOut
  derivation, including Cong. The printed action binder and the literal
  derivative are preserved. This does not identify the exposed owner
  with a particular source restriction across an arbitrary SC proof.\<close>

lemma ri_bout_exposure_par:
  fixes G :: "'d::fs ri_nctx"
  assumes sc_at: "ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) A))"
    and inside_at: "ri_proc_wf (G(m := Some L)) T (RIPPar (RIPNOut a m) A)"
    and mf: "m \<notin> dom G" and q_at: "ri_proc_wf G T Q"
  shows "ri_sc G T (RIPPar P Q) (RIPNew m L (RIPPar (RIPNOut a m) (RIPPar A Q)))"
proof -
  note fin_at = ri_proc_wf_finite[OF q_at]
  have fg: "finite (dom G)" by (fact fin_at[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin_at[THEN conjunct2])
  let ?J = "G(m := Some L)"
  let ?B = "RIPPar (RIPNOut a m) A"
  have fj: "finite (dom ?J)" unfolding ri_scope_dom_update using fg by simp
  have q_big: "ri_proc_wf ?J T Q"
    by (rule ri_proc_wf_weaken, fact q_at, fact fj, fact ft, rule ri_ctx_fresh_extend, fact mf, simp add: ri_ctx_extends_def)
  have unused_at: "m \<notin> ri_proc_names Q" using ri_proc_wf_names[OF q_at] mf by blast
  have first_at: "ri_sc G T (RIPPar P Q) (RIPPar (RIPNew m L ?B) Q)"
    by (rule ri_sc_par_left, fact sc_at, fact q_at)
  have second_at: "ri_sc G T (RIPPar (RIPNew m L ?B) Q) (RIPPar Q (RIPNew m L ?B))"
    by (rule ri_sc_par_comm_wf, rule ri_sc_target, fact sc_at, fact q_at)
  have third_at: "ri_sc G T (RIPPar Q (RIPNew m L ?B)) (RIPNew m L (RIPPar Q ?B))"
    by (rule ri_sc.SCSym, rule ri_sc_extrusion, fact mf, fact unused_at, fact q_big, fact inside_at)
  have inner_comm: "ri_sc ?J T (RIPPar Q ?B) (RIPPar ?B Q)"
    by (rule ri_sc_par_comm_wf, fact q_big, fact inside_at)
  note parts_at = ri_completion_wf_par_components[OF inside_at]
  have inner_assoc: "ri_sc ?J T (RIPPar ?B Q) (RIPPar (RIPNOut a m) (RIPPar A Q))"
    by (rule ri_sc_par_assoc_wf, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2], fact q_big)
  have fourth_at: "ri_sc G T (RIPNew m L (RIPPar Q ?B)) (RIPNew m L (RIPPar (RIPNOut a m) (RIPPar A Q)))"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact mf, rule ri_sc.SCTrans, fact inner_comm, fact inner_assoc)
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, rule ri_sc.SCTrans, fact second_at,
      rule ri_sc.SCTrans, fact third_at, fact fourth_at)
qed

lemma ri_bout_exposure_res:
  fixes G :: "'d::fs ri_nctx"
  assumes sc_at: "ri_sc (G(n := Some K)) T P (RIPNew m L (RIPPar (RIPNOut a m) A))"
    and inside_at: "ri_proc_wf ((G(n := Some K))(m := Some L)) T (RIPPar (RIPNOut a m) A)"
    and nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and nm: "n \<noteq> m" and na: "n \<noteq> a"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_sc G T (RIPNew n K P) (RIPNew m L (RIPPar (RIPNOut a m) (RIPNew n K A)))"
proof -
  let ?B = "RIPPar (RIPNOut a m) A"
  let ?J = "G(m := Some L)"
  have env_at: "(G(n := Some K))(m := Some L) = ?J(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have inside_new: "ri_proc_wf (?J(n := Some K)) T ?B"
    by (fact inside_at[unfolded env_at])
  have fj: "finite (dom ?J)" unfolding ri_scope_dom_update using fg by simp
  have nf_new: "n \<notin> dom ?J" using nf nm unfolding ri_scope_dom_update by simp
  have inner_new: "ri_proc_wf ?J T (RIPNew n K ?B)"
    by (rule ri_proc_wf.WFNew, fact fj, fact ft, fact nf_new, fact inside_new)
  have right_at: "ri_proc_wf G T (RIPNew m L (RIPNew n K ?B))"
    by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact mf, fact inner_new)
  have first_at: "ri_sc G T (RIPNew n K P) (RIPNew n K (RIPNew m L ?B))"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact nf, fact sc_at)
  have second_at: "ri_sc G T (RIPNew n K (RIPNew m L ?B)) (RIPNew m L (RIPNew n K ?B))"
    by (rule ri_sc.SCNewComm, fact nf, fact mf, fact nm, rule ri_sc_target, fact first_at, fact right_at)
  have unused_at: "n \<notin> ri_proc_names (RIPNOut a m :: 'd ri_proc)"
    using nm na unfolding ri_names_nout by simp
  note parts_at = ri_completion_wf_par_components[OF inside_new]
  have inner_sc: "ri_sc ?J T (RIPNew n K ?B) (RIPPar (RIPNOut a m) (RIPNew n K A))"
    by (rule ri_sc_extrusion, fact nf_new, fact unused_at, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2])
  have third_at: "ri_sc G T (RIPNew m L (RIPNew n K ?B)) (RIPNew m L (RIPPar (RIPNOut a m) (RIPNew n K A)))"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact mf, fact inner_sc)
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, rule ri_sc.SCTrans, fact second_at, fact third_at)
qed

lemma ri_bout_exposure_cong:
  fixes G :: "'d::fs ri_nctx"
  assumes pre_at: "ri_sc G T P U"
    and mid_at: "ri_sc G T U (RIPNew m L (RIPPar (RIPNOut a m) V))"
    and post_at: "ri_sc (G(m := Some L)) T V Q"
    and mf: "m \<notin> dom G"
    and out_at: "ri_proc_wf (G(m := Some L)) T (RIPNOut a m)"
  shows "ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
proof -
  note fin_at = ri_sc_finite[OF pre_at]
  have inner_at: "ri_sc (G(m := Some L)) T (RIPPar (RIPNOut a m) V) (RIPPar (RIPNOut a m) Q)"
    by (rule ri_sc_par_right, fact out_at, fact post_at)
  have end_at: "ri_sc G T (RIPNew m L (RIPPar (RIPNOut a m) V)) (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_sc.SCNew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact mf, fact inner_at)
  show ?thesis by (rule ri_sc.SCTrans, fact pre_at, rule ri_sc.SCTrans, fact mid_at, fact end_at)
qed

text \<open>The following formation lemma avoids opening a nominal binder
  by syntactic inversion at an unrelated printed coordinate.\<close>
lemma ri_bout_exposure_body_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes edge_at: "ri_lts k G T P (RIABOut a m L) Q"
  shows "ri_proc_wf (G(m := Some L)) T (RIPPar (RIPNOut a m) Q)"
proof -
  note lab_at = ri_lts_label[OF edge_at, unfolded ri_action_wf.simps]
  have dst_at: "ri_proc_wf (G(m := Some L)) T Q"
    by (fact ri_lts_subject[OF edge_at, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  note fin_at = ri_proc_wf_finite[OF dst_at]
  have mf: "m \<notin> dom G" by (fact lab_at[THEN conjunct2])
  have chan_at: "G a = Some RINameKind" by (fact lab_at[THEN conjunct1])
  have an: "a \<noteq> m" using mf chan_at by (auto intro: domI)
  have chan_big: "(G(m := Some L)) a = Some RINameKind" using an chan_at by simp
  have out_at: "ri_proc_wf (G(m := Some L)) T (RIPNOut a m)"
    by (rule ri_proc_wf.WFNOut, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact chan_big, simp)
  show ?thesis by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact out_at, fact dst_at)
qed

lemma ri_lts_bout_exposure_aux:
  fixes G :: "'d::fs ri_nctx"
  assumes edge_at: "ri_lts k G T P l Q" and eq_at: "l = RIABOut a m L"
  shows "ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
  using edge_at eq_at
proof (induction arbitrary: a m L rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn then show ?case by simp
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  note step_at = LPar.hyps(1)[unfolded LPar.prems]
  note label_at = ri_lts_label[OF step_at, unfolded ri_action_wf.simps]
  show ?case by (rule ri_bout_exposure_par, rule LPar.IH, fact LPar.prems,
      rule ri_bout_exposure_body_wf, fact step_at, fact label_at[THEN conjunct2], fact LPar.hyps(2))
next
  case (LRes G0 T0 n0 k0 K0 P0 l0 P1)
  note step_at = LRes.hyps(4)[unfolded LRes.prems]
  note label_at = ri_lts_ok_label[OF LRes.hyps(6), unfolded LRes.prems ri_action_wf.simps]
  note avoid_at = LRes.hyps(5)[unfolded LRes.prems ri_action_names.simps]
  have nm: "n0 \<noteq> m" using avoid_at by simp
  have na: "n0 \<noteq> a" using avoid_at by simp
  show ?case by (rule ri_bout_exposure_res, rule LRes.IH, fact LRes.prems,
      rule ri_bout_exposure_body_wf, fact step_at, fact LRes.hyps(3), fact label_at[THEN conjunct2],
      fact nm, fact na, fact LRes.hyps(1), fact LRes.hyps(2))
next
  case (LOpen n G0 a0 k0 K0 T0 P0 P1)
  have child_at: "ri_sc (G0(n := Some K0)) T0 P0 (RIPPar (RIPNOut a0 n) P1)"
    by (rule ri_lts_nout_exposure, fact LOpen.hyps(3))
  note fin_at = ri_proc_wf_finite[OF ri_lts_ok_source[OF LOpen.hyps(4)]]
  have sc_at: "ri_sc G0 T0 (RIPNew n K0 P0) (RIPNew n K0 (RIPPar (RIPNOut a0 n) P1))"
    by (rule ri_sc.SCNew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact LOpen.hyps(1), fact child_at)
  show ?case using sc_at LOpen.prems by simp
next
  case LCong
  note step_at = LCong.hyps(2)[unfolded LCong.prems]
  note label_at = ri_lts_label[OF step_at, unfolded ri_action_wf.simps]
  note post_at = LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps]
  show ?case by (rule ri_bout_exposure_cong, fact LCong.hyps(1), rule LCong.IH, fact LCong.prems,
      fact post_at, fact label_at[THEN conjunct2], rule ri_completion_wf_par_components[THEN conjunct1],
      rule ri_bout_exposure_body_wf, fact step_at)
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_lts_bout_exposure:
  assumes edge_at: "ri_lts k G T P (RIABOut a m L) Q"
  shows "ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
  by (rule ri_lts_bout_exposure_aux, fact edge_at, rule refl)

end
