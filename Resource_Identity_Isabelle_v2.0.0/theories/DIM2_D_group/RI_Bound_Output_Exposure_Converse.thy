theory RI_Bound_Output_Exposure_Converse
  imports RI_NWSS_Seal_Foreign_Residual
begin

section \<open>Name Output Exposure\<close>

(* Source theory: RI_Name_Output_Exposure (v1.1.0). Original body follows. *)

text \<open>Exact name-output exposure. The residual is the literal LTS
  target, not a replacement chosen independently. No physical owner ID
  is inferred from equality of printed binders. This removes the LTS
  part of the restriction-inversion problem, leaving an SC problem.\<close>

lemma ri_nout_exposure_par:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc_at: "ri_sc G T P (RIPPar (RIPNOut a b) A)"
    and q_at: "ri_proc_wf G T Q"
  shows "ri_sc G T (RIPPar P Q) (RIPPar (RIPNOut a b) (RIPPar A Q))"
proof -
  have both_at: "ri_proc_wf G T (RIPPar (RIPNOut a b) A)"
    by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF both_at]
  have first_at: "ri_sc G T (RIPPar P Q) (RIPPar (RIPPar (RIPNOut a b) A) Q)"
    by (rule ri_sc_par_left, fact sc_at, fact q_at)
  have second_at: "ri_sc G T (RIPPar (RIPPar (RIPNOut a b) A) Q)
      (RIPPar (RIPNOut a b) (RIPPar A Q))"
    by (rule ri_sc_par_assoc_wf, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2], fact q_at)
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, fact second_at)
qed

lemma ri_nout_exposure_res:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc_at: "ri_sc (G(n := Some K)) T P (RIPPar (RIPNOut a b) A)"
    and nf: "n \<notin> dom G" and an: "n \<noteq> a" and bn: "n \<noteq> b"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_sc G T (RIPNew n K P) (RIPPar (RIPNOut a b) (RIPNew n K A))"
proof -
  have both_at: "ri_proc_wf (G(n := Some K)) T (RIPPar (RIPNOut a b) A)"
    by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF both_at]
  have unused_at: "n \<notin> ri_proc_names (RIPNOut a b :: 'd ri_proc)"
    using an bn unfolding ri_names_nout by simp
  have first_at: "ri_sc G T (RIPNew n K P) (RIPNew n K (RIPPar (RIPNOut a b) A))"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact nf, fact sc_at)
  have second_at: "ri_sc G T (RIPNew n K (RIPPar (RIPNOut a b) A))
      (RIPPar (RIPNOut a b) (RIPNew n K A))"
    by (rule ri_sc_extrusion, fact nf, fact unused_at, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2])
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, fact second_at)
qed

lemma ri_nout_exposure_cong:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pre_at: "ri_sc G T P U"
    and mid_at: "ri_sc G T U (RIPPar (RIPNOut a b) V)"
    and post_at: "ri_sc G T V Q"
  shows "ri_sc G T P (RIPPar (RIPNOut a b) Q)"
proof -
  have both_at: "ri_proc_wf G T (RIPPar (RIPNOut a b) V)"
    by (rule ri_sc_target, fact mid_at)
  have out_at: "ri_proc_wf G T (RIPNOut a b)"
    by (rule ri_completion_wf_par_components[THEN conjunct1], fact both_at)
  have end_at: "ri_sc G T (RIPPar (RIPNOut a b) V) (RIPPar (RIPNOut a b) Q)"
    by (rule ri_sc_par_right, fact out_at, fact post_at)
  show ?thesis by (rule ri_sc.SCTrans, fact pre_at, rule ri_sc.SCTrans, fact mid_at, fact end_at)
qed

lemma ri_lts_nout_exposure_aux:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge_at: "ri_lts k G T P l Q" and eq_at: "l = RIANOut a b"
  shows "ri_sc G T P (RIPPar (RIPNOut a b) Q)"
  using edge_at eq_at
proof (induction arbitrary: a b rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn then show ?case by simp
next
  case LVOut then show ?case by simp
next
  case LNOut
  note wf_at = LNOut.hyps(3)[THEN ri_lts_ok_source]
  note sc_at = ri_sc.SCSym[OF ri_sc_par_unit[OF wf_at]]
  show ?case using sc_at LNOut.prems by simp
next
  case LPar
  show ?case by (rule ri_nout_exposure_par, rule LPar.IH, fact LPar.prems, fact LPar.hyps(2))
next
  case (LRes G0 T0 n0 k0 K0 P0 l0 P1)
  note avoid_at = LRes.hyps(5)[unfolded LRes.prems ri_action_names.simps]
  have an: "n0 \<noteq> a" using avoid_at by simp
  have bn: "n0 \<noteq> b" using avoid_at by simp
  show ?case by (rule ri_nout_exposure_res, rule LRes.IH, fact LRes.prems,
      fact LRes.hyps(3), fact an, fact bn, fact LRes.hyps(1), fact LRes.hyps(2))
next
  case LOpen then show ?case by simp
next
  case LCong
  note post_at = LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps]
  show ?case by (rule ri_nout_exposure_cong, fact LCong.hyps(1), rule LCong.IH, fact LCong.prems, fact post_at)
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_lts_nout_exposure:
  assumes edge_at: "ri_lts k G T P (RIANOut a b) Q"
  shows "ri_sc G T P (RIPPar (RIPNOut a b) Q)"
  by (rule ri_lts_nout_exposure_aux, fact edge_at, rule refl)

lemma ri_nout_exposure_lts:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc_at: "ri_sc G T P (RIPPar (RIPNOut a b) Q)"
  shows "ri_lts k G T P (RIANOut a b) Q"
proof -
  have both_at: "ri_proc_wf G T (RIPPar (RIPNOut a b) Q)" by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF both_at]
  have out_at: "ri_proc_wf G T (RIPNOut a b)" by (fact parts_at[THEN conjunct1])
  have q_at: "ri_proc_wf G T Q" by (fact parts_at[THEN conjunct2])
  obtain K where chan_at: "G a = Some RINameKind" and obj_at: "G b = Some K"
    using out_at by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
  note fin_at = ri_proc_wf_finite[OF q_at]
  have zero_at: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2])
  have form_at: "ri_lts_ok G T (RIPNOut a b) (RIANOut a b) RIPZero"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact out_at, rule conjI, rule conjI, fact chan_at, rule domI, fact obj_at, fact zero_at)
  have leaf_at: "ri_lts k G T (RIPNOut a b) (RIANOut a b) RIPZero"
    by (rule ri_lts.LNOut, fact chan_at, fact obj_at, fact form_at)
  have mid_at: "ri_lts k G T (RIPPar (RIPNOut a b) Q) (RIANOut a b) (RIPPar RIPZero Q)"
    by (rule ri_lts_par_intro, fact leaf_at, fact q_at)
  have post_at: "ri_sc G T (RIPPar RIPZero Q) Q"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact zero_at, fact q_at, rule ri_sc_par_unit, fact q_at)
  have form_end: "ri_lts_ok G T P (RIANOut a b) Q"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule ri_sc_source, fact sc_at, rule conjI, rule conjI, fact chan_at, rule domI, fact obj_at, fact q_at)
  have post_typed: "ri_sc (ri_action_nctx G (RIANOut a b)) (ri_action_vctx G T (RIANOut a b)) (RIPPar RIPZero Q) Q"
    unfolding ri_action_nctx.simps ri_action_vctx.simps by (fact post_at)
  show ?thesis by (rule ri_lts.LCong, fact sc_at, fact mid_at, fact post_typed, fact form_end)
qed

lemma ri_lts_nout_exposure_iff:
  "ri_lts k G T P (RIANOut a b) Q \<longleftrightarrow> ri_sc G T P (RIPPar (RIPNOut a b) Q)"
  by (rule iffI, rule ri_lts_nout_exposure, assumption, rule ri_nout_exposure_lts, assumption)


section \<open>Bound Output Exposure\<close>

(* Source theory: RI_Bound_Output_Exposure (v1.1.0). Original body follows. *)

text \<open>Exact exposed-owner normal form of an arbitrary raw BOut
  derivation, including Cong. The printed action binder and the literal
  derivative are preserved. This does not identify the exposed owner
  with a particular source restriction across an arbitrary SC proof.\<close>

lemma ri_bout_exposure_par:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Bound Output Exposure Converse\<close>

(* Source theory: RI_Bound_Output_Exposure_Converse (v1.1.0). Original body follows. *)

text \<open>Reconstruct a literal BOut endpoint from an exposed source
  equation, using LNOut, Par, Cong and Open. The complete action formation
  is essential: an output on a private subject is not an external BOut.\<close>

lemma ri_bout_exposure_lts:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc_at: "ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    and lab_at: "ri_action_wf G T (RIABOut a m L)"
  shows "ri_lts k G T P (RIABOut a m L) Q"
proof -
  have mf: "m \<notin> dom G" by (fact lab_at[unfolded ri_action_wf.simps, THEN conjunct2])
  have chan_at: "G a = Some RINameKind" by (fact lab_at[unfolded ri_action_wf.simps, THEN conjunct1])
  have an: "a \<noteq> m" using mf chan_at by (auto intro: domI)
  have src_at: "ri_proc_wf G T (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_sc_target, fact sc_at)
  have both_at: "ri_proc_wf (G(m := Some L)) T (RIPPar (RIPNOut a m) Q)"
    by (rule ri_boundary_wf_new_body, fact src_at, fact mf)
  have dst_at: "ri_proc_wf (G(m := Some L)) T Q"
    by (rule ri_completion_wf_par_components[THEN conjunct2], fact both_at)
  have child_at: "ri_lts k (G(m := Some L)) T (RIPPar (RIPNOut a m) Q) (RIANOut a m) Q"
    by (rule ri_nout_exposure_lts, rule ri_sc.SCRef, fact both_at)
  have form_at: "ri_lts_ok G T (RIPNew m L (RIPPar (RIPNOut a m) Q)) (RIABOut a m L) Q"
    unfolding ri_lts_ok_def ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact src_at, rule conjI, fact lab_at, fact dst_at)
  have edge_at: "ri_lts k G T (RIPNew m L (RIPPar (RIPNOut a m) Q)) (RIABOut a m L) Q"
    by (rule ri_lts.LOpen, fact mf, fact an, fact child_at, fact form_at)
  show ?thesis by (rule ri_lts_source_sc, fact sc_at, fact edge_at)
qed

lemma ri_lts_bout_exposure_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  shows "ri_lts k G T P (RIABOut a m L) Q \<longleftrightarrow>
    ri_action_wf G T (RIABOut a m L) \<and>
    ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
proof (rule iffI)
  assume edge_at: "ri_lts k G T P (RIABOut a m L) Q"
  show "ri_action_wf G T (RIABOut a m L) \<and>
    ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule conjI, rule ri_lts_label, fact edge_at, rule ri_lts_bout_exposure, fact edge_at)
next
  assume both_at: "ri_action_wf G T (RIABOut a m L) \<and>
    ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
  show "ri_lts k G T P (RIABOut a m L) Q"
    by (rule ri_bout_exposure_lts, fact both_at[THEN conjunct2], fact both_at[THEN conjunct1])
qed

text \<open>A first actual outer-to-child inversion covering a vacuous
  retained owner, even through arbitrary original Cong. No conclusion
  about a live owner is inferred from this lemma.\<close>
lemma ri_sc_vacuous_new:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf_at: "ri_proc_wf G T P" and nf: "n \<notin> dom G"
  shows "ri_sc G T (RIPNew n K P) P"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have fg: "finite (dom G)" by (fact fin_at[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin_at[THEN conjunct2])
  let ?J = "G(n := Some K)"
  have fj: "finite (dom ?J)" unfolding ri_scope_dom_update using fg by simp
  have big_at: "ri_proc_wf ?J T P"
    by (rule ri_proc_wf_weaken, fact wf_at, fact fj, fact ft, rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
  have zero_at: "ri_proc_wf ?J T RIPZero" by (rule ri_proc_wf.WFZero, fact fj, fact ft)
  have unused_at: "n \<notin> ri_proc_names P" using ri_proc_wf_names[OF wf_at] nf by blast
  have first_at: "ri_sc G T (RIPNew n K P) (RIPNew n K (RIPPar P RIPZero))"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact nf, rule ri_sc.SCSym, rule ri_sc_par_unit, fact big_at)
  have second_at: "ri_sc G T (RIPNew n K (RIPPar P RIPZero)) (RIPPar P (RIPNew n K RIPZero))"
    by (rule ri_sc_extrusion, fact nf, fact unused_at, fact big_at, fact zero_at)
  have third_at: "ri_sc G T (RIPPar P (RIPNew n K RIPZero)) (RIPPar P RIPZero)"
    by (rule ri_sc_par_right, fact wf_at, rule ri_sc_new_unit, fact fg, fact ft, fact nf)
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, rule ri_sc.SCTrans, fact second_at,
      rule ri_sc.SCTrans, fact third_at, rule ri_sc_par_unit, fact wf_at)
qed

lemma ri_seal_raw_bout_vacuous_inversion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf_at: "ri_proc_wf G T P" and nf: "n \<notin> dom G" and nm: "n \<noteq> m"
    and outer_at: "ri_lts k G T (RIPNew n K P) (RIABOut a m L) Q"
  shows "ri_lts k (G(n := Some K)) T P (RIABOut a m L) Q"
    and "ri_sc (G(m := Some L)) T Q (RIPNew n K Q)"
proof -
  note lab_at = ri_lts_label[OF outer_at, unfolded ri_action_wf.simps]
  have mf: "m \<notin> dom G" by (fact lab_at[THEN conjunct2])
  have chan_at: "G a = Some RINameKind" by (fact lab_at[THEN conjunct1])
  have na: "n \<noteq> a" using chan_at nf by (auto intro: domI)
  have chan_big: "(G(n := Some K)) a = Some RINameKind" using na chan_at by simp
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf nm unfolding ri_scope_dom_update by auto
  have lab_big: "ri_action_wf (G(n := Some K)) T (RIABOut a m L)"
    unfolding ri_action_wf.simps by (rule conjI, fact chan_big, fact mf_big)
  have vac_at: "ri_sc G T (RIPNew n K P) P" by (rule ri_sc_vacuous_new, fact wf_at, fact nf)
  have exp_at: "ri_sc G T (RIPNew n K P) (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_lts_bout_exposure, fact outer_at)
  have sc_at: "ri_sc G T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact vac_at, fact exp_at)
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have fg: "finite (dom (G(n := Some K)))" unfolding ri_scope_dom_update using fin_at[THEN conjunct1] by simp
  have big_at: "ri_sc (G(n := Some K)) T P (RIPNew m L (RIPPar (RIPNOut a m) Q))"
    by (rule ri_sc_weaken, fact sc_at, fact fg, fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
  show "ri_lts k (G(n := Some K)) T P (RIABOut a m L) Q"
    by (rule ri_bout_exposure_lts, fact big_at, fact lab_big)
  have dst_at: "ri_proc_wf (G(m := Some L)) T Q"
    by (fact ri_lts_subject[OF outer_at, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have nf_new: "n \<notin> dom (G(m := Some L))" using nf nm unfolding ri_scope_dom_update by simp
  show "ri_sc (G(m := Some L)) T Q (RIPNew n K Q)"
    by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact dst_at, fact nf_new)
qed

lemma ri_seal_raw_bout_vacuous_refresh:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf_at: "ri_proc_wf G T P" and nf: "n \<notin> dom G"
    and outer_at: "ri_lts k G T (RIPNew n K P) (RIABOut a m L) Q"
  shows "\<exists>c. c \<notin> dom G \<and> c \<noteq> m \<and>
    RIPNew n K P = RIPNew c K P \<and>
    ri_lts k (G(c := Some K)) T P (RIABOut a m L) Q \<and>
    ri_sc (G(m := Some L)) T Q (RIPNew c K Q)"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have fg: "finite (dom G)" by (fact fin_at[THEN conjunct1])
  have atoms_at: "finite (atom ` insert m (dom G))" using fg by simp
  obtain c :: ri_name where atom_at: "atom c \<notin> atom ` insert m (dom G)"
    by (rule obtain_at_base[OF atoms_at])
  have outside_at: "c \<notin> insert m (dom G)" using atom_at by auto
  have cf: "c \<notin> dom G" and cm: "c \<noteq> m" using outside_at by auto+
  have fbig: "finite (dom (G(n := Some K)))" unfolding ri_scope_dom_update using fg by simp
  have big_at: "ri_proc_wf (G(n := Some K)) T P"
    by (rule ri_proc_wf_weaken, fact wf_at, fact fbig, fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
  have alpha_at: "RIPNew n K P = RIPNew c K ((atom n \<rightleftharpoons> atom c) \<bullet> P)"
    by (rule ri_new_typed_alpha, fact big_at, fact cf)
  have fixed_at: "(atom n \<rightleftharpoons> atom c) \<bullet> P = P"
    by (rule ri_name_swap_proc_fixed, fact wf_at, fact nf, fact cf)
  have eq_at: "RIPNew n K P = RIPNew c K P" by (fact alpha_at[unfolded fixed_at])
  have moved_at: "ri_lts k G T (RIPNew c K P) (RIABOut a m L) Q"
    by (fact outer_at[unfolded eq_at])
  have child_at: "ri_lts k (G(c := Some K)) T P (RIABOut a m L) Q"
    by (rule ri_seal_raw_bout_vacuous_inversion(1), fact wf_at, fact cf, fact cm, fact moved_at)
  have post_at: "ri_sc (G(m := Some L)) T Q (RIPNew c K Q)"
    by (rule ri_seal_raw_bout_vacuous_inversion(2), fact wf_at, fact cf, fact cm, fact moved_at)
  show ?thesis by (rule exI[where x=c], rule conjI, fact cf, rule conjI, fact cm,
      rule conjI, fact eq_at, rule conjI, fact child_at, fact post_at)
qed

end
