theory RI_NWSS_Seal_Out_Field
  imports RI_NWSS_Seal_BOut_Field
begin

section \<open>Value Output Exposure\<close>

(* Source theory: RI_Value_Output_Exposure (v1.1.0). Original body follows. *)

text \<open>Exact value-output exposure with the literal LTS label and endpoint. SCAlgOut is retained within Cong.\<close>

lemma ri_vout_exposure_par:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc_at: "ri_sc G T P (RIPPar (RIPVOut a b) A)"
    and q_at: "ri_proc_wf G T Q"
  shows "ri_sc G T (RIPPar P Q) (RIPPar (RIPVOut a b) (RIPPar A Q))"
proof -
  have both_at: "ri_proc_wf G T (RIPPar (RIPVOut a b) A)"
    by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF both_at]
  have first_at: "ri_sc G T (RIPPar P Q) (RIPPar (RIPPar (RIPVOut a b) A) Q)"
    by (rule ri_sc_par_left, fact sc_at, fact q_at)
  have second_at: "ri_sc G T (RIPPar (RIPPar (RIPVOut a b) A) Q)
      (RIPPar (RIPVOut a b) (RIPPar A Q))"
    by (rule ri_sc_par_assoc_wf, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2], fact q_at)
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, fact second_at)
qed

lemma ri_vout_exposure_res:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc_at: "ri_sc (G(n := Some K)) T P (RIPPar (RIPVOut a b) A)"
    and nf: "n \<notin> dom G" and an: "n \<noteq> a" 
    and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_sc G T (RIPNew n K P) (RIPPar (RIPVOut a b) (RIPNew n K A))"
proof -
  have both_at: "ri_proc_wf (G(n := Some K)) T (RIPPar (RIPVOut a b) A)"
    by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF both_at]
  have unused_at: "n \<notin> ri_proc_names (RIPVOut a b :: 'd ri_proc)"
    using an unfolding ri_names_vout by simp
  have first_at: "ri_sc G T (RIPNew n K P) (RIPNew n K (RIPPar (RIPVOut a b) A))"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact nf, fact sc_at)
  have second_at: "ri_sc G T (RIPNew n K (RIPPar (RIPVOut a b) A))
      (RIPPar (RIPVOut a b) (RIPNew n K A))"
    by (rule ri_sc_extrusion, fact nf, fact unused_at, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2])
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, fact second_at)
qed

lemma ri_vout_exposure_cong:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pre_at: "ri_sc G T P U"
    and mid_at: "ri_sc G T U (RIPPar (RIPVOut a b) V)"
    and post_at: "ri_sc G T V Q"
  shows "ri_sc G T P (RIPPar (RIPVOut a b) Q)"
proof -
  have both_at: "ri_proc_wf G T (RIPPar (RIPVOut a b) V)"
    by (rule ri_sc_target, fact mid_at)
  have out_at: "ri_proc_wf G T (RIPVOut a b)"
    by (rule ri_completion_wf_par_components[THEN conjunct1], fact both_at)
  have end_at: "ri_sc G T (RIPPar (RIPVOut a b) V) (RIPPar (RIPVOut a b) Q)"
    by (rule ri_sc_par_right, fact out_at, fact post_at)
  show ?thesis by (rule ri_sc.SCTrans, fact pre_at, rule ri_sc.SCTrans, fact mid_at, fact end_at)
qed

lemma ri_lts_vout_exposure_aux:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge_at: "ri_lts k G T P l Q" and eq_at: "l = RIAVOut a b"
  shows "ri_sc G T P (RIPPar (RIPVOut a b) Q)"
  using edge_at eq_at
proof (induction arbitrary: a b rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn then show ?case by simp
next
  case LVOut
  note wf_at = LVOut.hyps(3)[THEN ri_lts_ok_source]
  note sc_at = ri_sc.SCSym[OF ri_sc_par_unit[OF wf_at]]
  show ?case using sc_at LVOut.prems by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  show ?case by (rule ri_vout_exposure_par, rule LPar.IH, fact LPar.prems, fact LPar.hyps(2))
next
  case (LRes G0 T0 n0 k0 K0 P0 l0 P1)
  note avoid_at = LRes.hyps(5)[unfolded LRes.prems ri_action_names.simps]
  have an: "n0 \<noteq> a" using avoid_at by simp
  show ?case by (rule ri_vout_exposure_res, rule LRes.IH, fact LRes.prems,
      fact LRes.hyps(3), fact an, fact LRes.hyps(1), fact LRes.hyps(2))
next
  case LOpen then show ?case by simp
next
  case LCong
  note post_at = LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps]
  show ?case by (rule ri_vout_exposure_cong, fact LCong.hyps(1), rule LCong.IH, fact LCong.prems, fact post_at)
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_lts_vout_exposure:
  assumes edge_at: "ri_lts k G T P (RIAVOut a b) Q"
  shows "ri_sc G T P (RIPPar (RIPVOut a b) Q)"
  by (rule ri_lts_vout_exposure_aux, fact edge_at, rule refl)

lemma ri_vout_exposure_lts:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc_at: "ri_sc G T P (RIPPar (RIPVOut a b) Q)"
  shows "ri_lts k G T P (RIAVOut a b) Q"
proof -
  have both_at: "ri_proc_wf G T (RIPPar (RIPVOut a b) Q)" by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF both_at]
  have out_at: "ri_proc_wf G T (RIPVOut a b)" by (fact parts_at[THEN conjunct1])
  have q_at: "ri_proc_wf G T Q" by (fact parts_at[THEN conjunct2])
  obtain D where chan_at: "G a = Some (RIValueKind D)" and obj_at: "ri_value_adm T b D"
    using out_at by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
  note fin_at = ri_proc_wf_finite[OF q_at]
  have zero_at: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2])
  have form_at: "ri_lts_ok G T (RIPVOut a b) (RIAVOut a b) RIPZero"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact out_at, rule conjI, rule exI[where x=D], rule conjI, fact chan_at, fact obj_at, fact zero_at)
  have leaf_at: "ri_lts k G T (RIPVOut a b) (RIAVOut a b) RIPZero"
    by (rule ri_lts.LVOut, fact chan_at, fact obj_at, fact form_at)
  have mid_at: "ri_lts k G T (RIPPar (RIPVOut a b) Q) (RIAVOut a b) (RIPPar RIPZero Q)"
    by (rule ri_lts_par_intro, fact leaf_at, fact q_at)
  have post_at: "ri_sc G T (RIPPar RIPZero Q) Q"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact zero_at, fact q_at, rule ri_sc_par_unit, fact q_at)
  have form_end: "ri_lts_ok G T P (RIAVOut a b) Q"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule ri_sc_source, fact sc_at, rule conjI, rule exI[where x=D], rule conjI, fact chan_at, fact obj_at, fact q_at)
  have post_typed: "ri_sc (ri_action_nctx G (RIAVOut a b)) (ri_action_vctx G T (RIAVOut a b)) (RIPPar RIPZero Q) Q"
    unfolding ri_action_nctx.simps ri_action_vctx.simps by (fact post_at)
  show ?thesis by (rule ri_lts.LCong, fact sc_at, fact mid_at, fact post_typed, fact form_end)
qed

lemma ri_lts_vout_exposure_iff:
  "ri_lts k G T P (RIAVOut a b) Q \<longleftrightarrow> ri_sc G T P (RIPPar (RIPVOut a b) Q)"
  by (rule iffI, rule ri_lts_vout_exposure, assumption, rule ri_vout_exposure_lts, assumption)


section \<open>Seal Raw Output Inversion\<close>

(* Source theory: RI_Seal_Raw_Output_Inversion (v1.1.0). Original body follows. *)

lemma ri_owner_retained_vout_factor:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "c \<notin> dom G" and sc_at: "ri_sc G T (RIPNew c K B) (RIPPar (RIPVOut a v) Q)"
  shows "\<exists>S. ri_sc (G(c := Some K)) T B (RIPPar (RIPVOut a v) S) \<and>
    ri_sc G T Q (RIPNew c K S)"
proof -
  have bw: "ri_proc_wf (G(c := Some K)) T B"
    by (rule ri_boundary_wf_new_body, rule ri_sc_source, fact sc_at, fact cf)
  have parw: "ri_proc_wf G T (RIPPar (RIPVOut a v) Q)" by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF parw]
  note fin_at = ri_proc_wf_finite[OF parw]
  show ?thesis
  proof (cases "c \<in> ri_proc_names B")
    case True
    have open_at: "ri_owner_extract G T c K (RIPNew c K B) B" by (rule ri_owner_extract.OEHere, fact cf, fact bw)
    from ri_owner_extract_sc_transport[OF sc_at open_at True] obtain D where
      ed: "ri_owner_extract G T c K (RIPPar (RIPVOut a v) Q) D"
      and bd: "ri_sc (G(c := Some K)) T B D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ed] show ?thesis
    proof (rule disjE)
      assume bad_at: "\<exists>S. D = RIPPar S Q \<and> ri_owner_extract G T c K (RIPVOut a v) S"
      from bad_at obtain S where bad: "ri_owner_extract G T c K (RIPVOut a v) S" by (elim exE conjE)
      from ri_owner_extract_vout_impossible bad show ?thesis by (rule notE)
    next
      assume right_at: "\<exists>S. D = RIPPar (RIPVOut a v) S \<and> ri_owner_extract G T c K Q S"
      from right_at obtain S where eq_at: "D = RIPPar (RIPVOut a v) S"
        and ext_s: "ri_owner_extract G T c K Q S" by (elim exE conjE)
      have post_at: "ri_sc G T Q (RIPNew c K S)" by (rule ri_owner_extract_reclose, fact ext_s)
      show ?thesis by (rule exI[where x=S], rule conjI, fact bd[unfolded eq_at], fact post_at)
    qed
  next
    case False
    have small: "ri_proc_wf G T B" by (rule ri_proc_wf_drop_name, fact bw, fact cf, fact False)
    have vac_at: "ri_sc G T (RIPNew c K B) B" by (rule ri_sc_vacuous_new, fact small, fact cf)
    have lower: "ri_sc G T B (RIPPar (RIPVOut a v) Q)"
      by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact vac_at, fact sc_at)
    have big_at: "ri_sc (G(c := Some K)) T B (RIPPar (RIPVOut a v) Q)"
      by (rule ri_sc_weaken, fact lower, rule ri_ctx_update_finite, fact fin_at[THEN conjunct1],
          fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend, fact cf, simp add: ri_ctx_extends_def)
    have post_at: "ri_sc G T Q (RIPNew c K Q)"
      by (rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact parts_at[THEN conjunct2], fact cf)
    show ?thesis by (rule exI[where x=Q], rule conjI, fact big_at, fact post_at)
  qed
qed


lemma ri_seal_raw_nout_inversion:
  assumes nf: "n \<notin> dom G" and st: "ri_lts k G T (RIPNew n K P) (RIANOut a b) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (RIANOut a b) S \<and> ri_sc G T Q (RIPNew n K S)"
proof -
  have sc_at: "ri_sc G T (RIPNew n K P) (RIPPar (RIPNOut a b) Q)" by (rule ri_lts_nout_exposure, fact st)
  from ri_owner_retained_output_factor[OF nf sc_at] obtain S where
    mid_at: "ri_sc (G(n := Some K)) T P (RIPPar (RIPNOut a b) S)"
    and post_at: "ri_sc G T Q (RIPNew n K S)" by (elim exE conjE)
  show ?thesis by (rule exI[where x=S], rule conjI, rule ri_nout_exposure_lts, fact mid_at, fact post_at)
qed

lemma ri_seal_raw_vout_inversion:
  assumes nf: "n \<notin> dom G" and st: "ri_lts k G T (RIPNew n K P) (RIAVOut a v) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (RIAVOut a v) S \<and> ri_sc G T Q (RIPNew n K S)"
proof -
  have sc_at: "ri_sc G T (RIPNew n K P) (RIPPar (RIPVOut a v) Q)" by (rule ri_lts_vout_exposure, fact st)
  from ri_owner_retained_vout_factor[OF nf sc_at] obtain S where
    mid_at: "ri_sc (G(n := Some K)) T P (RIPPar (RIPVOut a v) S)"
    and post_at: "ri_sc G T Q (RIPNew n K S)" by (elim exE conjE)
  show ?thesis by (rule exI[where x=S], rule conjI, rule ri_vout_exposure_lts, fact mid_at, fact post_at)
qed

lemma ri_seal_raw_output_inversion:
  assumes nf: "n \<notin> dom G" and lab: "ri_sem_output_label l"
    and st: "ri_lts k G T (RIPNew n K P) (ri_nb_realize c l) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (ri_nb_realize c l) S \<and> ri_sc G T Q (RIPNew n K S)"
proof (cases l)
  case RISNTau
  with lab show ?thesis by simp
next
  case (RISNVOut u v)
  show ?thesis unfolding RISNVOut ri_nb_realize.simps
    by (rule ri_seal_raw_vout_inversion, fact nf, fact st[unfolded RISNVOut ri_nb_realize.simps])
next
  case (RISNNOut u w)
  show ?thesis unfolding RISNNOut ri_nb_realize.simps
    by (rule ri_seal_raw_nout_inversion, fact nf, fact st[unfolded RISNNOut ri_nb_realize.simps])
next
  case RISNDemand
  with lab show ?thesis by simp
qed


section \<open>Seal Semantic Output\<close>

(* Source theory: RI_Seal_Semantic_Output (v1.1.0). Original body follows. *)

lemma ri_seal_ref_kind_preserved:
  assumes mem: "u \<in> ri_refs G H" and hf: "h \<notin> dom H"
  shows "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
  using mem hf by (cases u) (auto simp: ri_refs_def)

lemma ri_seal_output_ok:
  assumes lab: "ri_sem_output_label l" and ok: "ri_nb_ok G H T l" and hf: "h \<notin> dom H"
  shows "ri_nb_ok G (H(h := Some K)) T l"
proof (cases l)
  case RISNTau
  with lab show ?thesis by simp
next
  case (RISNVOut u v)
  have old: "ri_nb_ok G H T (RISNVOut u v)" by (fact ok[unfolded RISNVOut])
  have mem: "u \<in> ri_refs G H" by (rule ri_nb_vout_mem, fact old)
  have eq_at: "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
    by (rule ri_seal_ref_kind_preserved, fact mem, fact hf)
  show ?thesis unfolding RISNVOut ri_nb_ok.simps eq_at by (fact old[unfolded ri_nb_ok.simps])
next
  case (RISNNOut u w)
  have old: "ri_nb_ok G H T (RISNNOut u w)" by (fact ok[unfolded RISNNOut])
  have um: "u \<in> ri_refs G H" and wm: "w \<in> ri_refs G H"
    by (rule ri_nb_nout_mem(1), fact old, rule ri_nb_nout_mem(2), fact old)
  have eq_at: "ri_ref_kind G (H(h := Some K)) u = ri_ref_kind G H u"
    by (rule ri_seal_ref_kind_preserved, fact um, fact hf)
  have wm_big: "w \<in> ri_refs G (H(h := Some K))" using wm unfolding ri_refs_def ri_scope_dom_update by auto
  show ?thesis unfolding RISNNOut ri_nb_ok.simps eq_at
    by (rule conjI, fact old[unfolded ri_nb_ok.simps, THEN conjunct1], fact wm_big)
next
  case RISNDemand
  with lab show ?thesis by simp
qed

lemma ri_seal_realize_ref_avoids:
  assumes chart: "ri_chart_ok G H c" and mem: "u \<in> ri_refs G H" and fresh_at: "n \<notin> dom (ri_chart_env G H c)"
  shows "n \<noteq> ri_realize_ref c u"
proof
  assume eq_at: "n = ri_realize_ref c u"
  have at: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u" by (rule ri_chart_ref_at, fact chart, fact mem)
  have kind_at: "ri_ref_kind G H u \<noteq> None" by (fact mem[unfolded ri_refs_declared])
  have hit: "ri_realize_ref c u \<in> dom (ri_chart_env G H c)" using at kind_at unfolding dom_def by auto
  from fresh_at hit[unfolded eq_at[symmetric]] show False by (rule notE)
qed

lemma ri_seal_output_avoids:
  fixes G :: "'d::ab_group_add ri_nctx"
  assumes lab: "ri_sem_output_label l" and ok: "ri_nb_ok G H T l"
    and chart: "ri_chart_ok G H c" and nf: "n \<notin> dom (ri_chart_env G H c)"
  shows "n \<notin> ri_action_names (ri_nb_realize c l :: 'd ri_action)"
proof (cases l)
  case RISNTau
  with lab show ?thesis by simp
next
  case (RISNVOut u v)
  have mem: "u \<in> ri_refs G H" by (rule ri_nb_vout_mem, fact ok[unfolded RISNVOut])
  have neq: "n \<noteq> ri_realize_ref c u" by (rule ri_seal_realize_ref_avoids, fact chart, fact mem, fact nf)
  show ?thesis using neq unfolding RISNVOut ri_nb_realize.simps ri_action_names.simps by simp
next
  case (RISNNOut u w)
  have um: "u \<in> ri_refs G H" and wm: "w \<in> ri_refs G H"
    by (rule ri_nb_nout_mem(1), fact ok[unfolded RISNNOut], rule ri_nb_nout_mem(2), fact ok[unfolded RISNNOut])
  have un: "n \<noteq> ri_realize_ref c u" by (rule ri_seal_realize_ref_avoids, fact chart, fact um, fact nf)
  have wn: "n \<noteq> ri_realize_ref c w" by (rule ri_seal_realize_ref_avoids, fact chart, fact wm, fact nf)
  show ?thesis using un wn unfolding RISNNOut ri_nb_realize.simps ri_action_names.simps by simp
next
  case RISNDemand
  with lab show ?thesis by simp
qed

lemma ri_seal_output_raw_forward:
  fixes E :: "'d::{fs,ab_group_add} ri_nctx"
  assumes lab: "ri_sem_output_label l" and nf: "n \<notin> dom E"
    and avoid: "n \<notin> ri_action_names (ri_nb_realize c l :: 'd ri_action)"
    and st: "ri_lts k (E(n := Some K)) T P (ri_nb_realize c l) Q"
  shows "ri_lts k E T (RIPNew n K P) (ri_nb_realize c l) (RIPNew n K Q)"
proof -
  have ctx_n: "ri_action_nctx E (ri_nb_realize c l) = E" by (rule ri_nb_realize_nctx)
  have ctx_big: "ri_action_nctx (E(n := Some K)) (ri_nb_realize c l) = E(n := Some K)" by (rule ri_nb_realize_nctx)
  have ctx_v: "ri_action_vctx E T (ri_nb_realize c l) = T" using lab by (cases l) simp_all
  have ctx_v_big: "ri_action_vctx (E(n := Some K)) T (ri_nb_realize c l) = T" using lab by (cases l) simp_all
  have pw: "ri_proc_wf (E(n := Some K)) T P" by (rule ri_lts_source, fact st)
  have qw: "ri_proc_wf (E(n := Some K)) T Q" by (fact ri_lts_subject[OF st, unfolded ctx_big ctx_v_big])
  note fin_at = ri_proc_wf_finite[OF pw]
  have fg: "finite (dom E)" using fin_at[THEN conjunct1] unfolding ri_scope_dom_update by simp
  have ft: "finite (dom T)" by (fact fin_at[THEN conjunct2])
  have src: "ri_proc_wf E T (RIPNew n K P)" by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact nf, fact pw)
  have tgt: "ri_proc_wf E T (RIPNew n K Q)" by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact nf, fact qw)
  have big_lab: "ri_action_wf (E(n := Some K)) T (ri_nb_realize c l)" by (rule ri_lts_label, fact st)
  have small_lab: "ri_action_wf E T (ri_nb_realize c l)"
    using lab avoid big_lab by (cases l) (auto simp: ri_action_wf.simps ri_action_names.simps ri_nb_realize.simps dom_def)
  have form_at: "ri_lts_ok E T (RIPNew n K P) (ri_nb_realize c l) (RIPNew n K Q)"
    unfolding ri_lts_ok_def ctx_n ctx_v by (rule conjI, fact src, rule conjI, fact small_lab, fact tgt)
  show ?thesis by (rule ri_lts.LRes, fact fg, fact ft, fact nf, fact st, fact avoid, fact form_at)
qed

lemma ri_seal_output_inversion:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and lab: "ri_sem_output_label l"
    and st: "ri_nb_class_step k G H T U l M"
  shows "\<exists>A. ri_nb_class_step k G (H(h := Some K)) T X l A \<and> ri_handle_seal G H T h K A M"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  have ok_big: "ri_nb_ok G (H(h := Some K)) T l" by (rule ri_seal_output_ok, fact lab, fact ok, fact hf)
  have t_small: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact lab)
  have t_big: "ri_nb_target G (H(h := Some K)) T l = T" by (rule ri_sem_output_target, fact lab)
  have ex_at: "\<exists>Q. ri_lts k ?E T (RIPNew (c h) K P) (ri_nb_realize c l) Q \<and> M = ri_config_class G H T c Q"
  proof -
    have mid_at: "\<exists>Q. ri_lts k ?E T (RIPNew (c h) K P) (ri_nb_realize c l) Q \<and> M = ri_config_class G H (ri_nb_target G H T l) c Q"
      by (rule ri_nb_class_step_rep[THEN iffD1], fact small_at, fact ok, fact st[unfolded uu])
    show ?thesis by (fact mid_at[unfolded t_small])
  qed
  from ex_at obtain Q where raw_at: "ri_lts k ?E T (RIPNew (c h) K P) (ri_nb_realize c l) Q"
    and mm: "M = ri_config_class G H T c Q" by (elim exE conjE)
  from ri_seal_raw_output_inversion[OF nf lab raw_at] obtain S where
    child: "ri_lts k (?E(c h := Some K)) T P (ri_nb_realize c l) S"
    and post_at: "ri_sc ?E T Q (RIPNew (c h) K S)" by (elim exE conjE)
  have child_at: "ri_lts k ?J T P (ri_nb_realize c l) S" unfolding env_eq by (fact child)
  let ?A = "ri_config_class G (H(h := Some K)) T c S"
  have step_at: "ri_nb_class_step k G (H(h := Some K)) T X l ?A" unfolding xx
    by (rule ri_nb_class_step_rep[THEN iffD2], fact cp, fact ok_big, rule exI[where x=S], rule conjI, fact child_at, simp only: t_big)
  have cs: "ri_config_rep G (H(h := Some K)) T c S" by (fact ri_nb_endpoint[OF cp ok_big child_at, unfolded t_big])
  have cq: "ri_config_rep G H T c Q" by (fact ri_nb_endpoint[OF small_at ok raw_at, unfolded t_small])
  have orb: "ri_config_orbit G H T c Q c (RIPNew (c h) K S)" by (rule ri_config_orbit_sc, fact cq, fact post_at)
  have eq_at: "ri_config_class G H T c Q = ri_config_class G H T c (RIPNew (c h) K S)"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have seal_at: "ri_handle_seal G H T h K ?A M" unfolding mm eq_at by (rule ri_handle_sealI, fact hf, fact cs)
  show ?thesis by (rule exI[where x="?A"], rule conjI, fact step_at, fact seal_at)
qed

lemma ri_seal_output_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and lab: "ri_sem_output_label l" and ok: "ri_nb_ok G H T l"
    and st: "ri_nb_class_step k G (H(h := Some K)) T X l A"
  shows "\<exists>M. ri_nb_class_step k G H T U l M \<and> ri_handle_seal G H T h K A M"
proof -
  from sx obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)" by (rule ri_handle_seal_rep, fact sx, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have chart: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have small_chart: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact chart)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact chart, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact chart, fact hf)
  have ok_big: "ri_nb_ok G (H(h := Some K)) T l" by (rule ri_seal_output_ok, fact lab, fact ok, fact hf)
  have t_small: "ri_nb_target G H T l = T" by (rule ri_sem_output_target, fact lab)
  have t_big: "ri_nb_target G (H(h := Some K)) T l = T" by (rule ri_sem_output_target, fact lab)
  have ex_at: "\<exists>Q. ri_lts k ?J T P (ri_nb_realize c l) Q \<and> A = ri_config_class G (H(h := Some K)) T c Q"
  proof -
    have mid_at: "\<exists>Q. ri_lts k ?J T P (ri_nb_realize c l) Q \<and> A = ri_config_class G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T l) c Q"
      by (rule ri_nb_class_step_rep[THEN iffD1], fact cp, fact ok_big, fact st[unfolded xx])
    show ?thesis by (fact mid_at[unfolded t_big])
  qed
  from ex_at obtain Q where raw_at: "ri_lts k ?J T P (ri_nb_realize c l) Q"
    and aa: "A = ri_config_class G (H(h := Some K)) T c Q" by (elim exE conjE)
  have avoid: "c h \<notin> ri_action_names (ri_nb_realize c l :: 'd ri_action)"
    by (rule ri_seal_output_avoids, fact lab, fact ok, fact small_chart, fact nf)
  have raw_new: "ri_lts k ?E T (RIPNew (c h) K P) (ri_nb_realize c l) (RIPNew (c h) K Q)"
    by (rule ri_seal_output_raw_forward, fact lab, fact nf, fact avoid, fact raw_at[unfolded env_eq])
  let ?M = "ri_config_class G H T c (RIPNew (c h) K Q)"
  have step_at: "ri_nb_class_step k G H T U l ?M" unfolding uu
    by (rule ri_nb_class_step_rep[THEN iffD2], fact small_at, fact ok, rule exI[where x="RIPNew (c h) K Q"], rule conjI, fact raw_new, simp only: t_small)
  have cq: "ri_config_rep G (H(h := Some K)) T c Q" by (fact ri_nb_endpoint[OF cp ok_big raw_at, unfolded t_big])
  have seal_at: "ri_handle_seal G H T h K A ?M" unfolding aa by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?M"], rule conjI, fact step_at, fact seal_at)
qed


section \<open>NWSS Seal Out Field\<close>

(* Source theory: RI_NWSS_Seal_Out_Field (v1.1.0). Original body follows. *)

text \<open>Transport both actual tau segments around a single visible
output. The sealed handle is not among the observable label references.
No reflection of tau and no NWSS transitivity are assumed.\<close>
lemma ri_seal_weak_output_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and ok: "ri_nb_ok G H T l"
    and weak_at: "ri_sem_weak_out k G (H(h := Some K)) T X l Y"
  shows "\<exists>V. ri_sem_weak_out k G H T U l V \<and> ri_handle_seal G H T h K Y V"
proof -
  from weak_at obtain A B where lab: "ri_sem_output_label l"
    and pre_at: "ri_sem_tau_star k G (H(h := Some K)) T X A"
    and st: "ri_nb_class_step k G (H(h := Some K)) T A l B"
    and post_at: "ri_sem_tau_star k G (H(h := Some K)) T B Y"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  from ri_seal_tau_star_forward[OF sx pre_at] obtain C where
    pre_new: "ri_sem_tau_star k G H T U C" and sa: "ri_handle_seal G H T h K A C" by (elim exE conjE)
  from ri_seal_output_forward[OF sa lab ok st] obtain D where
    st_new: "ri_nb_class_step k G H T C l D" and sb: "ri_handle_seal G H T h K B D" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sb post_at] obtain V where
    post_new: "ri_sem_tau_star k G H T D V" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
  have weak_new: "ri_sem_weak_out k G H T U l V" unfolding ri_sem_weak_out_def
    by (rule conjI, fact lab, rule exI[where x=C], rule exI[where x=D], rule conjI, fact pre_new, rule conjI, fact st_new, fact post_new)
  show ?thesis by (rule exI[where x=V], rule conjI, fact weak_new, fact sy)
qed

lemma ri_nwss_seal_out_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V"
  unfolding ri_nwss_out_at_def
proof (intro allI impI)
  fix l M
  assume lab: "ri_sem_output_label l" and st: "ri_nb_class_step k G H T U l M"
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  from ri_seal_output_inversion[OF sx lab st] obtain A where
    child: "ri_nb_class_step k G (H(h := Some K)) T X l A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_nwss_out_match[OF family_at rel_at lab child] obtain B where
    weak_at: "ri_sem_weak_out k G (H(h := Some K)) T Y l B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_weak_output_forward[OF sy ok weak_at] obtain N where
    weak_new: "ri_sem_weak_out k G H T V l N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "ri_nwss_seal_image R G H T M N" by (rule ri_nwss_seal_imageI, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_weak_out k G H T V l B \<and> ri_nwss_seal_image R G H T M B"
    by (rule exI[where x=N], rule conjI, fact weak_new, fact pair_new)
qed

lemma ri_nwss_seal_image_out:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_out_at k R G H T U V" by (rule ri_nwss_obligations_parts(4), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_out_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_out_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_out_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_three_fields:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_out, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_bout_world, fact family_at, fact pair_at)

end
