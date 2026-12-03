theory RI_Seal_Semantic_Output
  imports RI_Seal_Raw_Output_Inversion
begin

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
  fixes G :: "'d ri_nctx"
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
  fixes E :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
