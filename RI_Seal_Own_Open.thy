theory RI_Seal_Own_Open
  imports RI_NWSS_Promotion_Closure
begin

text \<open>FV157 B.133--B.136, forward actual-path law. The old
restriction is consumed at LOpen. No new restriction is placed on the
suffix. Inversion of an arbitrary outer transition is a separate task.\<close>
lemma ri_seal_red_star_new:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and nf: "n \<notin> dom G"
    and run_at: "ri_red_star k (G(n := Some K)) T P Q"
  shows "ri_red_star k G T (RIPNew n K P) (RIPNew n K Q)"
  using run_at
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step A B)
  have edge_at: "ri_red k G T (RIPNew n K A) (RIPNew n K B)"
    by (rule ri_red.ActNew, fact fg, fact ft, fact nf, fact step.hyps(2))
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, fact step.IH, fact edge_at)
qed

lemma ri_seal_raw_own_open:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G (H(h := Some K)) T c P"
    and hf: "h \<notin> dom H" and ref_at: "u \<in> ri_refs G H"
    and edge_at: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIANOut (ri_realize_ref c u) (c h)) Q"
  shows "ri_lts k (ri_chart_env G H c) T (RIPNew (c h) K P) (RIABOut (ri_realize_ref c u) (c h) K) Q"
proof -
  let ?E = "ri_chart_env G H c"
  have cp_small: "ri_config_rep G H T c (RIPNew (c h) K P)"
    by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ?E(c h := Some K)"
    by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have im_at: "ri_realize_ref c u \<in> ri_realize_ref c ` ri_refs G H" by (rule imageI, fact ref_at)
  have mem_at: "ri_realize_ref c u \<in> dom ?E" by (fact im_at[unfolded ri_chart_ref_image])
  have neq_at: "ri_realize_ref c u \<noteq> c h" using mem_at nf by auto
  have lab_at: "ri_action_wf (ri_chart_env G (H(h := Some K)) c) T (RIANOut (ri_realize_ref c u) (c h))"
    by (rule ri_lts_label, fact edge_at)
  have chan_big: "(?E(c h := Some K)) (ri_realize_ref c u) = Some RINameKind"
    by (fact lab_at[unfolded ri_action_wf.simps env_eq, THEN conjunct1])
  have chan_at: "?E (ri_realize_ref c u) = Some RINameKind" using chan_big neq_at by simp
  have tgt_mid: "ri_proc_wf (ri_action_nctx (ri_chart_env G (H(h := Some K)) c) (RIANOut (ri_realize_ref c u) (c h)))
    (ri_action_vctx (ri_chart_env G (H(h := Some K)) c) T (RIANOut (ri_realize_ref c u) (c h))) Q"
    by (rule ri_lts_subject, fact edge_at)
  have tgt_at: "ri_proc_wf (?E(c h := Some K)) T Q"
    by (fact tgt_mid[unfolded ri_action_nctx.simps ri_action_vctx.simps env_eq])
  have form_at: "ri_lts_ok ?E T (RIPNew (c h) K P) (RIABOut (ri_realize_ref c u) (c h) K) Q"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule ri_config_rep_proc, fact cp_small, rule conjI, rule conjI, fact chan_at, fact nf, fact tgt_at)
  show ?thesis by (rule ri_lts.LOpen, fact nf, fact neq_at, fact edge_at[unfolded env_eq], fact form_at)
qed

lemma ri_seal_handle_recoordinate:
  fixes G :: "'d::fs ri_nctx"
  assumes hf: "h \<notin> dom H" and af: "a \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
  shows "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a)
    (ri_config_class G (H(h := Some K)) T c P)
    (ri_config_class G (H(a := Some K)) T (c(a := c h)) P)"
proof -
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have small_at: "ri_chart_ok G H c" by (rule ri_chart_handle_shrink, fact ok_at)
  have nf: "c h \<notin> dom (ri_chart_env G H c)" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have new_ok: "ri_chart_ok G (H(a := Some K)) (c(a := c h))"
    by (rule ri_chart_handle_single, fact small_at, fact af, fact nf)
  have same_at: "c(h := c h) = c" by (rule ext) simp
  have cp_at: "ri_config_rep G (H(h := Some K)) T (c(h := c h)) P" unfolding same_at by (fact cp)
  have alpha_at: "ri_handle_res_alpha G H T K h (ri_config_class G (H(h := Some K)) T (c(h := c h)) P)
    a (ri_config_class G (H(a := Some K)) T (c(a := c h)) P)"
    by (rule ri_handle_res_rename_rep[where c=c and a=h and b=a and m="c h" and Q=P], fact hf, fact af, fact cp_at, fact new_ok)
  show ?thesis by (rule ri_handle_res_alpha_parts(3), fact alpha_at[unfolded same_at])
qed

end
