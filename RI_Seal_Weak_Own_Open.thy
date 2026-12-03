theory RI_Seal_Weak_Own_Open
  imports RI_Seal_Own_Open
begin

lemma ri_seal_weak_own_open:
  fixes G :: "'d::fs ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom H"
    and weak_at: "ri_sem_weak_out k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) Y"
  shows "\<exists>V. ri_weak_bout_at k G H T U u K a V \<and>
    ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) Y V"
proof -
  from sealed obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  let ?l = "RISNNOut u (RIHandle h)"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sealed, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)"
    by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have env_new: "ri_chart_env G (H(a := Some K)) (c(a := c h)) = ?E(c h := Some K)"
    by (rule ri_chart_handle_single_env, rule ri_chart_handle_shrink, fact ok_at, fact af, fact nf)
  have env_same: "ri_chart_env G (H(a := Some K)) (c(a := c h)) = ?J" by (rule trans, fact env_new, fact env_eq[symmetric])
  from weak_at obtain A0 B0 where mid: "ri_nb_class_step k G (H(h := Some K)) T A0 ?l B0"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  have label_ok: "ri_nb_ok G (H(h := Some K)) T ?l" by (fact mid[unfolded ri_nb_class_step_def, THEN conjunct1])
  have label_at: "ri_sem_output_label ?l" by simp
  have ex_at: "\<exists>A B Q. ri_red_star k ?J T P A \<and>
    ri_lts k ?J T A (ri_nb_realize c ?l) B \<and> ri_red_star k ?J T B Q \<and>
    Y = ri_config_class G (H(h := Some K)) T c Q"
    by (rule ri_sem_weak_out_rep[THEN iffD1], fact cp, fact label_at, fact label_ok, fact weak_at[unfolded xx])
  from ex_at obtain A B Q where pre_at: "ri_red_star k ?J T P A"
    and edge_at: "ri_lts k ?J T A (ri_nb_realize c ?l) B"
    and post_at: "ri_red_star k ?J T B Q"
    and yy: "Y = ri_config_class G (H(h := Some K)) T c Q" by (elim conjE exE)
  have ca: "ri_config_rep G (H(h := Some K)) T c A" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact cp, fact pre_at)
  have cb_mid: "ri_config_rep G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c B"
    by (rule ri_nb_endpoint, fact ca, fact label_ok, fact edge_at)
  have cb: "ri_config_rep G (H(h := Some K)) T c B" by (fact cb_mid[unfolded ri_nb_target.simps])
  have cq: "ri_config_rep G (H(h := Some K)) T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cb, rule conjI, rule ri_config_rep_chart, fact cb,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact cb, fact post_at)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact small_at)
  have pre_new: "ri_red_star k ?E T (RIPNew (c h) K P) (RIPNew (c h) K A)"
    by (rule ri_seal_red_star_new, rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at,
        rule ri_world_finite_parts(2), fact world_at, rule ri_world_finite_parts(3), fact world_at,
        fact nf, fact pre_at[unfolded env_eq])
  have edge_new: "ri_lts k ?E T (RIPNew (c h) K A) (RIABOut (ri_realize_ref c u) (c h) K) B"
    by (rule ri_seal_raw_own_open, fact ca, fact hf, fact ref_at, fact edge_at[unfolded ri_nb_realize.simps ri_realize_ref.simps])
  let ?V = "ri_config_class G (H(a := Some K)) T (c(a := c h)) Q"
  have weak_new: "ri_weak_bout_at k G H T U u K a ?V" unfolding uu
    by (rule ri_weak_bout_at_rep[THEN iffD2], fact small_at, fact ref_at, fact af,
        rule exI[where x="RIPNew (c h) K A"], rule exI[where x="c h"], rule exI[where x=B], rule exI[where x=Q],
        rule conjI, fact pre_new, rule conjI, fact edge_new, rule conjI, fact post_at[unfolded env_same[symmetric]], rule refl)
  have move_at: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) Y ?V"
    unfolding yy by (rule ri_seal_handle_recoordinate, fact hf, fact af, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact weak_new, fact move_at)
qed

end
