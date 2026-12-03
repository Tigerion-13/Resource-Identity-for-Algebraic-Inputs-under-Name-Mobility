theory RI_NWSS_Seal_Own_Matching
  imports RI_Seal_Weak_Own_Open
begin

text \<open>Own-owner matching after the inner Out has been selected.
The resulting related pair is in the base family itself, at the opened
world. This is the forward consumer of B.130, not the arbitrary outer
LTS inversion theorem.\<close>
lemma ri_nwss_seal_own_match:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R"
    and rel_at: "R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom H"
    and edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
    and move_a: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) A A'"
  shows "\<exists>B'. ri_weak_bout_at k G H T V u K a B' \<and> R G (H(a := Some K)) T A' B'"
proof -
  have lab_at: "ri_sem_output_label (RISNNOut u (RIHandle h))" by simp
  have ex_at: "\<exists>B. ri_sem_weak_out k G (H(h := Some K)) T Y (RISNNOut u (RIHandle h)) B \<and> R G (H(h := Some K)) T A B"
    by (rule ri_nwss_out_match, fact family_at, fact rel_at, fact lab_at, fact edge_at)
  from ex_at obtain B where weak_at: "ri_sem_weak_out k G (H(h := Some K)) T Y (RISNNOut u (RIHandle h)) B"
    and rel_end: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u K a B'"
    and move_b: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) B B'"
    using ri_seal_weak_own_open[OF seal_y ref_at af weak_at] by (elim exE conjE)
  have obs_at: "ri_nwss_obligations k R G (H(h := Some K)) T A B"
    by (rule ri_nwss_parts(4), fact family_at, fact rel_end)
  have field_at: "ri_nwss_world_at R G (H(h := Some K)) T A B" by (rule ri_nwss_obligations_parts(9), fact obs_at)
  have rel_new: "R G (H(a := Some K)) T A' B'" using field_at move_a move_b unfolding ri_nwss_world_at_def by blast
  show ?thesis by (rule exI[where x=B'], rule conjI, fact weak_new, fact rel_new)
qed

lemma ri_seal_strong_own_open:
  fixes G :: "'d::fs ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom H"
    and edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
  shows "\<exists>A'. ri_bout_class_step k G H T U u K a A' \<and>
    ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) A A'"
proof -
  from sealed obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?l = "RISNNOut u (RIHandle h)"
  have ok_at: "ri_nb_ok G (H(h := Some K)) T ?l" by (fact edge_at[unfolded ri_nb_class_step_def, THEN conjunct1])
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sealed, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have ex_at: "\<exists>Q. ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c ?l) Q \<and>
    A = ri_config_class G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c Q"
    by (rule ri_nb_class_step_rep[THEN iffD1], fact cp, fact ok_at, fact edge_at[unfolded xx])
  from ex_at obtain Q where edge_raw: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (ri_nb_realize c ?l) Q"
    and aa_raw: "A = ri_config_class G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c Q" by (elim conjE exE)
  have aa: "A = ri_config_class G (H(h := Some K)) T c Q" by (fact aa_raw[unfolded ri_nb_target.simps])
  have cq_mid: "ri_config_rep G (H(h := Some K)) (ri_nb_target G (H(h := Some K)) T ?l) c Q"
    by (rule ri_nb_endpoint, fact cp, fact ok_at, fact edge_raw)
  have cq: "ri_config_rep G (H(h := Some K)) T c Q" by (fact cq_mid[unfolded ri_nb_target.simps])
  have edge_new: "ri_lts k (ri_chart_env G H c) T (RIPNew (c h) K P) (RIABOut (ri_realize_ref c u) (c h) K) Q"
    by (rule ri_seal_raw_own_open, fact cp, fact hf, fact ref_at, fact edge_raw[unfolded ri_nb_realize.simps ri_realize_ref.simps])
  let ?A = "ri_config_class G (H(a := Some K)) T (c(a := c h)) Q"
  have step_new: "ri_bout_class_step k G H T U u K a ?A" unfolding uu
    by (rule ri_bout_class_step_rep[THEN iffD2], fact small_at, fact ref_at, fact af,
        rule exI[where x="c h"], rule exI[where x=Q], rule conjI, fact edge_new, rule refl)
  have move_at: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) A ?A"
    unfolding aa by (rule ri_seal_handle_recoordinate, fact hf, fact af, fact cq)
  show ?thesis by (rule exI[where x="?A"], rule conjI, fact step_new, fact move_at)
qed

lemma ri_nwss_seal_own_selected_pair:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and seal_x: "ri_handle_seal G H T h K X U" and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom H"
    and edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
  shows "\<exists>A' B'. ri_bout_class_step k G H T U u K a A' \<and>
    ri_weak_bout_at k G H T V u K a B' \<and> R G (H(a := Some K)) T A' B'"
proof -
  obtain A' where step_new: "ri_bout_class_step k G H T U u K a A'"
    and move_a: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) A A'"
    using ri_seal_strong_own_open[OF seal_x ref_at af edge_at] by (elim exE conjE)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u K a B'" and rel_new: "R G (H(a := Some K)) T A' B'"
    using ri_nwss_seal_own_match[OF family_at rel_at seal_y ref_at af edge_at move_a] by (elim exE conjE)
  show ?thesis by (rule exI[where x=A'], rule exI[where x=B'], rule conjI, fact step_new, rule conjI, fact weak_new, fact rel_new)
qed

text \<open>The actual selected outer residual may be supplied by a later
inversion theorem. Here its opening is prescribed and the world-action
certificate identifies it with the selected inner derivative. The
chosen defender residual is constructed, not assumed.\<close>
lemma ri_nwss_seal_own_res_match:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom H"
    and edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
    and move_a: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) A A'"
  shows "\<exists>D B'. ri_weak_bout_res k G H T V u K D \<and>
    ri_handle_res_open G H T K D a B' \<and> R G (H(a := Some K)) T A' B'"
proof -
  obtain B' where weak_at: "ri_weak_bout_at k G H T V u K a B'" and rel_end: "R G (H(a := Some K)) T A' B'"
    using ri_nwss_seal_own_match[OF family_at rel_at seal_y ref_at af edge_at move_a] by (elim exE conjE)
  let ?D = "ri_handle_res_class G H T K a B'"
  have bc: "B' \<in> ri_config_carrier G (H(a := Some K)) T"
    by (rule ri_weak_bout_at_parts(2), fact weak_at)
  have res_at: "ri_weak_bout_res k G H T V u K ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=a], rule exI[where x=B'], rule conjI, fact weak_at, rule refl)
  have open_at: "ri_handle_res_open G H T K ?D a B'" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact af, fact bc)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=B'], rule conjI, fact res_at, rule conjI, fact open_at, fact rel_end)
qed

end
