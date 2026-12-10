theory RI_NWSS_Seal_Foreign_Residual
  imports RI_NWSS_Promotion_Closure
begin

section \<open>Seal Own Open\<close>

(* Source theory: RI_Seal_Own_Open (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Seal Weak Own Open\<close>

(* Source theory: RI_Seal_Weak_Own_Open (v1.1.0). Original body follows. *)

lemma ri_seal_weak_own_open:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>NWSS Seal Own Matching\<close>

(* Source theory: RI_NWSS_Seal_Own_Matching (v1.1.0). Original body follows. *)

text \<open>Own-owner matching after the inner Out has been selected.
The resulting related pair is in the base family itself, at the opened
world. This is the forward consumer of B.130, not the arbitrary outer
LTS inversion theorem.\<close>
lemma ri_nwss_seal_own_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Seal Tau Forward\<close>

(* Source theory: RI_Seal_Tau_Forward (v1.1.0). Original body follows. *)

text \<open>Forward Seal transport of an actual internal path. This is not
reflection: an arbitrary transition from a sealed configuration still
requires the original owner-aware inversion theorem.\<close>
lemma ri_seal_tau_star_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and run_at: "ri_sem_tau_star k G (H(h := Some K)) T X Y"
  shows "\<exists>V. ri_sem_tau_star k G H T U V \<and> ri_handle_seal G H T h K Y V"
proof -
  from sealed obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sealed, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have ex_at: "\<exists>Q. ri_red_star k ?J T P Q \<and> Y = ri_config_class G (H(h := Some K)) T c Q"
    by (rule ri_sem_tau_star_rep[THEN iffD1], fact cp, fact run_at[unfolded xx])
  from ex_at obtain Q where path_at: "ri_red_star k ?J T P Q"
    and yy: "Y = ri_config_class G (H(h := Some K)) T c Q" by (elim exE conjE)
  have cq: "ri_config_rep G (H(h := Some K)) T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact cp, fact path_at)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact small_at)
  have raw_new: "ri_red_star k ?E T (RIPNew (c h) K P) (RIPNew (c h) K Q)"
    by (rule ri_seal_red_star_new, rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at,
        rule ri_world_finite_parts(2), fact world_at, rule ri_world_finite_parts(3), fact world_at,
        fact nf, fact path_at[unfolded env_eq])
  let ?V = "ri_config_class G H T c (RIPNew (c h) K Q)"
  have run_new: "ri_sem_tau_star k G H T U ?V" unfolding uu
    by (rule ri_sem_tau_star_raw_reverse, fact small_at, fact raw_new)
  have seal_new: "ri_handle_seal G H T h K Y ?V" unfolding yy
    by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact run_new, fact seal_new)
qed

lemma ri_seal_tau_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and edge_at: "ri_sem_tau k G (H(h := Some K)) T X Y"
  shows "\<exists>V. ri_sem_tau k G H T U V \<and> ri_handle_seal G H T h K Y V"
proof -
  from sealed obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sealed, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)" by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have ex_at: "\<exists>Q. ri_red k ?J T P Q \<and> Y = ri_config_class G (H(h := Some K)) T c Q"
    by (rule ri_sem_tau_rep[THEN iffD1], fact cp, fact edge_at[unfolded xx])
  from ex_at obtain Q where raw_at: "ri_red k ?J T P Q" and yy: "Y = ri_config_class G (H(h := Some K)) T c Q"
    by (elim exE conjE)
  have cq: "ri_config_rep G (H(h := Some K)) T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp, rule ri_red_subject, fact raw_at)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact small_at)
  have raw_new: "ri_red k ?E T (RIPNew (c h) K P) (RIPNew (c h) K Q)"
    by (rule ri_red.ActNew, rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at,
        rule ri_world_finite_parts(2), fact world_at, rule ri_world_finite_parts(3), fact world_at,
        fact nf, fact raw_at[unfolded env_eq])
  let ?V = "ri_config_class G H T c (RIPNew (c h) K Q)"
  have edge_new: "ri_sem_tau k G H T U ?V" unfolding uu
    by (rule ri_sem_tau_rep[THEN iffD2], fact small_at, rule exI[where x="RIPNew (c h) K Q"], rule conjI, fact raw_new, rule refl)
  have seal_new: "ri_handle_seal G H T h K Y ?V" unfolding yy by (rule ri_handle_sealI, fact hf, fact cq)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact edge_new, fact seal_new)
qed


section \<open>Seal Foreign Open\<close>

(* Source theory: RI_Seal_Foreign_Open (v1.1.0). Original body follows. *)

text \<open>FV157 B.131: the old restriction survives a selected foreign
bound output. The actual fresh object is distinct from the old owner
by action typing. This does not invert an arbitrary outer derivation.\<close>
lemma ri_seal_raw_foreign_open:
  assumes fg: "finite (dom E)" and ft: "finite (dom T)"
    and nf: "n \<notin> dom E" and subj: "a \<in> dom E"
    and edge_at: "ri_lts k (E(n := Some K)) T P (RIABOut a m L) Q"
  shows "ri_lts k E T (RIPNew n K P) (RIABOut a m L) (RIPNew n K Q)"
proof -
  have lab: "ri_action_wf (E(n := Some K)) T (RIABOut a m L)"
    by (rule ri_lts_label, fact edge_at)
  have mf_big: "m \<notin> dom (E(n := Some K))"
    by (fact lab[unfolded ri_action_wf.simps, THEN conjunct2])
  have mf: "m \<notin> dom E" and mn: "m \<noteq> n"
    using mf_big unfolding ri_scope_dom_update by auto+
  have an: "a \<noteq> n" using subj nf by auto
  have chan_big: "(E(n := Some K)) a = Some RINameKind"
    by (fact lab[unfolded ri_action_wf.simps, THEN conjunct1])
  have chan: "E a = Some RINameKind" using chan_big an by simp
  have avoid: "n \<notin> ri_action_names (RIABOut a m L)" using an mn by auto
  have src: "ri_proc_wf (E(n := Some K)) T P" by (rule ri_lts_source, fact edge_at)
  have src_new: "ri_proc_wf E T (RIPNew n K P)"
    by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact nf, fact src)
  have tgt_mid: "ri_proc_wf (ri_action_nctx (E(n := Some K)) (RIABOut a m L))
    (ri_action_vctx (E(n := Some K)) T (RIABOut a m L)) Q"
    by (rule ri_lts_subject, fact edge_at)
  have comm_at: "(E(m := Some L))(n := Some K) = (E(n := Some K))(m := Some L)"
    by (rule ri_prom_distinct_updates, fact mn)
  have tgt: "ri_proc_wf ((E(m := Some L))(n := Some K)) T Q"
    unfolding comm_at by (fact tgt_mid[unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have fin_m: "finite (dom (E(m := Some L)))" unfolding ri_scope_dom_update using fg by simp
  have fresh_n: "n \<notin> dom (E(m := Some L))" unfolding ri_scope_dom_update using nf mn by auto
  have tgt_new: "ri_proc_wf (E(m := Some L)) T (RIPNew n K Q)"
    by (rule ri_proc_wf.WFNew, fact fin_m, fact ft, fact fresh_n, fact tgt)
  have form_at: "ri_lts_ok E T (RIPNew n K P) (RIABOut a m L) (RIPNew n K Q)"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact src_new, rule conjI, rule conjI, fact chan, fact mf, fact tgt_new)
  show ?thesis by (rule ri_lts.LRes, fact fg, fact ft, fact nf, fact edge_at, fact avoid, fact form_at)
qed

lemma ri_seal_strong_foreign_open:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L a Y"
  shows "\<exists>V. ri_bout_class_step k G H T U u L a V \<and>
    ri_handle_seal G (H(a := Some L)) T h K Y V"
proof -
  from sealed obtain c P where hf: "h \<notin> dom H"
    and cp: "ri_config_rep G (H(h := Some K)) T c P"
    and xx: "X = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  let ?E = "ri_chart_env G H c"
  let ?J = "ri_chart_env G (H(h := Some K)) c"
  have af0: "a \<notin> dom H" and ah: "a \<noteq> h" using af unfolding ri_scope_dom_update by auto+
  have hf2: "h \<notin> dom (H(a := Some L))" using hf ah unfolding ri_scope_dom_update by auto
  have comm_at: "(H(a := Some L))(h := Some K) = (H(h := Some K))(a := Some L)"
    by (rule ri_prom_distinct_updates, fact ah)
  have ref_big: "u \<in> ri_refs G (H(h := Some K))"
    using ref_at unfolding ri_refs_def ri_scope_dom_update by auto
  have uu: "U = ri_config_class G H T c (RIPNew (c h) K P)"
    by (rule ri_handle_seal_rep, fact sealed, fact cp, fact xx)
  have small_at: "ri_config_rep G H T c (RIPNew (c h) K P)"
    by (rule ri_config_seal_rep, fact cp, fact hf)
  have ok_at: "ri_chart_ok G (H(h := Some K)) c" by (rule ri_config_rep_chart, fact cp)
  have nf: "c h \<notin> dom ?E" by (rule ri_chart_handle_shrink_fresh, fact ok_at, fact hf)
  have env_eq: "?J = ?E(c h := Some K)" by (rule ri_chart_handle_shrink_env, fact ok_at, fact hf)
  have im_at: "ri_realize_ref c u \<in> ri_realize_ref c ` ri_refs G H" by (rule imageI, fact ref_at)
  have mem_at: "ri_realize_ref c u \<in> dom ?E" by (fact im_at[unfolded ri_chart_ref_image])
  have ex_at: "\<exists>m Q. ri_lts k ?J T P (RIABOut (ri_realize_ref c u) m L) Q \<and>
    Y = ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q"
    by (rule ri_bout_class_step_rep[THEN iffD1], fact cp, fact ref_big, fact af, fact edge_at[unfolded xx])
  from ex_at obtain m Q where raw_at: "ri_lts k ?J T P (RIABOut (ri_realize_ref c u) m L) Q"
    and yy: "Y = ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q"
    by (elim exE conjE)
  have cq: "ri_config_rep G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q"
    by (rule ri_bout_endpoint, fact cp, fact af, fact raw_at)
  have cq2: "ri_config_rep G ((H(a := Some L))(h := Some K)) T (c(a := m)) Q"
    unfolding comm_at by (fact cq)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact small_at)
  have fg: "finite (dom ?E)" by (rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world_at,
    rule ri_world_finite_parts(2), fact world_at)
  have ft: "finite (dom T)" by (rule ri_world_finite_parts(3), fact world_at)
  have raw_new: "ri_lts k ?E T (RIPNew (c h) K P) (RIABOut (ri_realize_ref c u) m L) (RIPNew (c h) K Q)"
    by (rule ri_seal_raw_foreign_open, fact fg, fact ft, fact nf, fact mem_at, fact raw_at[unfolded env_eq])
  let ?V = "ri_config_class G (H(a := Some L)) T (c(a := m)) (RIPNew (c h) K Q)"
  have step_new: "ri_bout_class_step k G H T U u L a ?V" unfolding uu
    by (rule ri_bout_class_step_rep[THEN iffD2], fact small_at, fact ref_at, fact af0,
      rule exI[where x=m], rule exI[where x="RIPNew (c h) K Q"], rule conjI, fact raw_new, rule refl)
  have coord: "(c(a := m)) h = c h" using ah by simp
  have seal_mid: "ri_handle_seal G (H(a := Some L)) T h K
      (ri_config_class G ((H(a := Some L))(h := Some K)) T (c(a := m)) Q)
      (ri_config_class G (H(a := Some L)) T (c(a := m)) (RIPNew ((c(a := m)) h) K Q))"
    by (rule ri_handle_sealI, fact hf2, fact cq2)
  have seal_new: "ri_handle_seal G (H(a := Some L)) T h K Y ?V"
    unfolding yy by (fact seal_mid[unfolded comm_at coord])
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact step_new, fact seal_new)
qed


section \<open>Seal Weak Foreign Open\<close>

(* Source theory: RI_Seal_Weak_Foreign_Open (v1.1.0). Original body follows. *)

text \<open>The connected prefix, selected middle step and suffix are
transported with the old handle retained. The suffix has the new
handle declared as well. No own-owner Open is used here.\<close>
lemma ri_seal_weak_foreign_open:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sealed: "ri_handle_seal G H T h K X U"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and weak_at: "ri_weak_bout_at k G (H(h := Some K)) T X u L a Y"
  shows "\<exists>V. ri_weak_bout_at k G H T U u L a V \<and>
    ri_handle_seal G (H(a := Some L)) T h K Y V"
proof -
  from weak_at obtain A B where pre_at: "ri_sem_tau_star k G (H(h := Some K)) T X A"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T A u L a B"
    and post_at: "ri_sem_tau_star k G ((H(h := Some K))(a := Some L)) T B Y"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  have ah: "a \<noteq> h" using af unfolding ri_scope_dom_update by auto
  have comm_at: "(H(a := Some L))(h := Some K) = (H(h := Some K))(a := Some L)"
    by (rule ri_prom_distinct_updates, fact ah)
  obtain A' where pre_new: "ri_sem_tau_star k G H T U A'"
    and seal_a: "ri_handle_seal G H T h K A A'"
    using ri_seal_tau_star_forward[OF sealed pre_at] by (elim exE conjE)
  obtain B' where edge_new: "ri_bout_class_step k G H T A' u L a B'"
    and seal_b: "ri_handle_seal G (H(a := Some L)) T h K B B'"
    using ri_seal_strong_foreign_open[OF seal_a ref_at af edge_at] by (elim exE conjE)
  have post_mid: "ri_sem_tau_star k G ((H(a := Some L))(h := Some K)) T B Y"
    unfolding comm_at by (fact post_at)
  obtain V where post_new: "ri_sem_tau_star k G (H(a := Some L)) T B' V"
    and seal_end: "ri_handle_seal G (H(a := Some L)) T h K Y V"
    using ri_seal_tau_star_forward[OF seal_b post_mid] by (elim exE conjE)
  have weak_new: "ri_weak_bout_at k G H T U u L a V" unfolding ri_weak_bout_at_def
    by (rule exI[where x=A'], rule exI[where x=B'], rule conjI, fact pre_new, rule conjI, fact edge_new, fact post_new)
  show ?thesis by (rule exI[where x=V], rule conjI, fact weak_new, fact seal_end)
qed


section \<open>NWSS Seal Foreign Matching\<close>

(* Source theory: RI_NWSS_Seal_Foreign_Matching (v1.1.0). Original body follows. *)

text \<open>One-Seal image candidate, not yet a bisimulation. In the
foreign branch the inner matched pair is related at the world containing
both handles; the old handle alone is then sealed.\<close>
definition ri_nwss_seal_image :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
  "ri_nwss_seal_image R G H T U V \<longleftrightarrow> R G H T U V \<or>
    (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)"

lemma ri_nwss_seal_imageI:
  assumes rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_seal_image R G H T U V"
  unfolding ri_nwss_seal_image_def
  by (rule disjI2, rule exI[where x=h], rule exI[where x=K], rule exI[where x=X], rule exI[where x=Y],
    rule conjI, fact rel_at, rule conjI, fact sx, fact sy)

lemma ri_nwss_seal_image_carriers:
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "U \<in> ri_config_carrier G H T \<and> V \<in> ri_config_carrier G H T"
  using pair_at unfolding ri_nwss_seal_image_def
  by (blast intro: ri_nwss_parts(1,2)[OF family_at] ri_handle_seal_target)

lemma ri_nwss_seal_image_sym:
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_seal_image R G H T V U"
  using pair_at unfolding ri_nwss_seal_image_def
  by (blast intro: ri_nwss_parts(3)[OF family_at])

lemma ri_nwss_seal_foreign_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L a A"
    and seal_a: "ri_handle_seal G (H(a := Some L)) T h K A A'"
  shows "\<exists>B'. ri_weak_bout_at k G H T V u L a B' \<and>
    ri_nwss_seal_image R G (H(a := Some L)) T A' B'"
proof -
  let ?J = "H(h := Some K)"
  let ?C = "ri_handle_res_class G ?J T L a A"
  have ac: "A \<in> ri_config_carrier G (?J(a := Some L)) T" by (rule ri_bout_class_target, fact edge_at)
  have carr_at: "?C \<in> ri_handle_res_carrier G ?J T L"
    by (rule ri_handle_res_carrier_intro, fact af, fact ac)
  have res_at: "ri_bout_res_step k G ?J T X u L ?C" unfolding ri_bout_res_step_def
    by (rule exI[where x=a], rule exI[where x=A], rule conjI, fact edge_at, rule refl)
  have open_a: "ri_handle_res_open G ?J T L ?C a A" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact af, fact ac)
  have ex_at: "\<exists>D M B. ri_weak_bout_res k G ?J T Y u L D \<and>
    ri_handle_res_open G ?J T L ?C a M \<and> ri_handle_res_open G ?J T L D a B \<and>
    R G (?J(a := Some L)) T M B"
    by (rule ri_nwss_bout_match, fact family_at, fact rel_at, fact res_at, fact af)
  from ex_at obtain D M B where weak_at: "ri_weak_bout_res k G ?J T Y u L D"
    and open_m: "ri_handle_res_open G ?J T L ?C a M"
    and open_b: "ri_handle_res_open G ?J T L D a B"
    and rel_end: "R G (?J(a := Some L)) T M B" by (elim exE conjE)
  have alpha_m: "ri_handle_res_alpha G ?J T L a A a M" by (fact open_m[unfolded ri_handle_res_open_rep])
  have alpha_a: "ri_handle_res_alpha G ?J T L a A a A" by (fact open_a[unfolded ri_handle_res_open_rep])
  have eq_at: "M = A" by (rule ri_handle_res_alpha_unique, fact alpha_m, fact alpha_a)
  have dc: "D \<in> ri_handle_res_carrier G ?J T L" by (rule ri_weak_bout_res_target, fact weak_at)
  have weak_b: "ri_weak_bout_at k G ?J T Y u L a B"
    by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact dc, fact open_b, fact weak_at)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u L a B'"
    and seal_b: "ri_handle_seal G (H(a := Some L)) T h K B B'"
    using ri_seal_weak_foreign_open[OF seal_y ref_at af weak_b] by (elim exE conjE)
  have ah: "a \<noteq> h" using af unfolding ri_scope_dom_update by auto
  have comm_at: "(H(a := Some L))(h := Some K) = (?J(a := Some L))"
    by (rule ri_prom_distinct_updates, fact ah)
  have rel_mid: "R G ((H(a := Some L))(h := Some K)) T A B"
    unfolding comm_at by (fact rel_end[unfolded eq_at])
  have pair_new: "ri_nwss_seal_image R G (H(a := Some L)) T A' B'"
    by (rule ri_nwss_seal_imageI, fact rel_mid, fact seal_a, fact seal_b)
  show ?thesis by (rule exI[where x=B'], rule conjI, fact weak_new, fact pair_new)
qed

lemma ri_nwss_seal_foreign_selected_pair:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and seal_x: "ri_handle_seal G H T h K X U" and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L a A"
  shows "\<exists>A' B'. ri_bout_class_step k G H T U u L a A' \<and>
    ri_weak_bout_at k G H T V u L a B' \<and> ri_nwss_seal_image R G (H(a := Some L)) T A' B'"
proof -
  obtain A' where edge_new: "ri_bout_class_step k G H T U u L a A'"
    and seal_a: "ri_handle_seal G (H(a := Some L)) T h K A A'"
    using ri_seal_strong_foreign_open[OF seal_x ref_at af edge_at] by (elim exE conjE)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u L a B'"
    and rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T A' B'"
    using ri_nwss_seal_foreign_match[OF family_at rel_at seal_y ref_at af edge_at seal_a] by (elim exE conjE)
  show ?thesis by (rule exI[where x=A'], rule exI[where x=B'], rule conjI, fact edge_new, rule conjI, fact weak_new, fact rel_new)
qed


section \<open>NWSS Seal World\<close>

(* Source theory: RI_NWSS_Seal_World (v1.1.0). Original body follows. *)

text \<open>World is a genuine closure field of the one-Seal candidate.
Extend the given isomorphism by one common fresh destination handle
and use B.99 with the actual prescribed outer endpoints.\<close>
lemma ri_nwss_seal_world_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J L f g A B
  assume ax: "ri_world_action G H T J L f g U A"
    and ay: "ri_world_action G H T J L f g V B"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have iso_at: "ri_world_iso G H J L f g" by (fact ax[unfolded ri_world_action_def, THEN conjunct1])
  have ac: "A \<in> ri_config_carrier J L T" by (rule ri_world_action_target, fact ax)
  from ac obtain c P where cp: "ri_config_rep J L T c P" unfolding ri_config_carrier_def mem_Collect_eq by blast
  have fin_at: "finite (dom L)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have atoms_at: "finite (atom ` dom L)" by (rule finite_imageI, fact fin_at)
  obtain j :: ri_handle where atom_at: "atom j \<notin> atom ` dom L" by (rule obtain_at_base[OF atoms_at])
  have jf: "j \<notin> dom L" using atom_at by auto
  have iso_big: "ri_world_iso G (H(h := Some K)) J (L(j := Some K)) f (g(h := j))"
    by (rule ri_world_iso_handle_update, fact iso_at, fact hf, fact jf)
  have xc: "X \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_nwss_parts(2), fact family_at, fact rel_at)
  have ex_x: "\<exists>X'. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X X'"
    by (rule ri_world_action_total, fact iso_big, fact xc)
  from ex_x obtain X' where xact: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X X'" by (elim exE)
  have ex_y: "\<exists>Y'. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y Y'"
    by (rule ri_world_action_total, fact iso_big, fact yc)
  from ex_y obtain Y' where yact: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y Y'" by (elim exE)
  have rel_new: "R J (L(j := Some K)) T X' Y'"
    by (rule ri_nwss_world_apply, fact family_at, fact rel_at, fact xact, fact yact)
  have ex_a: "\<exists>A'. ri_handle_seal J L T j K X' A'"
    by (rule ri_handle_seal_total, fact jf, rule ri_world_action_target, fact xact)
  from ex_a obtain A' where sa: "ri_handle_seal J L T j K X' A'" by (elim exE)
  have ex_b: "\<exists>B'. ri_handle_seal J L T j K Y' B'"
    by (rule ri_handle_seal_total, fact jf, rule ri_world_action_target, fact yact)
  from ex_b obtain B' where sb: "ri_handle_seal J L T j K Y' B'" by (elim exE)
  have eq_a: "A = A'" by (rule ri_seal_world_naturality, fact sx, fact xact, fact ax, fact sa)
  have eq_b: "B = B'" by (rule ri_seal_world_naturality, fact sy, fact yact, fact ay, fact sb)
  show "ri_nwss_seal_image R J L T A B" unfolding eq_a eq_b
    by (rule ri_nwss_seal_imageI, fact rel_new, fact sa, fact sb)
qed

lemma ri_nwss_seal_image_world:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_world_at R G H T U V"
      by (rule ri_nwss_obligations_parts(9), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_world_mono[where R=R])
      fix J L T' A B
      assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_world_at R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_world_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed


section \<open>NWSS Seal Foreign Residual\<close>

(* Source theory: RI_NWSS_Seal_Foreign_Residual (v1.1.0). Original body follows. *)

text \<open>Consume a selected foreign-owner certificate at a common
opening b, and then compare at any requested outer opening a. In
particular a may equal the old sealed handle h. Only b is required to
be fresh in the inner world. The certificate identifying the actual
outer attacker's opening with the inner sealed endpoint remains an
explicit premise until original owner-aware inversion is proved.\<close>
lemma ri_nwss_seal_foreign_res_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and bf: "b \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b A"
    and seal_a: "ri_handle_seal G (H(b := Some L)) T h K A A'"
    and carr_at: "C \<in> ri_handle_res_carrier G H T L"
    and open_b: "ri_handle_res_open G H T L C b A'"
    and open_a: "ri_handle_res_open G H T L C a M"
  shows "\<exists>D N. ri_weak_bout_res k G H T V u L D \<and>
    ri_handle_res_open G H T L D a N \<and> ri_nwss_seal_image R G (H(a := Some L)) T M N"
proof -
  obtain B' where weak_at: "ri_weak_bout_at k G H T V u L b B'"
    and rel_mid: "ri_nwss_seal_image R G (H(b := Some L)) T A' B'"
    using ri_nwss_seal_foreign_match[OF family_at rel_at seal_y ref_at bf edge_at seal_a] by (elim exE conjE)
  have bf0: "b \<notin> dom H" using bf unfolding ri_scope_dom_update by auto
  have af: "a \<notin> dom H" by (rule ri_handle_res_open_data(1), fact carr_at, fact open_a)
  have cls_at: "C = ri_handle_res_class G H T L b A'"
    by (rule ri_handle_res_open_data(3), fact carr_at, fact open_b)
  have al_a: "ri_handle_res_alpha G H T L b A' a M" by (fact open_a[unfolded cls_at ri_handle_res_open_rep])
  have bc: "B' \<in> ri_config_carrier G (H(b := Some L)) T" by (rule ri_weak_bout_at_parts(2), fact weak_at)
  have ex_at: "\<exists>N. ri_handle_res_alpha G H T L b B' a N"
    by (rule ri_handle_res_alpha_total, fact bf0, fact af, fact bc)
  from ex_at obtain N where al_b: "ri_handle_res_alpha G H T L b B' a N" by (elim exE)
  have field_at: "ri_nwss_world_at (ri_nwss_seal_image R) G (H(b := Some L)) T A' B'"
    by (rule ri_nwss_seal_image_world, fact family_at, fact rel_mid)
  have act_a: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) A' M"
    by (rule ri_handle_res_alpha_parts(3), fact al_a)
  have act_b: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) B' N"
    by (rule ri_handle_res_alpha_parts(3), fact al_b)
  have rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T M N"
    using field_at act_a act_b unfolding ri_nwss_world_at_def by blast
  let ?D = "ri_handle_res_class G H T L b B'"
  have res_at: "ri_weak_bout_res k G H T V u L ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=b], rule exI[where x=B'], rule conjI, fact weak_at, rule refl)
  have op_at: "ri_handle_res_open G H T L ?D a N" unfolding ri_handle_res_open_rep by (fact al_b)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=N], rule conjI, fact res_at, rule conjI, fact op_at, fact rel_new)
qed

end
