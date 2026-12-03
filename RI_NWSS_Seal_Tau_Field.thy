theory RI_NWSS_Seal_Tau_Field
  imports RI_Owner_Reduction_Restriction
begin

text \<open>Semantic endpoint reflection for an arbitrary outer tau.
The original outer class is fixed by the exact post-SC certificate.\<close>
lemma ri_seal_tau_inversion:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and st: "ri_sem_tau k G H T U M"
  shows "\<exists>A. ri_sem_tau k G (H(h := Some K)) T X A \<and> ri_handle_seal G H T h K A M"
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
  have ex_at: "\<exists>Q. ri_red k ?E T (RIPNew (c h) K P) Q \<and> M = ri_config_class G H T c Q"
    by (rule ri_sem_tau_rep[THEN iffD1], fact small_at, fact st[unfolded uu])
  from ex_at obtain Q where raw_at: "ri_red k ?E T (RIPNew (c h) K P) Q"
    and mm: "M = ri_config_class G H T c Q" by (elim exE conjE)
  from ri_seal_raw_tau_inversion[OF nf raw_at] obtain S where
    child: "ri_red k (?E(c h := Some K)) T P S"
    and post_at: "ri_sc ?E T Q (RIPNew (c h) K S)" by (elim exE conjE)
  have child_at: "ri_red k ?J T P S" unfolding env_eq by (fact child)
  let ?A = "ri_config_class G (H(h := Some K)) T c S"
  have step_at: "ri_sem_tau k G (H(h := Some K)) T X ?A" unfolding xx
    by (rule ri_sem_tau_rep[THEN iffD2], fact cp, rule exI[where x=S], rule conjI, fact child_at, rule refl)
  have cs: "ri_config_rep G (H(h := Some K)) T c S" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
        rule ri_red_subject, fact child_at)
  have cq: "ri_config_rep G H T c Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact small_at, rule conjI, rule ri_config_rep_chart, fact small_at,
        rule ri_red_subject, fact raw_at)
  have orb: "ri_config_orbit G H T c Q c (RIPNew (c h) K S)" by (rule ri_config_orbit_sc, fact cq, fact post_at)
  have eq_at: "ri_config_class G H T c Q = ri_config_class G H T c (RIPNew (c h) K S)"
    by (rule ri_config_class_eq[THEN iffD2], fact cq, rule ri_config_orbit_rep(2), fact orb, fact orb)
  have seal_at: "ri_handle_seal G H T h K ?A M" unfolding mm eq_at by (rule ri_handle_sealI, fact hf, fact cs)
  show ?thesis by (rule exI[where x="?A"], rule conjI, fact step_at, fact seal_at)
qed

lemma ri_nwss_seal_tau_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V"
  unfolding ri_nwss_tau_at_def
proof (intro allI impI)
  fix M assume st: "ri_sem_tau k G H T U M"
  from ri_seal_tau_inversion[OF sx st] obtain A where
    child: "ri_sem_tau k G (H(h := Some K)) T X A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_nwss_tau_match[OF family_at rel_at child] obtain B where
    run_at: "ri_sem_tau_star k G (H(h := Some K)) T Y B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sy run_at] obtain N where
    run_new: "ri_sem_tau_star k G H T V N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "ri_nwss_seal_image R G H T M N" by (rule ri_nwss_seal_imageI, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_tau_star k G H T V B \<and> ri_nwss_seal_image R G H T M B"
    by (rule exI[where x=N], rule conjI, fact run_new, fact pair_new)
qed

lemma ri_nwss_seal_image_tau:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_tau_at k R G H T U V" by (rule ri_nwss_obligations_parts(1), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_tau_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_tau_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_tau_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_four_fields:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_tau, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_three_fields, fact family_at, fact pair_at)

end
