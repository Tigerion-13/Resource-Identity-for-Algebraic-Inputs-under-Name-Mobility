theory RI_Promotion_Weak_Paths
  imports RI_NWSS_Barb_Preservation
begin

text \<open>FV157 Prom-LTS: weak paths use the same concrete chart and
actual reduction witnesses. Only the public/handle classification changes.\<close>
lemma ri_prom_fresh_parts:
  assumes prom_at: "ri_promotion G H T n h K X U"
  shows "n \<notin> dom G" "h \<notin> dom H"
  using prom_at unfolding ri_promotion_def by blast+

lemma ri_prom_tau_star_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes src_at: "ri_promotion G H T n h K X U"
    and tgt_at: "ri_promotion G H T n h K Y V"
  shows "ri_sem_tau_star k (G(n := Some K)) H T X Y \<longleftrightarrow>
    ri_sem_tau_star k G (H(h := Some K)) T U V"
proof -
  from src_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have cp2: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have env_eq: "ri_chart_env (G(n := Some K)) H c = ri_chart_env G (H(h := Some K)) c"
    by (rule sym, rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact cp)
  show ?thesis
  proof (rule iffI)
    assume path_at: "ri_sem_tau_star k (G(n := Some K)) H T X Y"
    have ex_at: "\<exists>Q. ri_red_star k (ri_chart_env (G(n := Some K)) H c) T P Q \<and> Y = ri_config_class (G(n := Some K)) H T c Q"
      by (rule ri_sem_tau_star_rep[THEN iffD1], fact cp, fact path_at[unfolded xx])
    from ex_at obtain Q where run_at: "ri_red_star k (ri_chart_env (G(n := Some K)) H c) T P Q"
      and yy: "Y = ri_config_class (G(n := Some K)) H T c Q" by (elim exE conjE)
    have cq: "ri_config_rep (G(n := Some K)) H T c Q" unfolding ri_config_rep_def
      by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
          rule ri_red_star_subject, rule ri_config_rep_proc, fact cp, fact run_at)
    have vv: "V = ri_config_class G (H(h := Some K)) T c Q"
      by (rule ri_promotion_rep, fact tgt_at, fact cq, fact norm_at, fact yy)
    show "ri_sem_tau_star k G (H(h := Some K)) T U V" unfolding uu vv
      by (rule ri_sem_tau_star_rep[THEN iffD2], fact cp2, rule exI[where x=Q], rule conjI, fact run_at[unfolded env_eq], rule refl)
  next
    assume path_at: "ri_sem_tau_star k G (H(h := Some K)) T U V"
    have ex_at: "\<exists>Q. ri_red_star k (ri_chart_env G (H(h := Some K)) c) T P Q \<and> V = ri_config_class G (H(h := Some K)) T c Q"
      by (rule ri_sem_tau_star_rep[THEN iffD1], fact cp2, fact path_at[unfolded uu])
    from ex_at obtain Q where run_at: "ri_red_star k (ri_chart_env G (H(h := Some K)) c) T P Q"
      and vv: "V = ri_config_class G (H(h := Some K)) T c Q" by (elim exE conjE)
    have cq: "ri_config_rep (G(n := Some K)) H T c Q" unfolding ri_config_rep_def
      by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
          rule ri_red_star_subject, rule ri_config_rep_proc, fact cp, fact run_at[unfolded env_eq[symmetric]])
    have pp: "ri_promotion G H T n h K (ri_config_class (G(n := Some K)) H T c Q) V"
      unfolding vv by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact cq)
    have yy: "Y = ri_config_class (G(n := Some K)) H T c Q"
      by (rule ri_promotion_injective, fact tgt_at, fact pp)
    show "ri_sem_tau_star k (G(n := Some K)) H T X Y" unfolding xx yy
      by (rule ri_sem_tau_star_rep[THEN iffD2], fact cp, rule exI[where x=Q], rule conjI, fact run_at[unfolded env_eq[symmetric]], rule refl)
  qed
qed

lemma ri_prom_output_label_iff:
  "ri_sem_output_label (ri_prom_nb n h l) = ri_sem_output_label l"
  by (cases l) simp_all

lemma ri_prom_weak_out_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes src_at: "ri_promotion G H T n h K X U"
    and weak_at: "ri_sem_weak_out k (G(n := Some K)) H T X l Y"
  shows "\<exists>V. ri_sem_weak_out k G (H(h := Some K)) T U (ri_prom_nb n h l) V \<and> ri_promotion G H T n h K Y V"
proof -
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact src_at)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact src_at)
  from weak_at obtain A B where lab_at: "ri_sem_output_label l"
    and pre_at: "ri_sem_tau_star k (G(n := Some K)) H T X A"
    and edge_at: "ri_nb_class_step k (G(n := Some K)) H T A l B"
    and post_at: "ri_sem_tau_star k (G(n := Some K)) H T B Y"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  have ac: "A \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact pre_at)
  have bc: "B \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(1), fact post_at)
  have yc: "Y \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact post_at)
  obtain A' where pa: "ri_promotion G H T n h K A A'" using ri_promotion_total[OF nf hf ac] by (elim exE)
  obtain B' where pb: "ri_promotion G H T n h K B B'" using ri_promotion_total[OF nf hf bc] by (elim exE)
  obtain V where py: "ri_promotion G H T n h K Y V" using ri_promotion_total[OF nf hf yc] by (elim exE)
  have pre_new: "ri_sem_tau_star k G (H(h := Some K)) T U A'"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact src_at, fact pa, fact pre_at)
  have target_eq: "ri_nb_target (G(n := Some K)) H T l = T" by (rule ri_sem_output_target, fact lab_at)
  have pb_tgt: "ri_promotion G H (ri_nb_target (G(n := Some K)) H T l) n h K B B'" unfolding target_eq by (fact pb)
  have ok_at: "ri_nb_ok (G(n := Some K)) H T l" by (fact edge_at[unfolded ri_nb_class_step_def, THEN conjunct1])
  have edge_new: "ri_nb_class_step k G (H(h := Some K)) T A' (ri_prom_nb n h l) B'"
    by (rule ri_prom_nb_step_iff[THEN iffD1], fact pa, fact pb_tgt, fact ok_at, fact edge_at)
  have post_new: "ri_sem_tau_star k G (H(h := Some K)) T B' V"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact pb, fact py, fact post_at)
  have lab_new: "ri_sem_output_label (ri_prom_nb n h l)" unfolding ri_prom_output_label_iff by (fact lab_at)
  have weak_new: "ri_sem_weak_out k G (H(h := Some K)) T U (ri_prom_nb n h l) V" unfolding ri_sem_weak_out_def
    by (rule conjI, fact lab_new, rule exI[where x=A'], rule exI[where x=B'], rule conjI, fact pre_new, rule conjI, fact edge_new, fact post_new)
  show ?thesis by (rule exI[where x=V], rule conjI, fact weak_new, fact py)
qed

lemma ri_prom_weak_bout_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes src_at: "ri_promotion G H T n h K X U"
    and ref_at: "u \<in> ri_refs (G(n := Some K)) H"
    and fresh_at: "a \<notin> dom (H(h := Some K))"
    and weak_at: "ri_weak_bout_at k (G(n := Some K)) H T X u L a Y"
  shows "\<exists>V. ri_weak_bout_at k G (H(h := Some K)) T U (ri_prom_ref n h u) L a V \<and>
    ri_promotion G (H(a := Some L)) T n h K Y V"
proof -
  from src_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have af: "a \<notin> dom H" by (rule ri_handle_res_promote_common_fresh(1), fact fresh_at)
  have neq_at: "a \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_at)
  have cp2: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have env_eq: "ri_chart_env (G(n := Some K)) H c = ri_chart_env G (H(h := Some K)) c"
    by (rule sym, rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact cp)
  have ex_at: "\<exists>A m B Q. ri_red_star k (ri_chart_env (G(n := Some K)) H c) T P A \<and>
    ri_lts k (ri_chart_env (G(n := Some K)) H c) T A (RIABOut (ri_realize_ref c u) m L) B \<and>
    ri_red_star k (ri_chart_env (G(n := Some K)) (H(a := Some L)) (c(a := m))) T B Q \<and>
    Y = ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q"
    by (rule ri_weak_bout_at_rep[THEN iffD1], fact cp, fact ref_at, fact af, fact weak_at[unfolded xx])
  from ex_at obtain A m B Q where pre_at: "ri_red_star k (ri_chart_env (G(n := Some K)) H c) T P A"
    and edge_at: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T A (RIABOut (ri_realize_ref c u) m L) B"
    and post_at: "ri_red_star k (ri_chart_env (G(n := Some K)) (H(a := Some L)) (c(a := m))) T B Q"
    and yy: "Y = ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q" by (elim exE conjE)
  have ca: "ri_config_rep (G(n := Some K)) H T c A" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact cp, fact pre_at)
  have cb: "ri_config_rep (G(n := Some K)) (H(a := Some L)) T (c(a := m)) B"
    by (rule ri_bout_endpoint, fact ca, fact af, fact edge_at)
  have cq: "ri_config_rep (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cb, rule conjI, rule ri_config_rep_chart, fact cb,
        rule ri_red_star_subject, rule ri_config_rep_proc, fact cb, fact post_at)
  have hf2: "h \<notin> dom (H(a := Some L))" using hf neq_at unfolding ri_scope_dom_update by auto
  have norm2: "(c(a := m)) h = n" using neq_at norm_at by simp
  have comm_at: "(H(a := Some L))(h := Some K) = (H(h := Some K))(a := Some L)" by (rule ri_prom_distinct_updates, fact neq_at)
  have env2: "ri_chart_env (G(n := Some K)) (H(a := Some L)) (c(a := m)) = ri_chart_env G ((H(a := Some L))(h := Some K)) (c(a := m))"
    by (rule sym, rule ri_prom_chart_env, fact nf, fact hf2, fact norm2, rule ri_config_rep_chart, fact cb)
  have ref_new: "ri_prom_ref n h u \<in> ri_refs G (H(h := Some K))" unfolding ri_prom_ref_mem[OF nf hf] by (fact ref_at)
  have edge_new: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T A (RIABOut (ri_realize_ref c (ri_prom_ref n h u)) m L) B"
    by (rule ri_prom_bout_raw_iff[THEN iffD1], fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact cp, fact edge_at)
  let ?V = "ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q"
  have prom_end: "ri_promotion G (H(a := Some L)) T n h K Y ?V" unfolding yy comm_at[symmetric]
    by (rule ri_promotionI, fact nf, fact hf2, fact norm2, fact cq)
  have weak_new: "ri_weak_bout_at k G (H(h := Some K)) T U (ri_prom_ref n h u) L a ?V" unfolding uu
    by (rule ri_weak_bout_at_rep[THEN iffD2], fact cp2, fact ref_new, fact fresh_at,
        rule exI[where x=A], rule exI[where x=m], rule exI[where x=B], rule exI[where x=Q],
        rule conjI, fact pre_at[unfolded env_eq], rule conjI, fact edge_new,
        rule conjI, fact post_at[unfolded env2 comm_at], rule refl)
  show ?thesis by (rule exI[where x="?V"], rule conjI, fact weak_new, fact prom_end)
qed

end
