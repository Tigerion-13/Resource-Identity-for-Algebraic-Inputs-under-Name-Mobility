theory RI_NWSS_Promotion_Matching
  imports RI_Promotion_Weak_Paths
begin

text \<open>One-layer promotion image of an actual family. This is not
asserted to be NWSS: each of the nine fields must be proved. The original
family is included so that the final candidate also contains the base.\<close>
definition ri_nwss_prom_image :: "'d::fs ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
  "ri_nwss_prom_image R G J T U V \<longleftrightarrow> R G J T U V \<or>
    (\<exists>H n h K X Y. J = H(h := Some K) \<and> R (G(n := Some K)) H T X Y \<and>
      ri_promotion G H T n h K X U \<and> ri_promotion G H T n h K Y V)"

lemma ri_nwss_prom_imageI:
  assumes rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_prom_image R G (H(h := Some K)) T U V"
  unfolding ri_nwss_prom_image_def
  by (rule disjI2, rule exI[where x=H], rule exI[where x=n], rule exI[where x=h], rule exI[where x=K],
      rule exI[where x=X], rule exI[where x=Y], rule conjI, rule refl, rule conjI, fact rel_at, rule conjI, fact px, fact py)

lemma ri_nwss_prom_image_carriers:
  assumes family_at: "ri_nwss k R" and rel_at: "ri_nwss_prom_image R G J T U V"
  shows "U \<in> ri_config_carrier G J T" "V \<in> ri_config_carrier G J T"
  using rel_at unfolding ri_nwss_prom_image_def
  by (blast intro: ri_nwss_parts(1,2)[OF family_at] ri_promotion_carriers(2))+

lemma ri_nwss_prom_image_sym:
  assumes family_at: "ri_nwss k R" and rel_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_prom_image R G J T V U"
  using rel_at unfolding ri_nwss_prom_image_def
  by (blast intro: ri_nwss_parts(3)[OF family_at])

lemma ri_nwss_prom_tau_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_tau_at k (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_tau_at_def, intro allI impI)
  fix A assume edge_at: "ri_sem_tau k G (H(h := Some K)) T U A"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have ac: "A \<in> ri_config_carrier G (H(h := Some K)) T" using ri_nb_class_carriers(2)[OF edge_at] by (simp only: ri_nb_target.simps)
  obtain A0 where pa: "ri_promotion G H T n h K A0 A" using ri_promotion_surjective[OF nf hf ac] by (elim exE)
  have pa_tgt: "ri_promotion G H (ri_nb_target (G(n := Some K)) H T RISNTau) n h K A0 A" by (simp only: ri_nb_target.simps pa)
  have lab_at: "ri_nb_ok (G(n := Some K)) H T RISNTau" by simp
  have iff_at: "ri_sem_tau k (G(n := Some K)) H T X A0 \<longleftrightarrow>
    ri_nb_class_step k G (H(h := Some K)) T U (ri_prom_nb n h RISNTau) A"
    by (rule ri_prom_nb_step_iff, fact px, fact pa_tgt, fact lab_at)
  have edge_old: "ri_sem_tau k (G(n := Some K)) H T X A0"
    by (rule iff_at[unfolded ri_prom_nb.simps, THEN iffD2], fact edge_at)
  obtain B0 where path_at: "ri_sem_tau_star k (G(n := Some K)) H T Y B0" and rel_end: "R (G(n := Some K)) H T A0 B0"
    using ri_nwss_tau_match[OF family_at rel_at edge_old] by (elim exE conjE)
  have bc: "B0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
  obtain B where pb: "ri_promotion G H T n h K B0 B" using ri_promotion_total[OF nf hf bc] by (elim exE)
  have path_new: "ri_sem_tau_star k G (H(h := Some K)) T V B"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact py, fact pb, fact path_at)
  show "\<exists>B. ri_sem_tau_star k G (H(h := Some K)) T V B \<and> ri_nwss_prom_image R G (H(h := Some K)) T A B"
    by (rule exI[where x=B], rule conjI, fact path_new, rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed

lemma ri_nwss_prom_out_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_out_at k (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_out_at_def, intro allI impI)
  fix l A assume label_at: "ri_sem_output_label l" and edge_at: "ri_nb_class_step k G (H(h := Some K)) T U l A"
  let ?b = "ri_prom_nb n h l"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have lab_old: "ri_sem_output_label ?b" unfolding ri_prom_output_label_iff by (fact label_at)
  have target_new: "ri_nb_target G (H(h := Some K)) T l = T" by (rule ri_sem_output_target, fact label_at)
  have ac: "A \<in> ri_config_carrier G (H(h := Some K)) T" by (fact ri_nb_class_carriers(2)[OF edge_at, unfolded target_new])
  obtain A0 where pa: "ri_promotion G H T n h K A0 A" using ri_promotion_surjective[OF nf hf ac] by (elim exE)
  have target_old: "ri_nb_target (G(n := Some K)) H T ?b = T" by (rule ri_sem_output_target, fact lab_old)
  have pa_tgt: "ri_promotion G H (ri_nb_target (G(n := Some K)) H T ?b) n h K A0 A" unfolding target_old by (fact pa)
  have ok_new: "ri_nb_ok G (H(h := Some K)) T l" by (fact edge_at[unfolded ri_nb_class_step_def, THEN conjunct1])
  have ok_eq: "ri_nb_ok G (H(h := Some K)) T (ri_prom_nb n h ?b) \<longleftrightarrow> ri_nb_ok (G(n := Some K)) H T ?b"
    by (rule ri_prom_nb_ok_iff, fact nf, fact hf)
  have ok_old: "ri_nb_ok (G(n := Some K)) H T ?b" by (rule ok_eq[unfolded ri_prom_nb_invol, THEN iffD1], fact ok_new)
  have iff_at: "ri_nb_class_step k (G(n := Some K)) H T X ?b A0 \<longleftrightarrow>
    ri_nb_class_step k G (H(h := Some K)) T U (ri_prom_nb n h ?b) A"
    by (rule ri_prom_nb_step_iff, fact px, fact pa_tgt, fact ok_old)
  have edge_old: "ri_nb_class_step k (G(n := Some K)) H T X ?b A0"
    by (rule iff_at[unfolded ri_prom_nb_invol, THEN iffD2], fact edge_at)
  obtain B0 where weak_at: "ri_sem_weak_out k (G(n := Some K)) H T Y ?b B0" and rel_end: "R (G(n := Some K)) H T A0 B0"
    using ri_nwss_out_match[OF family_at rel_at lab_old edge_old] by (elim exE conjE)
  have ex_at: "\<exists>B. ri_sem_weak_out k G (H(h := Some K)) T V (ri_prom_nb n h ?b) B \<and> ri_promotion G H T n h K B0 B"
    by (rule ri_prom_weak_out_forward, fact py, fact weak_at)
  from ex_at obtain B where weak_new: "ri_sem_weak_out k G (H(h := Some K)) T V l B" and pb: "ri_promotion G H T n h K B0 B"
    unfolding ri_prom_nb_invol by (elim exE conjE)
  show "\<exists>B. ri_sem_weak_out k G (H(h := Some K)) T V l B \<and> ri_nwss_prom_image R G (H(h := Some K)) T A B"
    by (rule exI[where x=B], rule conjI, fact weak_new, rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed

lemma ri_nwss_prom_bout_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_bout_at k (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_bout_at_def, intro allI impI)
  fix u L C a assume edge_at: "ri_bout_res_step k G (H(h := Some K)) T U u L C"
    and fresh_at: "a \<notin> dom (H(h := Some K))"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have af: "a \<notin> dom H" by (rule ri_handle_res_promote_common_fresh(1), fact fresh_at)
  have neq_at: "a \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_at)
  have cc: "C \<in> ri_handle_res_carrier G (H(h := Some K)) T L" by (rule ri_bout_res_step_target, fact edge_at)
  obtain C0 where pc: "ri_handle_res_promote G H T n h K L C0 C" using ri_handle_res_promote_surjective[OF nf hf cc] by (elim exE)
  from edge_at obtain b Z where raw_at: "ri_bout_class_step k G (H(h := Some K)) T U u L b Z"
    unfolding ri_bout_res_step_def by (elim exE conjE)
  have ref_new: "u \<in> ri_refs G (H(h := Some K))" by (fact raw_at[unfolded ri_bout_class_step_def, THEN conjunct1])
  let ?w = "ri_prom_ref n h u"
  have ref_eq: "(ri_prom_ref n h ?w \<in> ri_refs G (H(h := Some K))) = (?w \<in> ri_refs (G(n := Some K)) H)"
    by (rule ri_prom_ref_mem, fact nf, fact hf)
  have ref_old: "?w \<in> ri_refs (G(n := Some K)) H" by (rule ref_eq[unfolded ri_prom_ref_invol, THEN iffD1], fact ref_new)
  have iff_at: "ri_bout_res_step k (G(n := Some K)) H T X ?w L C0 \<longleftrightarrow>
    ri_bout_res_step k G (H(h := Some K)) T U (ri_prom_ref n h ?w) L C"
    by (rule ri_prom_bout_res_step_iff, fact px, fact pc, fact ref_old)
  have edge_old: "ri_bout_res_step k (G(n := Some K)) H T X ?w L C0"
    by (rule iff_at[unfolded ri_prom_ref_invol, THEN iffD2], fact edge_at)
  obtain D0 A0 B0 where weak_old: "ri_weak_bout_res k (G(n := Some K)) H T Y ?w L D0"
    and oa: "ri_handle_res_open (G(n := Some K)) H T L C0 a A0"
    and ob: "ri_handle_res_open (G(n := Some K)) H T L D0 a B0"
    and rel_end: "R (G(n := Some K)) (H(a := Some L)) T A0 B0"
    using ri_nwss_bout_match[OF family_at rel_at edge_old af] by (elim exE conjE)
  have ex_a: "\<exists>!A. ri_handle_res_open G (H(h := Some K)) T L C a A" by (rule ri_handle_res_open_total_unique, fact cc, fact fresh_at)
  from ex_a obtain A where oa_new: "ri_handle_res_open G (H(h := Some K)) T L C a A" by (elim ex1E)
  have pa: "ri_promotion G (H(a := Some L)) T n h K A0 A"
    by (rule ri_handle_res_promote_open, fact nf, fact hf, fact pc, fact fresh_at, fact oa, fact oa_new)
  have dc: "D0 \<in> ri_handle_res_carrier (G(n := Some K)) H T L" by (rule ri_weak_bout_res_target, fact weak_old)
  have weak_fixed: "ri_weak_bout_at k (G(n := Some K)) H T Y ?w L a B0"
    by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact dc, fact ob, fact weak_old)
  have ex_b: "\<exists>B. ri_weak_bout_at k G (H(h := Some K)) T V (ri_prom_ref n h ?w) L a B \<and>
    ri_promotion G (H(a := Some L)) T n h K B0 B"
    by (rule ri_prom_weak_bout_forward, fact py, fact ref_old, fact fresh_at, fact weak_fixed)
  from ex_b obtain B where weak_new: "ri_weak_bout_at k G (H(h := Some K)) T V u L a B"
    and pb: "ri_promotion G (H(a := Some L)) T n h K B0 B" unfolding ri_prom_ref_invol by (elim exE conjE)
  let ?D = "ri_handle_res_class G (H(h := Some K)) T L a B"
  have ob_new: "ri_handle_res_open G (H(h := Some K)) T L ?D a B" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact fresh_at, rule ri_weak_bout_at_parts(2), fact weak_new)
  have weak_res: "ri_weak_bout_res k G (H(h := Some K)) T V u L ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=a], rule exI[where x=B], rule conjI, fact weak_new, rule refl)
  have comm_at: "(H(a := Some L))(h := Some K) = (H(h := Some K))(a := Some L)" by (rule ri_prom_distinct_updates, fact neq_at)
  have pair_new: "ri_nwss_prom_image R G ((H(h := Some K))(a := Some L)) T A B" unfolding comm_at[symmetric]
    by (rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
  show "\<exists>D A B. ri_weak_bout_res k G (H(h := Some K)) T V u L D \<and>
    ri_handle_res_open G (H(h := Some K)) T L C a A \<and> ri_handle_res_open G (H(h := Some K)) T L D a B \<and>
    ri_nwss_prom_image R G ((H(h := Some K))(a := Some L)) T A B"
    by (rule exI[where x="?D"], rule exI[where x=A], rule exI[where x=B], rule conjI, fact weak_res,
        rule conjI, fact oa_new, rule conjI, fact ob_new, fact pair_new)
qed

end
