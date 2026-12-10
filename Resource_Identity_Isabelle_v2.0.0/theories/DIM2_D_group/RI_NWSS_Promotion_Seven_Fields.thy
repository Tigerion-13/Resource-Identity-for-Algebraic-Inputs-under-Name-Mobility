theory RI_NWSS_Promotion_Seven_Fields
  imports RI_NWSS_Barb_Preservation
begin

section \<open>Promotion Weak Paths\<close>

(* Source theory: RI_Promotion_Weak_Paths (v1.1.0). Original body follows. *)

text \<open>FV157 Prom-LTS: weak paths use the same concrete chart and
actual reduction witnesses. Only the public/handle classification changes.\<close>
lemma ri_prom_fresh_parts:
  assumes prom_at: "ri_promotion G H T n h K X U"
  shows "n \<notin> dom G" "h \<notin> dom H"
  using prom_at unfolding ri_promotion_def by blast+

lemma ri_prom_tau_star_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>NWSS Promotion Matching\<close>

(* Source theory: RI_NWSS_Promotion_Matching (v1.1.0). Original body follows. *)

text \<open>One-layer promotion image of an actual family. This is not
asserted to be NWSS: each of the nine fields must be proved. The original
family is included so that the final candidate also contains the base.\<close>
definition ri_nwss_prom_image :: "'d::{fs,ab_group_add} ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>NWSS Promotion Mon\<close>

(* Source theory: RI_NWSS_Promotion_Mon (v1.1.0). Original body follows. *)

text \<open>B.96 at the actual NWSS-Mon consumer. The same fresh public
coordinate is used on both sides, even when the original promoted name
is among the new public declarations. No transitivity of R is assumed.\<close>
lemma ri_nwss_world_apply:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and ax: "ri_world_action G H T J L f g X U" and ay: "ri_world_action G H T J L f g Y V"
  shows "R J L T U V"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_world_at R G H T X Y" by (rule ri_nwss_obligations_parts(9), fact obs_at)
  show ?thesis using field_at ax ay unfolding ri_nwss_world_at_def by blast
qed

lemma ri_nwss_mon_apply:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and ax: "ri_public_extension G H T J X U" and ay: "ri_public_extension G H T J Y V"
  shows "R J H T U V"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_mon_at R G H T X Y" by (rule ri_nwss_obligations_parts(8), fact obs_at)
  show ?thesis using field_at ax ay unfolding ri_nwss_mon_at_def by blast
qed

lemma ri_nwss_prom_mon_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_mon_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B assume ext_x: "ri_public_extension G (H(h := Some K)) T J U A"
    and ext_y: "ri_public_extension G (H(h := Some K)) T J V B"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have ext_at: "ri_ctx_extends G J" by (fact ext_x[unfolded ri_public_extension_def, THEN conjunct1])
  have fin_at: "finite (dom J)" by (fact ext_x[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have atoms_at: "finite (atom ` dom J)" by (rule finite_imageI, fact fin_at)
  obtain m :: ri_name where atom_at: "atom m \<notin> atom ` dom J" by (rule obtain_at_base[OF atoms_at])
  have mf: "m \<notin> dom J" using atom_at by auto
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_promotion_carriers(1), fact px)
  have yc: "Y \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_promotion_carriers(1), fact py)
  have ex_x: "\<exists>U0 X1 X2 A0. ri_promotion G H T n h K X U0 \<and>
    ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X X1 \<and>
    ri_public_extension G (H(h := Some K)) T J U0 A0 \<and>
    ri_public_extension (G(m := Some K)) H T (J(m := Some K)) X1 X2 \<and>
    ri_promotion J H T m h K X2 A0"
    by (rule ri_promotion_extension_square_total, fact xc, fact nf, fact hf, fact ext_at, fact fin_at, fact mf)
  from ex_x obtain U0 X1 X2 A0 where px0: "ri_promotion G H T n h K X U0"
    and iso_x: "ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X X1"
    and ex0: "ri_public_extension G (H(h := Some K)) T J U0 A0"
    and ex1_at: "ri_public_extension (G(m := Some K)) H T (J(m := Some K)) X1 X2"
    and px2: "ri_promotion J H T m h K X2 A0" by (elim exE conjE)
  have ex_y: "\<exists>V0 Y1 Y2 B0. ri_promotion G H T n h K Y V0 \<and>
    ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id Y Y1 \<and>
    ri_public_extension G (H(h := Some K)) T J V0 B0 \<and>
    ri_public_extension (G(m := Some K)) H T (J(m := Some K)) Y1 Y2 \<and>
    ri_promotion J H T m h K Y2 B0"
    by (rule ri_promotion_extension_square_total, fact yc, fact nf, fact hf, fact ext_at, fact fin_at, fact mf)
  from ex_y obtain V0 Y1 Y2 B0 where py0: "ri_promotion G H T n h K Y V0"
    and iso_y: "ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id Y Y1"
    and ey0: "ri_public_extension G (H(h := Some K)) T J V0 B0"
    and ey1_at: "ri_public_extension (G(m := Some K)) H T (J(m := Some K)) Y1 Y2"
    and py2: "ri_promotion J H T m h K Y2 B0" by (elim exE conjE)
  have ueq: "U0 = U" by (rule ri_promotion_unique, fact px0, fact px)
  have veq: "V0 = V" by (rule ri_promotion_unique, fact py0, fact py)
  have aeq: "A0 = A" by (rule ri_public_extension_unique, fact ex0[unfolded ueq], fact ext_x)
  have beq: "B0 = B" by (rule ri_public_extension_unique, fact ey0[unfolded veq], fact ext_y)
  have middle_at: "R (G(m := Some K)) H T X1 Y1" by (rule ri_nwss_world_apply, fact family_at, fact rel_at, fact iso_x, fact iso_y)
  have final_at: "R (J(m := Some K)) H T X2 Y2" by (rule ri_nwss_mon_apply, fact family_at, fact middle_at, fact ex1_at, fact ey1_at)
  show "ri_nwss_prom_image R J (H(h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact final_at, fact px2[unfolded aeq], fact py2[unfolded beq])
qed

text \<open>The following theorem covers EVERY pair of the candidate,
including the base family. It certifies four fields only. The five
remaining fields cannot be replaced by an assumption of promotion closure.\<close>
lemma ri_nwss_prom_image_includes:
  assumes rel_at: "R G H T X Y"
  shows "ri_nwss_prom_image R G H T X Y"
  unfolding ri_nwss_prom_image_def by (rule disjI1, fact rel_at)

lemma ri_nwss_prom_image_four_fields:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V"
proof (cases "R G J T U V")
  case True
  have obs_at: "ri_nwss_obligations k R G J T U V"
    by (rule ri_nwss_parts(4), fact family_at, fact True)
  have tau_at: "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_tau_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(1), fact obs_at)
  have out_at: "ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_out_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(4), fact obs_at)
  have bout_at: "ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_bout_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(5), fact obs_at)
  have mon_at: "ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_mon_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(8), fact obs_at)
  show ?thesis by (rule conjI, fact tau_at, rule conjI, fact out_at, rule conjI, fact bout_at, fact mon_at)
next
  case False
  have ex_at: "\<exists>H n h K X Y. J = H(h := Some K) \<and> R (G(n := Some K)) H T X Y \<and>
      ri_promotion G H T n h K X U \<and> ri_promotion G H T n h K Y V"
    using pair_at False unfolding ri_nwss_prom_image_def by blast
  from ex_at obtain H n h K X Y where jeq: "J = H(h := Some K)" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V" by (elim exE conjE)
  show ?thesis unfolding jeq
    by (rule conjI, rule ri_nwss_prom_tau_field, fact family_at, fact rel_at, fact px, fact py,
        rule conjI, rule ri_nwss_prom_out_field, fact family_at, fact rel_at, fact px, fact py,
        rule conjI, rule ri_nwss_prom_bout_field, fact family_at, fact rel_at, fact px, fact py,
        rule ri_nwss_prom_mon_field, fact family_at, fact rel_at, fact px, fact py)
qed


section \<open>Promotion Discharge Squares\<close>

(* Source theory: RI_Promotion_Discharge_Squares (v1.1.0). Original body follows. *)

text \<open>Discharge after promotion uses the very same concrete substitution
witness on a normalized chart. Public discharge is still restricted to
public coordinates; the promoted handle cannot be discharged by PDis.\<close>
lemma ri_prom_public_discharge_pull:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and env_at: "G = J(a := Some L)"
    and dis_at: "ri_public_discharge J (H(h := Some K)) T a L b U V"
  shows "\<exists>Y. ri_public_discharge (J(n := Some K)) H T a L b X Y \<and>
    ri_promotion J H T n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have aj: "a \<notin> dom J" by (fact dis_at[unfolded ri_public_discharge_def, THEN conjunct1])
  have decl_at: "J b = Some L" by (fact dis_at[unfolded ri_public_discharge_def, THEN conjunct2, THEN conjunct1])
  have nf_at: "n \<notin> insert a (dom J)" by (fact nf[unfolded env_at ri_scope_dom_update])
  have nj: "n \<notin> dom J" using nf_at by auto
  have na: "n \<noteq> a" using nf_at by auto
  have an: "a \<noteq> n" using na by auto
  have bm: "b \<in> dom J" by (rule domI, fact decl_at)
  have bn: "b \<noteq> n" using bm nj by auto
  have old_decl: "(J(n := Some K)) b = Some L" using bn decl_at by simp
  have old_fresh: "a \<notin> dom (J(n := Some K))" unfolding ri_scope_dom_update using aj an by simp
  have comm_at: "G(n := Some K) = (J(n := Some K))(a := Some L)"
    unfolding env_at by (rule ri_prom_distinct_updates, fact an)
  have up: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have ex_at: "\<exists>S. ri_public_discharge_raw J (H(h := Some K)) T a L b c P S \<and>
    ri_config_rep J (H(h := Some K)) T c S \<and> V = ri_config_class J (H(h := Some K)) T c S"
    by (rule ri_public_discharge_rep, fact dis_at, fact up[unfolded env_at], fact uu[unfolded env_at])
  from ex_at obtain S where raw_at: "ri_public_discharge_raw J (H(h := Some K)) T a L b c P S"
    and sp: "ri_config_rep J (H(h := Some K)) T c S"
    and vv: "V = ri_config_class J (H(h := Some K)) T c S" by (elim exE conjE)
  have old_sp: "ri_config_rep (J(n := Some K)) H T c S"
    by (rule ri_prom_rep_iff[THEN iffD2], fact nj, fact hf, fact norm_at, fact sp)
  have env_eq: "ri_chart_env J (H(h := Some K)) c = ri_chart_env (J(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nj, fact hf, fact norm_at, rule ri_config_rep_chart, fact old_sp)
  have old_raw: "ri_public_discharge_raw (J(n := Some K)) H T a L b c P S"
    using raw_at unfolding ri_public_discharge_raw_def env_eq by assumption
  let ?Y = "ri_config_class (J(n := Some K)) H T c S"
  have old_dis: "ri_public_discharge (J(n := Some K)) H T a L b X ?Y"
    unfolding xx comm_at by (rule ri_public_dischargeI, fact old_fresh, fact old_decl, fact cp[unfolded comm_at], fact old_raw)
  have end_prom: "ri_promotion J H T n h K ?Y V"
    unfolding vv by (rule ri_promotionI, fact nj, fact hf, fact norm_at, fact old_sp)
  show ?thesis by (rule exI[where x="?Y"], rule conjI, fact old_dis, fact end_prom)
qed

lemma ri_prom_value_discharge_pull:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and env_at: "T = E(x := Some D)"
    and dis_at: "ri_value_discharge G (H(h := Some K)) E x D v U V"
  shows "\<exists>Y. ri_value_discharge (G(n := Some K)) H E x D v X Y \<and>
    ri_promotion G H E n h K Y V"
proof -
  from prom_at obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H"
    and norm_at: "c h = n" and cp: "ri_config_rep (G(n := Some K)) H T c P"
    and xx: "X = ri_config_class (G(n := Some K)) H T c P"
    and uu: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have xf: "x \<notin> dom E" by (fact dis_at[unfolded ri_value_discharge_def, THEN conjunct1])
  have adm_at: "ri_value_adm E v D" by (fact dis_at[unfolded ri_value_discharge_def, THEN conjunct2, THEN conjunct1])
  have up: "ri_config_rep G (H(h := Some K)) T c P"
    by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact norm_at, fact cp)
  have ex_at: "\<exists>S. ri_value_discharge_raw G (H(h := Some K)) E x D v c P S \<and>
    ri_config_rep G (H(h := Some K)) E c S \<and> V = ri_config_class G (H(h := Some K)) E c S"
    by (rule ri_value_discharge_rep, fact dis_at, fact up[unfolded env_at], fact uu[unfolded env_at])
  from ex_at obtain S where raw_at: "ri_value_discharge_raw G (H(h := Some K)) E x D v c P S"
    and sp: "ri_config_rep G (H(h := Some K)) E c S"
    and vv: "V = ri_config_class G (H(h := Some K)) E c S" by (elim exE conjE)
  have env_eq: "ri_chart_env G (H(h := Some K)) c = ri_chart_env (G(n := Some K)) H c"
    by (rule ri_prom_chart_env, fact nf, fact hf, fact norm_at, rule ri_config_rep_chart, fact cp)
  have old_raw: "ri_value_discharge_raw (G(n := Some K)) H E x D v c P S"
    using raw_at unfolding ri_value_discharge_raw_def env_eq by assumption
  have old_sp: "ri_config_rep (G(n := Some K)) H E c S"
    by (rule ri_prom_rep_iff[THEN iffD2], fact nf, fact hf, fact norm_at, fact sp)
  let ?Y = "ri_config_class (G(n := Some K)) H E c S"
  have old_dis: "ri_value_discharge (G(n := Some K)) H E x D v X ?Y"
    unfolding xx env_at by (rule ri_value_dischargeI, fact xf, fact adm_at, fact cp[unfolded env_at], fact old_raw)
  have end_prom: "ri_promotion G H E n h K ?Y V"
    unfolding vv by (rule ri_promotionI, fact nf, fact hf, fact norm_at, fact old_sp)
  show ?thesis by (rule exI[where x="?Y"], rule conjI, fact old_dis, fact end_prom)
qed


section \<open>NWSS Promotion Discharge\<close>

(* Source theory: RI_NWSS_Promotion_Discharge (v1.1.0). Original body follows. *)

lemma ri_nwss_prom_pdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_pdis_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J a L b A B
  assume env_at: "G = J(a := Some L)"
    and dx: "ri_public_discharge J (H(h := Some K)) T a L b U A"
    and dy: "ri_public_discharge J (H(h := Some K)) T a L b V B"
  obtain A0 where da: "ri_public_discharge (J(n := Some K)) H T a L b X A0"
    and pa: "ri_promotion J H T n h K A0 A"
    using ri_prom_public_discharge_pull[OF px env_at dx] by (elim exE conjE)
  obtain B0 where db: "ri_public_discharge (J(n := Some K)) H T a L b Y B0"
    and pb: "ri_promotion J H T n h K B0 B"
    using ri_prom_public_discharge_pull[OF py env_at dy] by (elim exE conjE)
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have nf_at: "n \<notin> insert a (dom J)" by (fact nf[unfolded env_at ri_scope_dom_update])
  have an: "a \<noteq> n" using nf_at by auto
  have comm_at: "G(n := Some K) = (J(n := Some K))(a := Some L)"
    unfolding env_at by (rule ri_prom_distinct_updates, fact an)
  have obs_at: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_pdis_at R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_obligations_parts(6), fact obs_at)
  have rel_end: "R (J(n := Some K)) H T A0 B0"
    using field_at comm_at da db unfolding ri_nwss_pdis_at_def by blast
  show "ri_nwss_prom_image R J (H(h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed

lemma ri_nwss_prom_vdis_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_vdis_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix E x D v A B
  assume env_at: "T = E(x := Some D)"
    and dx: "ri_value_discharge G (H(h := Some K)) E x D v U A"
    and dy: "ri_value_discharge G (H(h := Some K)) E x D v V B"
  obtain A0 where da: "ri_value_discharge (G(n := Some K)) H E x D v X A0"
    and pa: "ri_promotion G H E n h K A0 A"
    using ri_prom_value_discharge_pull[OF px env_at dx] by (elim exE conjE)
  obtain B0 where db: "ri_value_discharge (G(n := Some K)) H E x D v Y B0"
    and pb: "ri_promotion G H E n h K B0 B"
    using ri_prom_value_discharge_pull[OF py env_at dy] by (elim exE conjE)
  have obs_at: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_vdis_at R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_obligations_parts(7), fact obs_at)
  have rel_end: "R (G(n := Some K)) H E A0 B0"
    using field_at env_at da db unfolding ri_nwss_vdis_at_def by blast
  show "ri_nwss_prom_image R G (H(h := Some K)) E A B"
    by (rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed


section \<open>NWSS Promotion World\<close>

(* Source theory: RI_NWSS_Promotion_World (v1.1.0). Original body follows. *)

text \<open>Delete the image of exactly the promoted handle. Coordinate
maps need only be bijective on declared domains.\<close>
lemma ri_prom_bij_delete:
  assumes bij_at: "bij_betw g (insert h A) B" and hf: "h \<notin> A"
  shows "bij_betw g A (B - {g h})"
proof -
  have inj_at: "inj_on g (insert h A)" by (fact bij_at[unfolded bij_betw_def, THEN conjunct1])
  have im_at: "g ` (insert h A) = B" by (fact bij_at[unfolded bij_betw_def, THEN conjunct2])
  have inj_small: "inj_on g A" using inj_at unfolding inj_on_def by blast
  have im_small: "g ` A = B - {g h}"
  proof (rule equalityI)
    show "g ` A \<subseteq> B - {g h}"
    proof (rule subsetI)
      fix y assume ym: "y \<in> g ` A"
      from ym obtain a where am: "a \<in> A" and ya: "y = g a" by blast
      have ai: "a \<in> insert h A" by (rule insertI2, fact am)
      have hi: "h \<in> insert h A" by (rule insertI1)
      have yi: "g a \<in> g ` (insert h A)" by (rule imageI, fact ai)
      have yb: "y \<in> B" unfolding ya by (fact yi[unfolded im_at])
      have neq_at: "y \<noteq> g h"
      proof
        assume same_at: "y = g h"
        have eq_at: "g a = g h" by (fact same_at[unfolded ya])
        have ah: "a = h" by (rule inj_onD, fact inj_at, fact eq_at, fact ai, fact hi)
        show False using am hf unfolding ah by contradiction
      qed
      show "y \<in> B - {g h}" using yb neq_at by simp
    qed
  next
    show "B - {g h} \<subseteq> g ` A"
    proof (rule subsetI)
      fix y assume ym: "y \<in> B - {g h}"
      have yi: "y \<in> g ` (insert h A)" using ym unfolding im_at by simp
      from yi obtain a where ai: "a \<in> insert h A" and ya: "y = g a" by blast
      have am: "a \<in> A" using ym ai ya by auto
      show "y \<in> g ` A" unfolding ya by (rule imageI, fact am)
    qed
  qed
  show ?thesis unfolding bij_betw_def by (rule conjI, fact inj_small, fact im_small)
qed

lemma ri_prom_world_remove_handle:
  assumes iso_at: "ri_world_iso G (H(h := Some K)) J M f g" and hf: "h \<notin> dom H"
  shows "M (g h) = Some K"
    "g h \<notin> dom (M(g h := None))"
    "(M(g h := None))(g h := Some K) = M"
    "ri_world_iso G H J (M(g h := None)) f g"
proof -
  have hm: "h \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  have decls_at: "\<forall>a\<in>dom (H(h := Some K)). M (g a) = (H(h := Some K)) a"
    by (rule ri_world_iso_parts(4), fact iso_at)
  have row_at: "M (g h) = (H(h := Some K)) h" by (rule bspec, fact decls_at, fact hm)
  have gh_at: "M (g h) = Some K" by (fact row_at[unfolded fun_upd_same])
  show "M (g h) = Some K" by (fact gh_at)
  show "g h \<notin> dom (M(g h := None))" by simp
  show "(M(g h := None))(g h := Some K) = M"
  proof (rule ext)
    fix a
    show "((M(g h := None))(g h := Some K)) a = M a"
    proof (cases "a = g h")
      case True
      show ?thesis unfolding True fun_upd_same gh_at by (rule refl)
    next
      case False
      show ?thesis using False by simp
    qed
  qed
  have bij_at: "bij_betw g (dom (H(h := Some K))) (dom M)" by (rule ri_world_iso_parts(2), fact iso_at)
  have bij_small: "bij_betw g (dom H) (dom M - {g h})"
    by (rule ri_prom_bij_delete, fact bij_at[unfolded ri_scope_dom_update], fact hf)
  have dom_eq: "dom (M(g h := None)) = dom M - {g h}" unfolding dom_def by auto
  have inj_at: "inj_on g (dom (H(h := Some K)))" by (fact bij_at[unfolded bij_betw_def, THEN conjunct1])
  show "ri_world_iso G H J (M(g h := None)) f g"
  unfolding ri_world_iso_def
  proof (intro conjI)
    show "bij_betw f (dom G) (dom J)" by (rule ri_world_iso_parts(1), fact iso_at)
    show "bij_betw g (dom H) (dom (M(g h := None)))" unfolding dom_eq by (fact bij_small)
    show "\<forall>a\<in>dom G. J (f a) = G a" by (rule ri_world_iso_parts(3), fact iso_at)
    show "\<forall>a\<in>dom H. (M(g h := None)) (g a) = H a"
    proof (rule ballI)
      fix a assume am: "a \<in> dom H"
      have an: "a \<noteq> h" using am hf by auto
      have ai: "a \<in> dom (H(h := Some K))" unfolding ri_scope_dom_update by (rule insertI2, fact am)
      have gan: "g a \<noteq> g h"
      proof
        assume eq_at: "g a = g h"
        have ah: "a = h" by (rule inj_onD, fact inj_at, fact eq_at, fact ai, fact hm)
        show False using an ah by contradiction
      qed
      have row_a: "M (g a) = (H(h := Some K)) a" by (rule bspec, fact decls_at, fact ai)
      show "(M(g h := None)) (g a) = H a" using row_a an gan by simp
    qed
  qed
qed

lemma ri_prom_world_pull:
  fixes G J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prom_at: "ri_promotion G H T n h K X U"
    and act_at: "ri_world_action G (H(h := Some K)) T J M f g U V"
    and mf: "m \<notin> dom J"
  shows "\<exists>Y. ri_world_action (G(n := Some K)) H T (J(m := Some K)) (M(g h := None)) (f(n := m)) g X Y \<and>
    ri_promotion J (M(g h := None)) T m (g h) K Y V"
proof -
  let ?L = "M(g h := None)"
  let ?j = "g h"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact prom_at)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact prom_at)
  have iso_at: "ri_world_iso G (H(h := Some K)) J M f g" by (fact act_at[unfolded ri_world_action_def, THEN conjunct1])
  have base_iso: "ri_world_iso G H J ?L f g" by (rule ri_prom_world_remove_handle(4), fact iso_at, fact hf)
  have jf: "?j \<notin> dom ?L" by simp
  have recover_at: "(?L(?j := Some K)) = M" by (rule ri_prom_world_remove_handle(3), fact iso_at, fact hf)
  have pub_iso: "ri_world_iso (G(n := Some K)) H (J(m := Some K)) ?L (f(n := m)) g"
    by (rule ri_world_iso_public_update, fact base_iso, fact nf, fact mf)
  have map_eq: "g(h := g h) = g" by (rule ext) simp
  have han_act: "ri_world_action G (H(h := Some K)) T J (?L(?j := Some K)) f (g(h := ?j)) U V"
    unfolding recover_at map_eq by (fact act_at)
  have ex_at: "\<exists>Y. ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g X Y"
    by (rule ri_world_action_total, fact pub_iso, rule ri_promotion_carriers(1), fact prom_at)
  from ex_at obtain Y where old_act: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g X Y" by (elim exE)
  have ex_prom: "\<exists>Z. ri_promotion J ?L T m ?j K Y Z"
    by (rule ri_promotion_total, fact mf, fact jf, rule ri_world_action_target, fact old_act)
  from ex_prom obtain Z where end_prom: "ri_promotion J ?L T m ?j K Y Z" by (elim exE)
  have eq_at: "V = Z" by (rule ri_promotion_world_naturality, fact prom_at, fact old_act, fact han_act, fact end_prom)
  show ?thesis by (rule exI[where x=Y], rule conjI, fact old_act, fact end_prom[unfolded eq_at[symmetric]])
qed

lemma ri_nwss_prom_world_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_world_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J M f g A B
  assume ax: "ri_world_action G (H(h := Some K)) T J M f g U A"
    and ay: "ri_world_action G (H(h := Some K)) T J M f g V B"
  have ac: "A \<in> ri_config_carrier J M T" by (rule ri_world_action_target, fact ax)
  from ac obtain c P where cp: "ri_config_rep J M T c P" unfolding ri_config_carrier_def mem_Collect_eq by blast
  have fin_at: "finite (dom J)" by (rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have atoms_at: "finite (atom ` dom J)" by (rule finite_imageI, fact fin_at)
  obtain m :: ri_name where atom_at: "atom m \<notin> atom ` dom J" by (rule obtain_at_base[OF atoms_at])
  have mf: "m \<notin> dom J" using atom_at by auto
  let ?L = "M(g h := None)"
  obtain A0 where ax0: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g X A0"
    and pa: "ri_promotion J ?L T m (g h) K A0 A"
    using ri_prom_world_pull[OF px ax mf] by (elim exE conjE)
  obtain B0 where ay0: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g Y B0"
    and pb: "ri_promotion J ?L T m (g h) K B0 B"
    using ri_prom_world_pull[OF py ay mf] by (elim exE conjE)
  have end_rel: "R (J(m := Some K)) ?L T A0 B0"
    by (rule ri_nwss_world_apply, fact family_at, fact rel_at, fact ax0, fact ay0)
  have iso_at: "ri_world_iso G (H(h := Some K)) J M f g" by (fact ax[unfolded ri_world_action_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have recover_at: "(?L(g h := Some K)) = M" by (rule ri_prom_world_remove_handle(3), fact iso_at, fact hf)
  have result_at: "ri_nwss_prom_image R J (?L(g h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact end_rel, fact pa, fact pb)
  show "ri_nwss_prom_image R J M T A B" by (fact result_at[unfolded recover_at])
qed


section \<open>NWSS Promotion Seven Fields\<close>

(* Source theory: RI_NWSS_Promotion_Seven_Fields (v1.1.0). Original body follows. *)

text \<open>Every pair of the unchanged promotion candidate satisfies the
seven fields established so far. NIn and VIn are deliberately not included
in this assertion: the input challenge squares are still required.\<close>
lemma ri_nwss_prom_image_seven_fields:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_pdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_vdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_world_at (ri_nwss_prom_image R) G J T U V"
proof -
  have four_at: "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_prom_image_four_fields, fact family_at, fact pair_at)
  have rest_at: "ri_nwss_pdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_vdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_world_at (ri_nwss_prom_image R) G J T U V"
  proof (cases "R G J T U V")
    case True
    have obs_at: "ri_nwss_obligations k R G J T U V"
      by (rule ri_nwss_parts(4), fact family_at, fact True)
    have pdis_at: "ri_nwss_pdis_at (ri_nwss_prom_image R) G J T U V"
      by (rule ri_nwss_pdis_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(6), fact obs_at)
    have vdis_at: "ri_nwss_vdis_at (ri_nwss_prom_image R) G J T U V"
      by (rule ri_nwss_vdis_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(7), fact obs_at)
    have world_at: "ri_nwss_world_at (ri_nwss_prom_image R) G J T U V"
      by (rule ri_nwss_world_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(9), fact obs_at)
    show ?thesis by (rule conjI, fact pdis_at, rule conjI, fact vdis_at, fact world_at)
  next
    case False
    have ex_at: "\<exists>H n h K X Y. J = H(h := Some K) \<and> R (G(n := Some K)) H T X Y \<and>
      ri_promotion G H T n h K X U \<and> ri_promotion G H T n h K Y V"
      using pair_at False unfolding ri_nwss_prom_image_def by blast
    from ex_at obtain H n h K X Y where jeq: "J = H(h := Some K)" and rel_at: "R (G(n := Some K)) H T X Y"
      and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V" by (elim exE conjE)
    show ?thesis unfolding jeq
      by (rule conjI, rule ri_nwss_prom_pdis_field, fact family_at, fact rel_at, fact px, fact py,
          rule conjI, rule ri_nwss_prom_vdis_field, fact family_at, fact rel_at, fact px, fact py,
          rule ri_nwss_prom_world_field, fact family_at, fact rel_at, fact px, fact py)
  qed
  show ?thesis
    by (rule conjI, fact four_at[THEN conjunct1],
        rule conjI, fact four_at[THEN conjunct2, THEN conjunct1],
        rule conjI, fact four_at[THEN conjunct2, THEN conjunct2, THEN conjunct1],
        rule conjI, fact rest_at[THEN conjunct1],
        rule conjI, fact rest_at[THEN conjunct2, THEN conjunct1],
        rule conjI, fact four_at[THEN conjunct2, THEN conjunct2, THEN conjunct2],
        fact rest_at[THEN conjunct2, THEN conjunct2])
qed

end
