theory RI_Promotion_Binding_Lifting
  imports RI_Promotion_Name_Residual
    RI_Promotion_Handle_Residual
begin

text \<open>For each concrete binding step the two semantic residuals
are related by the already constructed promotion graph. The public
binder is fresh in the concrete environment; the handle binder is
chosen outside the enlarged handle world.\<close>
lemma ri_prom_nin_raw_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and at_c: "c h = n"
    and source_at: "ri_config_rep (G(n := Some K)) H T c P"
    and raw_at: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIANIn (ri_realize_ref c u) m L) Q"
  shows "ri_name_res_promote G H T n h K L (ri_name_res_class (G(n := Some K)) H T L m (ri_config_class ((G(n := Some K))(m := Some L)) H T c Q)) (ri_name_res_class G (H(h := Some K)) T L m (ri_config_class (G(m := Some L)) (H(h := Some K)) T c Q))"
proof -
  have label_at: "ri_action_wf (ri_chart_env (G(n := Some K)) H c) T (RIANIn (ri_realize_ref c u) m L)" by (rule ri_lts_label, fact raw_at)
  have concrete_fresh: "m \<notin> dom (ri_chart_env (G(n := Some K)) H c)" by (fact label_at[unfolded ri_action_wf.simps, THEN conjunct2])
  have fresh_at: "m \<notin> dom (G(n := Some K))" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact source_at, fact concrete_fresh)
  have neq_at: "m \<noteq> n" by (rule ri_name_res_promote_common_fresh(3), fact fresh_at)
  have body_at: "ri_config_rep ((G(n := Some K))(m := Some L)) H T c Q"
    by (rule ri_nin_endpoint, fact source_at, fact raw_at)
  have comm_at: "((G(m := Some L))(n := Some K)) = ((G(n := Some K))(m := Some L))" by (rule ri_prom_distinct_updates, fact neq_at)
  have nf_at: "n \<notin> dom (G(m := Some L))" using nf neq_at unfolding ri_scope_dom_update by auto
  have hf_at: "h \<notin> dom H" by (fact hf)
  have chart_at: "c h = n" by (fact at_c)
  have body_prom: "ri_promotion (G(m := Some L)) H T n h K (ri_config_class ((G(m := Some L))(n := Some K)) H T c Q) (ri_config_class (G(m := Some L)) (H(h := Some K)) T c Q)"
    by (rule ri_promotionI, fact nf_at, fact hf_at, fact chart_at, fact body_at[unfolded comm_at[symmetric]])
  show ?thesis by (rule ri_name_res_promoteI, fact fresh_at, fact body_prom[unfolded comm_at])
qed

lemma ri_prom_nin_res_step_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes source_prom: "ri_promotion G H T n h K X U"
    and residual_prom: "ri_name_res_promote G H T n h K L C D"
    and ref_at: "u \<in> ri_refs (G(n := Some K)) H"
  shows "ri_nin_res_step k (G(n := Some K)) H T X u L C \<longleftrightarrow>
    ri_nin_res_step k G (H(h := Some K)) T U (ri_prom_ref n h u) L D"
proof -
  from source_prom obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and at_c: "c h = n"
    and source_at: "ri_config_rep (G(n := Some K)) H T c P"
    and xeq: "X = ri_config_class (G(n := Some K)) H T c P"
    and ueq: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have target_at: "ri_config_rep G (H(h := Some K)) T c P" by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact at_c, fact source_at)
  have ref_target: "ri_prom_ref n h u \<in> ri_refs G (H(h := Some K))" by (rule ri_prom_ref_mem[THEN iffD2], fact nf, fact hf, fact ref_at)
  show ?thesis
  proof (rule iffI)
    assume step_at: "ri_nin_res_step k (G(n := Some K)) H T X u L C"
    have ex_at: "\<exists>m Q. ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIANIn (ri_realize_ref c u) m L) Q \<and> C = ri_name_res_class (G(n := Some K)) H T L m (ri_config_class ((G(n := Some K))(m := Some L)) H T c Q)"
      by (rule ri_nin_res_step_rep[THEN iffD1], fact source_at, fact ref_at, fact step_at[unfolded xeq])
    from ex_at obtain m Q where raw_first: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIANIn (ri_realize_ref c u) m L) Q" and class_at: "C = ri_name_res_class (G(n := Some K)) H T L m (ri_config_class ((G(n := Some K))(m := Some L)) H T c Q)" by (elim exE conjE)
    have raw_second: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIANIn (ri_realize_ref c (ri_prom_ref n h u)) m L) Q"
      by (rule ri_prom_nin_raw_iff[THEN iffD1], fact nf, fact hf, fact at_c, rule ri_config_rep_chart, fact source_at, fact raw_first)
    have residual_at: "ri_name_res_promote G H T n h K L (ri_name_res_class (G(n := Some K)) H T L m (ri_config_class ((G(n := Some K))(m := Some L)) H T c Q)) (ri_name_res_class G (H(h := Some K)) T L m (ri_config_class (G(m := Some L)) (H(h := Some K)) T c Q))"
      by (rule ri_prom_nin_raw_residual, fact nf, fact hf, fact at_c, fact source_at, fact raw_first)
    have aligned_at: "ri_name_res_promote G H T n h K L C (ri_name_res_class G (H(h := Some K)) T L m (ri_config_class (G(m := Some L)) (H(h := Some K)) T c Q))"
      unfolding class_at by (fact residual_at)
    have eq_at: "D = ri_name_res_class G (H(h := Some K)) T L m (ri_config_class (G(m := Some L)) (H(h := Some K)) T c Q)"
      by (rule ri_name_res_promote_unique, fact residual_prom, fact aligned_at)
    show "ri_nin_res_step k G (H(h := Some K)) T U (ri_prom_ref n h u) L D" unfolding ueq eq_at
      by (rule ri_nin_res_step_rep[THEN iffD2], fact target_at, fact ref_target, rule exI[where x=m], rule exI[where x=Q], rule conjI, fact raw_second, rule refl)
  next
    assume step_at: "ri_nin_res_step k G (H(h := Some K)) T U (ri_prom_ref n h u) L D"
    have ex_at: "\<exists>m Q. ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIANIn (ri_realize_ref c (ri_prom_ref n h u)) m L) Q \<and> D = ri_name_res_class G (H(h := Some K)) T L m (ri_config_class (G(m := Some L)) (H(h := Some K)) T c Q)"
      by (rule ri_nin_res_step_rep[THEN iffD1], fact target_at, fact ref_target, fact step_at[unfolded ueq])
    from ex_at obtain m Q where raw_first: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIANIn (ri_realize_ref c (ri_prom_ref n h u)) m L) Q" and class_at: "D = ri_name_res_class G (H(h := Some K)) T L m (ri_config_class (G(m := Some L)) (H(h := Some K)) T c Q)" by (elim exE conjE)
    have raw_second: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIANIn (ri_realize_ref c u) m L) Q"
      by (rule ri_prom_nin_raw_iff[THEN iffD2], fact nf, fact hf, fact at_c, rule ri_config_rep_chart, fact source_at, fact raw_first)
    have residual_at: "ri_name_res_promote G H T n h K L (ri_name_res_class (G(n := Some K)) H T L m (ri_config_class ((G(n := Some K))(m := Some L)) H T c Q)) (ri_name_res_class G (H(h := Some K)) T L m (ri_config_class (G(m := Some L)) (H(h := Some K)) T c Q))"
      by (rule ri_prom_nin_raw_residual, fact nf, fact hf, fact at_c, fact source_at, fact raw_second)
    have aligned_at: "ri_name_res_promote G H T n h K L (ri_name_res_class (G(n := Some K)) H T L m (ri_config_class ((G(n := Some K))(m := Some L)) H T c Q)) D"
      unfolding class_at by (fact residual_at)
    have eq_at: "C = ri_name_res_class (G(n := Some K)) H T L m (ri_config_class ((G(n := Some K))(m := Some L)) H T c Q)"
      by (rule ri_name_res_promote_injective, fact residual_prom, fact aligned_at)
    show "ri_nin_res_step k (G(n := Some K)) H T X u L C" unfolding xeq eq_at
      by (rule ri_nin_res_step_rep[THEN iffD2], fact source_at, fact ref_at, rule exI[where x=m], rule exI[where x=Q], rule conjI, fact raw_second, rule refl)
  qed
qed

lemma ri_prom_bout_raw_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and at_c: "c h = n"
    and source_at: "ri_config_rep (G(n := Some K)) H T c P"
    and raw_at: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIABOut (ri_realize_ref c u) m L) Q"
    and fresh_at: "a \<notin> dom (H(h := Some K))"
  shows "ri_handle_res_promote G H T n h K L (ri_handle_res_class (G(n := Some K)) H T L a (ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q)) (ri_handle_res_class G (H(h := Some K)) T L a (ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q))"
proof -
  have neq_at: "a \<noteq> h" by (rule ri_handle_res_promote_common_fresh(3), fact fresh_at)
  have body_at: "ri_config_rep (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q"
    by (rule ri_bout_endpoint, fact source_at, rule ri_handle_res_promote_common_fresh(1), fact fresh_at, fact raw_at)
  have comm_at: "((H(a := Some L))(h := Some K)) = ((H(h := Some K))(a := Some L))" by (rule ri_prom_distinct_updates, fact neq_at)
  have nf_at: "n \<notin> dom G" by (fact nf)
  have hf_at: "h \<notin> dom (H(a := Some L))" using hf neq_at unfolding ri_scope_dom_update by auto
  have chart_at: "(c(a := m)) h = n" using at_c neq_at by simp
  have body_prom: "ri_promotion G (H(a := Some L)) T n h K (ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q) (ri_config_class G ((H(a := Some L))(h := Some K)) T (c(a := m)) Q)"
    by (rule ri_promotionI, fact nf_at, fact hf_at, fact chart_at, fact body_at)
  show ?thesis by (rule ri_handle_res_promoteI, fact fresh_at, fact body_prom[unfolded comm_at])
qed

lemma ri_prom_bout_res_step_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes source_prom: "ri_promotion G H T n h K X U"
    and residual_prom: "ri_handle_res_promote G H T n h K L C D"
    and ref_at: "u \<in> ri_refs (G(n := Some K)) H"
  shows "ri_bout_res_step k (G(n := Some K)) H T X u L C \<longleftrightarrow>
    ri_bout_res_step k G (H(h := Some K)) T U (ri_prom_ref n h u) L D"
proof -
  from source_prom obtain c P where nf: "n \<notin> dom G" and hf: "h \<notin> dom H" and at_c: "c h = n"
    and source_at: "ri_config_rep (G(n := Some K)) H T c P"
    and xeq: "X = ri_config_class (G(n := Some K)) H T c P"
    and ueq: "U = ri_config_class G (H(h := Some K)) T c P"
    unfolding ri_promotion_def by (elim conjE exE)
  have target_at: "ri_config_rep G (H(h := Some K)) T c P" by (rule ri_prom_rep_iff[THEN iffD1], fact nf, fact hf, fact at_c, fact source_at)
  have ref_target: "ri_prom_ref n h u \<in> ri_refs G (H(h := Some K))" by (rule ri_prom_ref_mem[THEN iffD2], fact nf, fact hf, fact ref_at)
  from residual_prom obtain a Y V where fresh_at: "a \<notin> dom (H(h := Some K))"
    unfolding ri_handle_res_promote_def by (elim exE conjE)
  have fresh_source: "a \<notin> dom H" by (rule ri_handle_res_promote_common_fresh(1), fact fresh_at)
  show ?thesis
  proof (rule iffI)
    assume step_at: "ri_bout_res_step k (G(n := Some K)) H T X u L C"
    have ex_at: "\<exists>m Q. ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIABOut (ri_realize_ref c u) m L) Q \<and> C = ri_handle_res_class (G(n := Some K)) H T L a (ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q)"
      by (rule ri_bout_res_step_rep[THEN iffD1], fact source_at, fact ref_at, fact fresh_source, fact step_at[unfolded xeq])
    from ex_at obtain m Q where raw_first: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIABOut (ri_realize_ref c u) m L) Q" and class_at: "C = ri_handle_res_class (G(n := Some K)) H T L a (ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q)" by (elim exE conjE)
    have raw_second: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIABOut (ri_realize_ref c (ri_prom_ref n h u)) m L) Q"
      by (rule ri_prom_bout_raw_iff[THEN iffD1], fact nf, fact hf, fact at_c, rule ri_config_rep_chart, fact source_at, fact raw_first)
    have residual_at: "ri_handle_res_promote G H T n h K L (ri_handle_res_class (G(n := Some K)) H T L a (ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q)) (ri_handle_res_class G (H(h := Some K)) T L a (ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q))"
      by (rule ri_prom_bout_raw_residual, fact nf, fact hf, fact at_c, fact source_at, fact raw_first, fact fresh_at)
    have aligned_at: "ri_handle_res_promote G H T n h K L C (ri_handle_res_class G (H(h := Some K)) T L a (ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q))"
      unfolding class_at by (fact residual_at)
    have eq_at: "D = ri_handle_res_class G (H(h := Some K)) T L a (ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q)"
      by (rule ri_handle_res_promote_unique, fact residual_prom, fact aligned_at)
    show "ri_bout_res_step k G (H(h := Some K)) T U (ri_prom_ref n h u) L D" unfolding ueq eq_at
      by (rule ri_bout_res_step_rep[THEN iffD2], fact target_at, fact ref_target, fact fresh_at, rule exI[where x=m], rule exI[where x=Q], rule conjI, fact raw_second, rule refl)
  next
    assume step_at: "ri_bout_res_step k G (H(h := Some K)) T U (ri_prom_ref n h u) L D"
    have ex_at: "\<exists>m Q. ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIABOut (ri_realize_ref c (ri_prom_ref n h u)) m L) Q \<and> D = ri_handle_res_class G (H(h := Some K)) T L a (ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q)"
      by (rule ri_bout_res_step_rep[THEN iffD1], fact target_at, fact ref_target, fact fresh_at, fact step_at[unfolded ueq])
    from ex_at obtain m Q where raw_first: "ri_lts k (ri_chart_env G (H(h := Some K)) c) T P (RIABOut (ri_realize_ref c (ri_prom_ref n h u)) m L) Q" and class_at: "D = ri_handle_res_class G (H(h := Some K)) T L a (ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q)" by (elim exE conjE)
    have raw_second: "ri_lts k (ri_chart_env (G(n := Some K)) H c) T P (RIABOut (ri_realize_ref c u) m L) Q"
      by (rule ri_prom_bout_raw_iff[THEN iffD2], fact nf, fact hf, fact at_c, rule ri_config_rep_chart, fact source_at, fact raw_first)
    have residual_at: "ri_handle_res_promote G H T n h K L (ri_handle_res_class (G(n := Some K)) H T L a (ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q)) (ri_handle_res_class G (H(h := Some K)) T L a (ri_config_class G ((H(h := Some K))(a := Some L)) T (c(a := m)) Q))"
      by (rule ri_prom_bout_raw_residual, fact nf, fact hf, fact at_c, fact source_at, fact raw_second, fact fresh_at)
    have aligned_at: "ri_handle_res_promote G H T n h K L (ri_handle_res_class (G(n := Some K)) H T L a (ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q)) D"
      unfolding class_at by (fact residual_at)
    have eq_at: "C = ri_handle_res_class (G(n := Some K)) H T L a (ri_config_class (G(n := Some K)) (H(a := Some L)) T (c(a := m)) Q)"
      by (rule ri_handle_res_promote_injective, fact residual_prom, fact aligned_at)
    show "ri_bout_res_step k (G(n := Some K)) H T X u L C" unfolding xeq eq_at
      by (rule ri_bout_res_step_rep[THEN iffD2], fact source_at, fact ref_at, fact fresh_source, rule exI[where x=m], rule exI[where x=Q], rule conjI, fact raw_second, rule refl)
  qed
qed

end
