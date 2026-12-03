theory RI_Causal_Local_Promotion
  imports RI_Causal_Local_Progress
begin

lemma ri_causal_local_prom_tau:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_tau_at k R G (H(h := Some K)) T U V"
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
    using ri_causal_local_tau_match[OF child_obs edge_old] by (elim exE conjE)
  have bc: "B0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
  obtain B where pb: "ri_promotion G H T n h K B0 B" using ri_promotion_total[OF nf hf bc] by (elim exE)
  have path_new: "ri_sem_tau_star k G (H(h := Some K)) T V B"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact py, fact pb, fact path_at)
  show "\<exists>B. ri_sem_tau_star k G (H(h := Some K)) T V B \<and> R G (H(h := Some K)) T A B"
    by (rule exI[where x=B], rule conjI, fact path_new, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pb)
qed

lemma ri_causal_local_prom_out:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_out_at k R G (H(h := Some K)) T U V"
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
    using ri_causal_local_out_match[OF child_obs lab_old edge_old] by (elim exE conjE)
  have ex_at: "\<exists>B. ri_sem_weak_out k G (H(h := Some K)) T V (ri_prom_nb n h ?b) B \<and> ri_promotion G H T n h K B0 B"
    by (rule ri_prom_weak_out_forward, fact py, fact weak_at)
  from ex_at obtain B where weak_new: "ri_sem_weak_out k G (H(h := Some K)) T V l B" and pb: "ri_promotion G H T n h K B0 B"
    unfolding ri_prom_nb_invol by (elim exE conjE)
  show "\<exists>B. ri_sem_weak_out k G (H(h := Some K)) T V l B \<and> R G (H(h := Some K)) T A B"
    by (rule exI[where x=B], rule conjI, fact weak_new, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pb)
qed

lemma ri_causal_local_prom_bout:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_bout_at k R G (H(h := Some K)) T U V"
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
    using ri_causal_local_bout_match[OF child_obs edge_old af] by (elim exE conjE)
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
  have pair_new: "R G ((H(h := Some K))(a := Some L)) T A B" unfolding comm_at[symmetric]
    by (rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pb)
  show "\<exists>D A B. ri_weak_bout_res k G (H(h := Some K)) T V u L D \<and>
    ri_handle_res_open G (H(h := Some K)) T L C a A \<and> ri_handle_res_open G (H(h := Some K)) T L D a B \<and>
    R G ((H(h := Some K))(a := Some L)) T A B"
    by (rule exI[where x="?D"], rule exI[where x=A], rule exI[where x=B], rule conjI, fact weak_res,
        rule conjI, fact oa_new, rule conjI, fact ob_new, fact pair_new)
qed

lemma ri_causal_local_prom_nin:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_nin_at k R G (H(h := Some K)) T U V"
proof (unfold ri_nwss_nin_at_def, intro allI impI)
  fix u L D assume edge_at: "ri_nin_res_step k G (H(h := Some K)) T U u L D"
  let ?s = "ri_prom_ref n h u"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have dc: "D \<in> ri_name_res_carrier G (H(h := Some K)) T L" by (rule ri_nin_res_step_target, fact edge_at)
  obtain C where pc: "ri_name_res_promote G H T n h K L C D"
    using ri_name_res_promote_surjective[OF nf hf dc] by (elim exE)
  have um: "u \<in> ri_refs G (H(h := Some K))" by (fact edge_at[unfolded ri_nin_res_step_def, THEN conjunct1])
  have ref_eq: "(ri_prom_ref n h ?s \<in> ri_refs G (H(h := Some K))) = (?s \<in> ri_refs (G(n := Some K)) H)"
    by (rule ri_prom_ref_mem, fact nf, fact hf)
  have sm: "?s \<in> ri_refs (G(n := Some K)) H" by (rule ref_eq[unfolded ri_prom_ref_invol, THEN iffD1], fact um)
  have step_iff: "ri_nin_res_step k (G(n := Some K)) H T X ?s L C \<longleftrightarrow>
      ri_nin_res_step k G (H(h := Some K)) T U (ri_prom_ref n h ?s) L D"
    by (rule ri_prom_nin_res_step_iff, fact px, fact pc, fact sm)
  have old_step: "ri_nin_res_step k (G(n := Some K)) H T X ?s L C"
    by (rule step_iff[unfolded ri_prom_ref_invol, THEN iffD2], fact edge_at)
  have nin_at: "ri_nwss_nin_at k R (G(n := Some K)) H T X Y" by (rule ri_nwss_obligations_parts(2), fact child_obs)
  have matches_at: "(\<forall>w. ri_ref_kind (G(n := Some K)) H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res (G(n := Some K)) H T L w C A \<and>
        ri_known_challenge (G(n := Some K)) H T ?s w L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z)) \<and>
      (\<forall>d. d \<notin> dom (G(n := Some K)) \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive (G(n := Some K)) H T L C A \<and>
        ri_fresh_challenge (G(n := Some K)) H T ?s d L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z))"
    using nin_at old_step unfolding ri_nwss_nin_at_def by blast
  show "(\<forall>w. ri_ref_kind G (H(h := Some K)) w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z)) \<and>
      (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z))"
  proof (rule conjI)
    show "\<forall>w. ri_ref_kind G (H(h := Some K)) w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z)"
    proof (intro allI impI)
      fix w assume kind_at: "ri_ref_kind G (H(h := Some K)) w = Some L"
      let ?t = "ri_prom_ref n h w"
      have kind_eq: "ri_ref_kind G (H(h := Some K)) (ri_prom_ref n h ?t) = ri_ref_kind (G(n := Some K)) H ?t"
        by (rule ri_prom_ref_kind, fact nf, fact hf)
      have kind_old: "ri_ref_kind (G(n := Some K)) H ?t = Some L"
        by (rule trans, fact kind_eq[unfolded ri_prom_ref_invol, symmetric], fact kind_at)
      have ex_at: "\<exists>A B Z. ri_known_receive_res (G(n := Some K)) H T L ?t C A \<and>
        ri_known_challenge (G(n := Some K)) H T ?s ?t L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z"
        using matches_at kind_old by blast
      from ex_at obtain A0 B0 Z0 where recv_at: "ri_known_receive_res (G(n := Some K)) H T L ?t C A0"
        and ch_at: "ri_known_challenge (G(n := Some K)) H T ?s ?t L Y B0"
        and path_at: "ri_sem_tau_star k (G(n := Some K)) H T B0 Z0" and rel_end: "R (G(n := Some K)) H T A0 Z0"
        by (elim exE conjE)
      have recv_ex: "\<exists>A. ri_known_receive_res G (H(h := Some K)) T L (ri_prom_ref n h ?t) D A \<and> ri_promotion G H T n h K A0 A"
        by (rule ri_prom_known_receive_forward, fact pc, fact recv_at)
      from recv_ex obtain A where new_recv: "ri_known_receive_res G (H(h := Some K)) T L w D A" and pa: "ri_promotion G H T n h K A0 A"
        unfolding ri_prom_ref_invol by (elim exE conjE)
      have ch_ex: "\<exists>B. ri_known_challenge G (H(h := Some K)) T (ri_prom_ref n h ?s) (ri_prom_ref n h ?t) L V B \<and> ri_promotion G H T n h K B0 B"
        by (rule ri_prom_known_challenge_forward, fact py, fact ch_at)
      from ch_ex obtain B where new_ch: "ri_known_challenge G (H(h := Some K)) T u w L V B" and pb: "ri_promotion G H T n h K B0 B"
        unfolding ri_prom_ref_invol by (elim exE conjE)
      have zc: "Z0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
      obtain Z where pz: "ri_promotion G H T n h K Z0 Z" using ri_promotion_total[OF nf hf zc] by (elim exE)
      have new_path: "ri_sem_tau_star k G (H(h := Some K)) T B Z"
        by (rule ri_prom_tau_star_iff[THEN iffD1], fact pb, fact pz, fact path_at)
      show "\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z"
        by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact new_recv, rule conjI, fact new_ch,
            rule conjI, fact new_path, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pz)
    qed
  next
    show "\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z)"
    proof (intro allI impI)
      fix d assume df: "d \<notin> dom G"
      from py obtain c P where cp: "ri_config_rep (G(n := Some K)) H T c P" and norm_at: "c h = n"
        and yy: "Y = ri_config_class (G(n := Some K)) H T c P" unfolding ri_promotion_def by (elim exE conjE)
      have fin_at: "finite (dom (ri_chart_env (G(n := Some K)) H c))"
        by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_config_rep_proc, fact cp)
      have atoms_at: "finite (atom ` dom (ri_chart_env (G(n := Some K)) H c))" by (rule finite_imageI, fact fin_at)
      obtain e :: ri_name where atom_at: "atom e \<notin> atom ` dom (ri_chart_env (G(n := Some K)) H c)"
        by (rule obtain_at_base[OF atoms_at])
      have ef: "e \<notin> dom (ri_chart_env (G(n := Some K)) H c)" using atom_at by auto
      have ef_pub: "e \<notin> dom (G(n := Some K))" by (rule ri_chart_fresh_decl(1), rule ri_config_rep_chart, fact cp, fact ef)
      have ex_at: "\<exists>A B Z. ri_fresh_receive (G(n := Some K)) H T L C A \<and>
        ri_fresh_challenge (G(n := Some K)) H T ?s e L Y B \<and> ri_sem_tau_star k (G(n := Some K)) H T B Z \<and> R (G(n := Some K)) H T A Z"
        using matches_at ef_pub by blast
      from ex_at obtain A0 B0 Z0 where recv_at: "ri_fresh_receive (G(n := Some K)) H T L C A0"
        and ch_at: "ri_fresh_challenge (G(n := Some K)) H T ?s e L Y B0"
        and path_at: "ri_sem_tau_star k (G(n := Some K)) H T B0 Z0" and rel_end: "R (G(n := Some K)) H T A0 Z0"
        by (elim exE conjE)
      have recv_ex: "\<exists>A. ri_fresh_receive G (H(h := Some K)) T L D A \<and> ri_promotion G H T n h K A0 A"
        by (rule ri_prom_fresh_receive_forward, fact pc, fact recv_at)
      from recv_ex obtain A where new_recv: "ri_fresh_receive G (H(h := Some K)) T L D A" and pa: "ri_promotion G H T n h K A0 A"
        by (elim exE conjE)
      have ch_ex: "\<exists>B. ri_fresh_challenge G (H(h := Some K)) T (ri_prom_ref n h ?s) e L V B \<and> ri_promotion G H T n h K B0 B"
        by (rule ri_prom_fresh_challenge_forward_at, fact py, fact cp, fact norm_at, fact yy, fact ef, fact ch_at)
      from ch_ex obtain B where new_ch: "ri_fresh_challenge G (H(h := Some K)) T u e L V B" and pb: "ri_promotion G H T n h K B0 B"
        unfolding ri_prom_ref_invol by (elim exE conjE)
      have vc: "V \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_promotion_carriers(2), fact py)
      have chan_at: "ri_ref_kind G (H(h := Some K)) u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact edge_at)
      have d_ex: "\<exists>!B'. ri_fresh_challenge G (H(h := Some K)) T u d L V B'"
        by (rule ri_fresh_challenge_exists_unique, fact vc, fact chan_at, fact df)
      from d_ex obtain B' where d_ch: "ri_fresh_challenge G (H(h := Some K)) T u d L V B'" by (elim ex1E)
      have eq_at: "B' = B" by (rule ri_fresh_challenge_index_equal, fact vc, fact d_ch, fact new_ch)
      have new_d: "ri_fresh_challenge G (H(h := Some K)) T u d L V B" by (fact d_ch[unfolded eq_at])
      have zc: "Z0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
      obtain Z where pz: "ri_promotion G H T n h K Z0 Z" using ri_promotion_total[OF nf hf zc] by (elim exE)
      have new_path: "ri_sem_tau_star k G (H(h := Some K)) T B Z"
        by (rule ri_prom_tau_star_iff[THEN iffD1], fact pb, fact pz, fact path_at)
      show "\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        R G (H(h := Some K)) T A Z"
        by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact new_recv, rule conjI, fact new_d,
            rule conjI, fact new_path, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pz)
    qed
  qed
qed

lemma ri_causal_local_prom_vin:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_vin_at k R G (H(h := Some K)) T U V"
proof (unfold ri_nwss_vin_at_def, intro allI impI)
  fix d A v
  assume edge_at: "ri_sem_demand_class_step k G (H(h := Some K)) T U d A"
    and pay_at: "ri_sem_supply_ok G (H(h := Some K)) T d v"
  let ?e = "ri_prom_demand n h d"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have dem_new: "ri_sem_demand_ok G (H(h := Some K)) T d"
    by (fact edge_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have ok_iff: "ri_sem_demand_ok G (H(h := Some K)) T (ri_prom_demand n h ?e) \<longleftrightarrow>
      ri_sem_demand_ok (G(n := Some K)) H T ?e"
    by (rule ri_prom_demand_ok_iff, fact nf, fact hf)
  have dem_old: "ri_sem_demand_ok (G(n := Some K)) H T ?e"
    by (rule ok_iff[unfolded ri_prom_demand_invol, THEN iffD1], fact dem_new)
  have pay_iff: "ri_sem_supply_ok G (H(h := Some K)) T (ri_prom_demand n h ?e) v \<longleftrightarrow>
      ri_sem_supply_ok (G(n := Some K)) H T ?e v"
    by (rule ri_prom_supply_iff, fact nf, fact hf)
  have pay_old: "ri_sem_supply_ok (G(n := Some K)) H T ?e v"
    by (rule pay_iff[unfolded ri_prom_demand_invol, THEN iffD1], fact pay_at)
  have tgt_eq: "ri_sem_demand_target G (H(h := Some K)) T d = ri_sem_demand_target (G(n := Some K)) H T ?e"
  proof -
    have eq_at: "ri_sem_demand_target G (H(h := Some K)) T (ri_prom_demand n h ?e) = ri_sem_demand_target (G(n := Some K)) H T ?e"
      by (rule ri_prom_demand_target, fact nf, fact hf)
    show ?thesis by (fact eq_at[unfolded ri_prom_demand_invol])
  qed
  have nb_at: "ri_nb_class_step k G (H(h := Some K)) T U (RISNDemand d) A"
    by (rule ri_nb_class_demand_agrees[THEN iffD2], fact edge_at)
  have ac: "A \<in> ri_config_carrier G (H(h := Some K)) (ri_sem_demand_target (G(n := Some K)) H T ?e)"
    by (fact ri_nb_class_carriers(2)[OF nb_at, unfolded ri_nb_target.simps tgt_eq])
  obtain A0 where pa: "ri_promotion G H (ri_sem_demand_target (G(n := Some K)) H T ?e) n h K A0 A"
    using ri_promotion_surjective[OF nf hf ac] by (elim exE)
  have step_iff: "ri_sem_demand_class_step k (G(n := Some K)) H T X ?e A0 \<longleftrightarrow>
      ri_sem_demand_class_step k G (H(h := Some K)) T U (ri_prom_demand n h ?e) A"
    by (rule ri_prom_fixed_demand_step_iff, fact px, fact pa, fact dem_old)
  have old_step: "ri_sem_demand_class_step k (G(n := Some K)) H T X ?e A0"
    by (rule step_iff[unfolded ri_prom_demand_invol, THEN iffD2], fact edge_at)
  have vin_at: "ri_nwss_vin_at k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_obligations_parts(3), fact child_obs)
  have ex_at: "\<exists>B C Z. ri_sem_discharge (G(n := Some K)) H T ?e v A0 B \<and>
      ri_demand_challenge (G(n := Some K)) H T ?e v Y C \<and>
      ri_sem_tau_star k (G(n := Some K)) H T C Z \<and> R (G(n := Some K)) H T B Z"
    using vin_at old_step pay_old unfolding ri_nwss_vin_at_def by blast
  from ex_at obtain B0 C0 Z0 where dis_at: "ri_sem_discharge (G(n := Some K)) H T ?e v A0 B0"
    and ch_at: "ri_demand_challenge (G(n := Some K)) H T ?e v Y C0"
    and path_at: "ri_sem_tau_star k (G(n := Some K)) H T C0 Z0"
    and rel_end: "R (G(n := Some K)) H T B0 Z0" by (elim exE conjE)
  have dis_ex: "\<exists>B. ri_sem_discharge G (H(h := Some K)) T (ri_prom_demand n h ?e) v A B \<and>
      ri_promotion G H T n h K B0 B"
    by (rule ri_prom_demand_discharge_forward, fact pa, fact dis_at)
  from dis_ex obtain B where new_dis: "ri_sem_discharge G (H(h := Some K)) T d v A B"
    and pb: "ri_promotion G H T n h K B0 B" unfolding ri_prom_demand_invol by (elim exE conjE)
  have ch_ex: "\<exists>C. ri_demand_challenge G (H(h := Some K)) T (ri_prom_demand n h ?e) v V C \<and>
      ri_promotion G H T n h K C0 C"
    by (rule ri_prom_demand_challenge_forward, fact py, fact ch_at)
  from ch_ex obtain C where new_ch: "ri_demand_challenge G (H(h := Some K)) T d v V C"
    and pc: "ri_promotion G H T n h K C0 C" unfolding ri_prom_demand_invol by (elim exE conjE)
  have zc: "Z0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
  obtain Z where pz: "ri_promotion G H T n h K Z0 Z" using ri_promotion_total[OF nf hf zc] by (elim exE)
  have new_path: "ri_sem_tau_star k G (H(h := Some K)) T C Z"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact pc, fact pz, fact path_at)
  show "\<exists>B C Z. ri_sem_discharge G (H(h := Some K)) T d v A B \<and>
      ri_demand_challenge G (H(h := Some K)) T d v V C \<and>
      ri_sem_tau_star k G (H(h := Some K)) T C Z \<and> R G (H(h := Some K)) T B Z"
    by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact new_dis,
        rule conjI, fact new_ch, rule conjI, fact new_path, rule ri_causal_target_prom, fact closed, fact rel_end, fact pb, fact pz)
qed


end
