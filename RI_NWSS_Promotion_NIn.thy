theory RI_NWSS_Promotion_NIn
  imports RI_Promotion_Fresh_Challenge
begin

lemma ri_nwss_prom_nin_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_nin_at k (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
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
  have obs_at: "ri_nwss_obligations k R (G(n := Some K)) H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have nin_at: "ri_nwss_nin_at k R (G(n := Some K)) H T X Y" by (rule ri_nwss_obligations_parts(2), fact obs_at)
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
        ri_nwss_prom_image R G (H(h := Some K)) T A Z)) \<and>
      (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        ri_nwss_prom_image R G (H(h := Some K)) T A Z))"
  proof (rule conjI)
    show "\<forall>w. ri_ref_kind G (H(h := Some K)) w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G (H(h := Some K)) T L w D A \<and>
        ri_known_challenge G (H(h := Some K)) T u w L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        ri_nwss_prom_image R G (H(h := Some K)) T A Z)"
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
        ri_nwss_prom_image R G (H(h := Some K)) T A Z"
        by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact new_recv, rule conjI, fact new_ch,
            rule conjI, fact new_path, rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pz)
    qed
  next
    show "\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G (H(h := Some K)) T L D A \<and>
        ri_fresh_challenge G (H(h := Some K)) T u d L V B \<and> ri_sem_tau_star k G (H(h := Some K)) T B Z \<and>
        ri_nwss_prom_image R G (H(h := Some K)) T A Z)"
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
        ri_nwss_prom_image R G (H(h := Some K)) T A Z"
        by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact new_recv, rule conjI, fact new_d,
            rule conjI, fact new_path, rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pz)
    qed
  qed
qed

lemma ri_nwss_prom_image_nin:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_nin_at k (ri_nwss_prom_image R) G J T U V"
proof (cases "R G J T U V")
  case True
  have obs_at: "ri_nwss_obligations k R G J T U V" by (rule ri_nwss_parts(4), fact family_at, fact True)
  show ?thesis by (rule ri_nwss_nin_mono, rule ri_nwss_prom_image_includes, assumption,
      rule ri_nwss_obligations_parts(2), fact obs_at)
next
  case False
  have ex_at: "\<exists>H n h K X Y. J = H(h := Some K) \<and> R (G(n := Some K)) H T X Y \<and>
      ri_promotion G H T n h K X U \<and> ri_promotion G H T n h K Y V"
    using pair_at False unfolding ri_nwss_prom_image_def by blast
  from ex_at obtain H n h K X Y where jeq: "J = H(h := Some K)" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V" by (elim exE conjE)
  show ?thesis unfolding jeq by (rule ri_nwss_prom_nin_field, fact family_at, fact rel_at, fact px, fact py)
qed

end
