theory RI_Causal_Budget_One_Tau
  imports RI_Causal_Budget_Closure
begin

lemma ri_causal_tau_field_apply:
  assumes child_obs: "ri_nwss_tau_at k R G H T X Y"
    and step_at: "ri_sem_tau k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B"
proof -
  have all_at: "\<forall>A. ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (fact child_obs[unfolded ri_nwss_tau_at_def])
  have impl_at: "ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (rule all_at[THEN spec])
  show ?thesis by (rule mp, fact impl_at, fact step_at)
qed

lemma ri_causal_prom_tau_only:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_tau_at k R (G(n := Some K)) H T X Y"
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
    using ri_causal_tau_field_apply[OF child_obs edge_old] by (elim exE conjE)
  have bc: "B0 \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_sem_tau_star_carriers(2), fact path_at)
  obtain B where pb: "ri_promotion G H T n h K B0 B" using ri_promotion_total[OF nf hf bc] by (elim exE)
  have path_new: "ri_sem_tau_star k G (H(h := Some K)) T V B"
    by (rule ri_prom_tau_star_iff[THEN iffD1], fact py, fact pb, fact path_at)
  show "\<exists>B. ri_sem_tau_star k G (H(h := Some K)) T V B \<and> R G (H(h := Some K)) T A B"
    by (rule exI[where x=B], rule conjI, fact path_new, rule ri_causal_target_prom, fact closed, fact rel_end, fact pa, fact pb)
qed

lemma ri_causal_seal_tau_only:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_tau_at k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_tau_at k R G H T U V"
  unfolding ri_nwss_tau_at_def
proof (intro allI impI)
  fix M assume st: "ri_sem_tau k G H T U M"
  from ri_seal_tau_inversion[OF sx st] obtain A where
    child: "ri_sem_tau k G (H(h := Some K)) T X A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_causal_tau_field_apply[OF child_obs child] obtain B where
    run_at: "ri_sem_tau_star k G (H(h := Some K)) T Y B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sy run_at] obtain N where
    run_new: "ri_sem_tau_star k G H T V N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "R G H T M N" by (rule ri_causal_target_seal, fact closed, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_tau_star k G H T V B \<and> R G H T M B"
    by (rule exI[where x=N], rule conjI, fact run_new, fact pair_new)
qed

lemma ri_causal_budget_word_tau:
  assumes nw: "ri_nwss k R"
    and par_at: "\<And>w G H T X Y. Suc (count_list w RICPar) \<le> b \<Longrightarrow>
      ri_cpar_image (ri_causal_word R w) G H T X Y \<Longrightarrow>
      ri_nwss_tau_at k (ri_causal_budget R b) G H T X Y"
    and le: "count_list w RICPar \<le> b" and rel: "ri_causal_word R w G H T X Y"
  shows "ri_nwss_tau_at k (ri_causal_budget R b) G H T X Y"
proof -
  have closed: "ri_causal_unary_closed (ri_causal_budget R b)" by (rule ri_causal_budget_unary)
  from le rel show ?thesis
  proof (induction w arbitrary: G H T X Y)
    case Nil
    have base_at: "R G H T X Y" by (fact Nil.prems(2)[unfolded ri_causal_word.simps])
    have child_obs: "ri_nwss_tau_at k R G H T X Y" by (rule ri_nwss_obligations_parts(1), rule ri_nwss_parts(4), fact nw, fact base_at)
    show ?case by (rule ri_nwss_tau_mono[where R=R], erule ri_causal_budget_base, fact child_obs)
  next
    case (Cons a w)
    show ?case
    proof (cases a)
      case RICPar
      have lt: "Suc (count_list w RICPar) \<le> b" using Cons.prems(1) unfolding RICPar by simp
      have rw: "ri_cpar_image (ri_causal_word R w) G H T X Y"
        by (fact Cons.prems(2)[unfolded RICPar ri_causal_word.simps])
      show ?thesis by (rule par_at, fact lt, fact rw)
    next
      case RICSym
      have le0: "count_list w RICPar \<le> b" using Cons.prems(1) unfolding RICSym by simp
      have rw: "ri_causal_word R w G H T Y X"
        by (fact Cons.prems(2)[unfolded RICSym ri_causal_word.simps ri_admin_flip_def])
      have back_at: "ri_causal_word R w G H T X Y"
      proof (rule ri_causal_word_symmetric[where R=R and w=w and G=G and H=H and T=T and X=Y and Y=X])
        fix G0 H0 T0 X0 Y0
        assume pair0: "R G0 H0 T0 X0 Y0"
        show "R G0 H0 T0 Y0 X0"
          by (rule ri_nwss_parts(3)[OF nw pair0])
      next
        show "ri_causal_word R w G H T Y X" by (rule rw)
      qed
      show ?thesis by (rule Cons.IH, fact le0, fact back_at)
    next
      case RICProm
      have le0: "count_list w RICPar \<le> b" using Cons.prems(1) unfolding RICProm by simp
      have outer_rel: "ri_causal_budget R b G H T X Y" by (rule ri_causal_budgetI, fact Cons.prems(1), fact Cons.prems(2))
      from Cons.prems(2) have cases_at: "ri_causal_word R w G H T X Y \<or>
        (\<exists>J n h K A B. H = J(h := Some K) \<and> ri_causal_word R w (G(n := Some K)) J T A B \<and>
          ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y)"
        unfolding RICProm ri_causal_word.simps ri_nwss_prom_image_def .
      from cases_at show ?thesis
      proof (rule disjE)
        assume rw: "ri_causal_word R w G H T X Y"
        show ?thesis by (rule Cons.IH, fact le0, fact rw)
      next
        assume ex: "\<exists>J n h K A B. H = J(h := Some K) \<and> ri_causal_word R w (G(n := Some K)) J T A B \<and>
          ri_promotion G J T n h K A X \<and> ri_promotion G J T n h K B Y"
        from ex obtain J n h K A B where he: "H = J(h := Some K)"
          and rw: "ri_causal_word R w (G(n := Some K)) J T A B"
          and px: "ri_promotion G J T n h K A X" and py: "ri_promotion G J T n h K B Y" by (elim exE conjE)
        have obs_at: "ri_nwss_tau_at k (ri_causal_budget R b) (G(n := Some K)) J T A B"
          by (rule Cons.IH, fact le0, fact rw)
        show ?thesis unfolding he by (rule ri_causal_prom_tau_only, fact closed, fact obs_at, fact px, fact py)
      qed
    next
      case RICSeal
      have le0: "count_list w RICPar \<le> b" using Cons.prems(1) unfolding RICSeal by simp
      have outer_rel: "ri_causal_budget R b G H T X Y" by (rule ri_causal_budgetI, fact Cons.prems(1), fact Cons.prems(2))
      from Cons.prems(2) have cases_at: "ri_causal_word R w G H T X Y \<or>
        (\<exists>h K A B. ri_causal_word R w G (H(h := Some K)) T A B \<and>
          ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y)"
        unfolding RICSeal ri_causal_word.simps ri_nwss_seal_image_def .
      from cases_at show ?thesis
      proof (rule disjE)
        assume rw: "ri_causal_word R w G H T X Y"
        show ?thesis by (rule Cons.IH, fact le0, fact rw)
      next
        assume ex: "\<exists>h K A B. ri_causal_word R w G (H(h := Some K)) T A B \<and>
          ri_handle_seal G H T h K A X \<and> ri_handle_seal G H T h K B Y"
        from ex obtain h K A B where rw: "ri_causal_word R w G (H(h := Some K)) T A B"
          and sx: "ri_handle_seal G H T h K A X" and sy: "ri_handle_seal G H T h K B Y" by (elim exE conjE)
        have obs_at: "ri_nwss_tau_at k (ri_causal_budget R b) G (H(h := Some K)) T A B"
          by (rule Cons.IH, fact le0, fact rw)
        show ?thesis by (rule ri_causal_seal_tau_only, fact closed, fact obs_at, fact sx, fact sy)
      qed
    qed
  qed
qed

text \<open>Unconditional Tau on the entire budget-one family, including
arbitrarily many unary constructors before or after CPar. This theorem
uses no visible one-layer contract.\<close>
theorem ri_causal_budget_one_tau:
  assumes nw: "ri_nwss k R" and rel: "ri_causal_budget R 1 G H T X Y"
  shows "ri_nwss_tau_at k (ri_causal_budget R 1) G H T X Y"
proof -
  have zero_nw: "ri_nwss k (ri_causal_budget R 0)" by (rule ri_causal_budget_zero_nwss, fact nw)
  from rel obtain w where le: "count_list w RICPar \<le> 1" and rw: "ri_causal_word R w G H T X Y"
    unfolding ri_causal_budget_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_causal_budget_word_tau[where w=w])
    show "ri_nwss k R" by (fact nw)
  next
    fix v J L U A B assume sl: "Suc (count_list v RICPar) \<le> 1"
      and img: "ri_cpar_image (ri_causal_word R v) J L U A B"
    have count_eq: "count_list v RICPar = 0" using sl by simp
    have im: "ri_cpar_image (ri_causal_budget R 0) J L U A B"
      by (rule ri_cpar_word_budget_image[OF img, unfolded count_eq])
    have field_at: "ri_nwss_tau_at k (ri_unary_closure (ri_cpar_image (ri_causal_budget R 0))) J L U A B"
      by (rule ri_cpar_nwss_tau_field_unary, fact zero_nw, fact im)
    show "ri_nwss_tau_at k (ri_causal_budget R 1) J L U A B"
    proof (rule ri_nwss_tau_mono[where R="ri_unary_closure (ri_cpar_image (ri_causal_budget R 0))"])
      fix J' L' U' A' B' assume r: "ri_unary_closure (ri_cpar_image (ri_causal_budget R 0)) J' L' U' A' B'"
      have rb: "ri_causal_budget R (Suc 0) J' L' U' A' B'" by (rule ri_causal_budget_par_unary, fact r)
      show "ri_causal_budget R 1 J' L' U' A' B'" using rb by simp
    next
      show "ri_nwss_tau_at k (ri_unary_closure (ri_cpar_image (ri_causal_budget R 0))) J L U A B" by (fact field_at)
    qed
  next
    show "count_list w RICPar \<le> 1" by (fact le)
    show "ri_causal_word R w G H T X Y" by (fact rw)
  qed
qed

end
