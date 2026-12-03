theory RI_Causal_Budget_Induction
  imports RI_Causal_Parallel_Budget
begin

text \<open>Local child obligations suffice for unary matching. The
endpoint family is already administratively and syntactically closed;
we do NOT assume it is NWSS.\<close>
lemma ri_causal_local_prom_obligations:
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
    and outer_rel: "R G (H(h := Some K)) T U V"
  shows "ri_nwss_obligations k R G (H(h := Some K)) T U V"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_tau, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_nin_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_nin, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_vin_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_vin, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_out_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_out, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_bout_at k R G (H(h := Some K)) T U V"
    by (rule ri_causal_local_prom_bout, fact closed, fact child_obs, fact px, fact py)
  show "ri_nwss_pdis_at R G (H(h := Some K)) T U V" by (rule ri_admin_parts(3), fact adm, fact outer_rel)
  show "ri_nwss_vdis_at R G (H(h := Some K)) T U V" by (rule ri_admin_parts(4), fact adm, fact outer_rel)
  show "ri_nwss_mon_at R G (H(h := Some K)) T U V" by (rule ri_admin_parts(5), fact adm, fact outer_rel)
  show "ri_nwss_world_at R G (H(h := Some K)) T U V" by (rule ri_admin_parts(6), fact adm, fact outer_rel)
qed

lemma ri_causal_local_seal_obligations:
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
    and outer_rel: "R G H T U V"
  shows "ri_nwss_obligations k R G H T U V"
proof (rule ri_nwss_obligationsI)
  show "ri_nwss_tau_at k R G H T U V"
    by (rule ri_causal_local_seal_tau, fact closed, fact child_obs, fact sx, fact sy)
  show "ri_nwss_nin_at k R G H T U V"
    by (rule ri_causal_local_seal_nin, fact closed, fact child_obs, fact sx, fact sy)
  show "ri_nwss_vin_at k R G H T U V"
    by (rule ri_causal_local_seal_vin, fact closed, fact child_obs, fact sx, fact sy)
  show "ri_nwss_out_at k R G H T U V"
    by (rule ri_causal_local_seal_out, fact closed, fact child_obs, fact sx, fact sy)
  show "ri_nwss_bout_at k R G H T U V"
    by (rule ri_causal_local_seal_bout, fact closed, fact adm, fact child_obs, fact sx, fact sy)
  show "ri_nwss_pdis_at R G H T U V" by (rule ri_admin_parts(3), fact adm, fact outer_rel)
  show "ri_nwss_vdis_at R G H T U V" by (rule ri_admin_parts(4), fact adm, fact outer_rel)
  show "ri_nwss_mon_at R G H T U V" by (rule ri_admin_parts(5), fact adm, fact outer_rel)
  show "ri_nwss_world_at R G H T U V" by (rule ri_admin_parts(6), fact adm, fact outer_rel)
qed

text \<open>Fixed-budget induction on the word. At CPar, the consumer
must handle a child whose parallel budget is strictly smaller. At the
unary constructors, only the strict word tail's local obligations are
used. In particular no hypothesis of NWSS for the current budget occurs.\<close>
lemma ri_causal_budget_word_obligations:
  assumes nw: "ri_nwss k R"
    and par_at: "\<And>w G H T X Y. Suc (count_list w RICPar) \<le> b \<Longrightarrow>
      ri_cpar_image (ri_causal_word R w) G H T X Y \<Longrightarrow>
      ri_nwss_obligations k (ri_causal_budget R b) G H T X Y"
    and le: "count_list w RICPar \<le> b" and rel: "ri_causal_word R w G H T X Y"
  shows "ri_nwss_obligations k (ri_causal_budget R b) G H T X Y"
proof -
  have adm: "ri_admin_closed (ri_causal_budget R b)"
    by (rule ri_causal_budget_admin, rule ri_nwss_admin_closed, fact nw)
  have closed: "ri_causal_unary_closed (ri_causal_budget R b)" by (rule ri_causal_budget_unary)
  from le rel show ?thesis
  proof (induction w arbitrary: G H T X Y)
    case Nil
    have base_at: "R G H T X Y" by (fact Nil.prems(2)[unfolded ri_causal_word.simps])
    have child_obs: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact nw, fact base_at)
    show ?case by (rule ri_nwss_obligations_mono[where R=R], erule ri_causal_budget_base, fact child_obs)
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
        have obs_at: "ri_nwss_obligations k (ri_causal_budget R b) (G(n := Some K)) J T A B"
          by (rule Cons.IH, fact le0, fact rw)
        show ?thesis unfolding he by (rule ri_causal_local_prom_obligations, fact closed, fact adm, fact obs_at,
          fact px, fact py, fact outer_rel[unfolded he])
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
        have obs_at: "ri_nwss_obligations k (ri_causal_budget R b) G (H(h := Some K)) T A B"
          by (rule Cons.IH, fact le0, fact rw)
        show ?thesis by (rule ri_causal_local_seal_obligations, fact closed, fact adm, fact obs_at,
          fact sx, fact sy, fact outer_rel)
      qed
    qed
  qed
qed

lemma ri_causal_budget_zero_nwss:
  assumes nw: "ri_nwss k R"
  shows "ri_nwss k (ri_causal_budget R 0)"
proof (rule ri_nwssI)
  fix G H T X Y assume rel: "ri_causal_budget R 0 G H T X Y"
  have adm: "ri_admin_closed (ri_causal_budget R 0)" by (rule ri_causal_budget_admin, rule ri_nwss_admin_closed, fact nw)
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    by (rule conjI, rule ri_admin_parts(1), fact adm, fact rel, rule ri_admin_parts(2), fact adm, fact rel)
next
  fix G H T X Y assume rel: "ri_causal_budget R 0 G H T X Y"
  show "ri_causal_budget R 0 G H T Y X" by (rule ri_causal_budget_sym, fact rel)
next
  fix G H T X Y assume rel: "ri_causal_budget R 0 G H T X Y"
  from rel obtain w where le: "count_list w RICPar \<le> 0" and rw: "ri_causal_word R w G H T X Y"
    unfolding ri_causal_budget_def by (elim exE conjE)
  show "ri_nwss_obligations k (ri_causal_budget R 0) G H T X Y"
  proof (rule ri_causal_budget_word_obligations[where w=w])
    show "ri_nwss k R" by (fact nw)
  next
    fix v J L U A B assume impossible: "Suc (count_list v RICPar) \<le> 0"
      and img: "ri_cpar_image (ri_causal_word R v) J L U A B"
    show "ri_nwss_obligations k (ri_causal_budget R 0) J L U A B" using impossible by simp
  next
    show "count_list w RICPar \<le> 0" by (fact le)
    show "ri_causal_word R w G H T X Y" by (fact rw)
  qed
qed

end
