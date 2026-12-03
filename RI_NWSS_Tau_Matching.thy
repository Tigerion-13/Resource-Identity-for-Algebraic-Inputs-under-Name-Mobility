theory RI_NWSS_Tau_Matching
  imports RI_NWSS_Chart_Interface
begin

text \<open>Lift the Tau field of an actual NWSS family to finite paths.
No transitivity of NWSS itself and no closure under contexts is assumed.\<close>
lemma ri_nwss_tau_match:
  assumes nwss_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and step_at: "ri_sem_tau k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y"
    by (rule ri_nwss_parts(4), fact nwss_at, fact rel_at)
  have tau_at: "ri_nwss_tau_at k R G H T X Y"
    by (rule ri_nwss_obligations_parts(1), fact obs_at)
  have all_at: "\<forall>A. ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (fact tau_at[unfolded ri_nwss_tau_at_def])
  have impl_at: "ri_sem_tau k G H T X A \<longrightarrow> (\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B)"
    by (rule all_at[THEN spec])
  show ?thesis by (rule mp, fact impl_at, fact step_at)
qed

lemma ri_nwss_tau_star_match:
  fixes G :: "'d::fs ri_nctx"
  assumes nwss_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and path_at: "ri_sem_tau_star k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> R G H T A B"
proof -
  have run_at: "rtranclp (ri_sem_tau k G H T) X A" by (fact path_at[unfolded ri_sem_tau_star_def, THEN conjunct2])
  from run_at show ?thesis
  proof (induction rule: rtranclp_induct)
    case base
    have yc: "Y \<in> ri_config_carrier G H T" by (rule ri_nwss_parts(2), fact nwss_at, fact rel_at)
    show ?case by (rule exI[where x=Y], rule conjI, rule ri_sem_tau_star_refl, fact yc, fact rel_at)
  next
    case (step U V)
    from step.IH obtain B where pre_at: "ri_sem_tau_star k G H T Y B" and rel_mid: "R G H T U B"
      by (elim exE conjE)
    have ex_at: "\<exists>C. ri_sem_tau_star k G H T B C \<and> R G H T V C"
      by (rule ri_nwss_tau_match, fact nwss_at, fact rel_mid, fact step.hyps(2))
    from ex_at obtain C where post_at: "ri_sem_tau_star k G H T B C" and rel_end: "R G H T V C"
      by (elim exE conjE)
    show ?case by (rule exI[where x=C], rule conjI, rule ri_sem_tau_star_trans, fact pre_at, fact post_at, fact rel_end)
  qed
qed

lemma ri_nwss_equiv_tau_star_match:
  assumes rel_at: "ri_nwss_equiv k G H T X Y" and path_at: "ri_sem_tau_star k G H T X A"
  shows "\<exists>B. ri_sem_tau_star k G H T Y B \<and> ri_nwss_equiv k G H T A B"
  by (rule ri_nwss_tau_star_match, rule ri_nwss_equiv_is_nwss, fact rel_at, fact path_at)

end
