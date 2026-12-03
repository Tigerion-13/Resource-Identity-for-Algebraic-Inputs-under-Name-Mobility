theory RI_Pack_Tau
  imports RI_Pack_Inert_Trigger
begin

lemma ri_pack_restrict_red_forward:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and body: "ri_red k (ri_pack_open_env J H c hs) T P Q"
  shows "ri_red k J T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
  using fj ft dist inj dis decl body
proof (induction hs arbitrary: J)
  case Nil show ?case using Nil.prems(7) by simp
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(6) by (cases "H h") auto
  have nf: "c h \<notin> dom J" using Cons.prems(5) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(3) by auto+
  have it: "inj_on c (set hs)" using Cons.prems(4) unfolding inj_on_def by auto
  have notin_at: "c h \<notin> c ` set hs" using Cons.prems(4) ht unfolding inj_on_def by auto
  have dtail: "c ` set hs \<inter> dom (J(c h := Some K)) = {}" using Cons.prems(5) notin_at by auto
  have decltail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(6) by simp
  have big: "finite (dom (J(c h := Some K)))" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have inner: "ri_red k (ri_pack_open_env (J(c h := Some K)) H c hs) T P Q"
    by (fact Cons.prems(7)[unfolded ri_pack_open_env.simps hk])
  have red_tail: "ri_red k (J(c h := Some K)) T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
    by (rule Cons.IH, fact big, fact Cons.prems(2), fact dt, fact it, fact dtail, fact decltail, fact inner)
  have red_at: "ri_red k J T (RIPNew (c h) K (ri_pack_restrict H c hs P)) (RIPNew (c h) K (ri_pack_restrict H c hs Q))"
    by (rule ri_red.ActNew, fact Cons.prems(1), fact Cons.prems(2), fact nf, fact red_tail)
  have kind_eq: "the (H h) = K" using hk by simp
  show ?case unfolding ri_pack_restrict.simps kind_eq by (fact red_at)
qed

lemma ri_pack_restrict_red_reflect:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and body: "ri_red k J T (ri_pack_restrict H c hs P) V"
  shows "\<exists>W. ri_red k (ri_pack_open_env J H c hs) T P W \<and> ri_sc J T (ri_pack_restrict H c hs W) V"
  using fj ft dist inj dis decl body
proof (induction hs arbitrary: J V)
  case Nil
  have red_at: "ri_red k J T P V" by (fact Nil.prems(7)[unfolded ri_pack_restrict.simps])
  have sc_at: "ri_sc J T V V" by (rule ri_sc.SCRef, rule ri_red_subject, fact red_at)
  show ?case unfolding ri_pack_open_env.simps ri_pack_restrict.simps
    by (rule exI[where x=V], rule conjI, fact red_at, fact sc_at)
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(6) by (cases "H h") auto
  have nf: "c h \<notin> dom J" using Cons.prems(5) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(3) by auto+
  have it: "inj_on c (set hs)" using Cons.prems(4) unfolding inj_on_def by auto
  have notin_at: "c h \<notin> c ` set hs" using Cons.prems(4) ht unfolding inj_on_def by auto
  have dtail: "c ` set hs \<inter> dom (J(c h := Some K)) = {}" using Cons.prems(5) notin_at by auto
  have decltail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(6) by simp
  have big: "finite (dom (J(c h := Some K)))" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have kind_eq: "the (H h) = K" using hk by simp
  have outer_at: "ri_red k J T (RIPNew (c h) K (ri_pack_restrict H c hs P)) V"
    by (fact Cons.prems(7)[unfolded ri_pack_restrict.simps kind_eq])
  from ri_seal_raw_tau_inversion[OF nf outer_at] obtain S where
    inner: "ri_red k (J(c h := Some K)) T (ri_pack_restrict H c hs P) S"
    and post: "ri_sc J T V (RIPNew (c h) K S)" by (elim exE conjE)
  from Cons.IH[OF big Cons.prems(2) dt it dtail decltail inner] obtain W where
    run_at: "ri_red k (ri_pack_open_env (J(c h := Some K)) H c hs) T P W"
    and sc_at: "ri_sc (J(c h := Some K)) T (ri_pack_restrict H c hs W) S" by (elim exE conjE)
  have lifted: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c hs W)) (RIPNew (c h) K S)"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact Cons.prems(2), fact nf, fact sc_at)
  have terminal: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c hs W)) V"
    by (rule ri_sc.SCTrans, fact lifted, rule ri_sc.SCSym, fact post)
  have run_full: "ri_red k (ri_pack_open_env J H c (h # hs)) T P W"
    unfolding ri_pack_open_env.simps(2) hk by (rule run_at)
  have terminal_full: "ri_sc J T (ri_pack_restrict H c (h # hs) W) V"
    unfolding ri_pack_restrict.simps(2) kind_eq by (rule terminal)
  show ?case by (rule exI[where x=W], rule conjI, fact run_full, fact terminal_full)
qed

lemma ri_pack_rep_after_red:
  assumes cp: "ri_config_rep G H T c P" and run_at: "ri_red_star k (ri_chart_env G H c) T P A"
  shows "ri_config_rep G H T c A"
  unfolding ri_config_rep_def
  by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
      rule ri_red_star_subject, rule ri_config_rep_proc, fact cp, fact run_at)

lemma ri_pack_tau_forward:
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and red: "ri_red k (ri_chart_env G H c) T P A"
  shows "ri_red k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs A)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  note layout = ri_pack_open_layout[OF cp tok dist sets]
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have run_at: "ri_red k ?L T P A" by (rule ri_red_weaken, fact red, fact layout(6), fact layout(2), fact layout(7), fact tex)
  have pkt: "ri_proc_wf ?L T (ri_pack_outputs c t hs)" by (rule ri_pack_outputs_wf, fact layout(6), fact layout(2), fact layout(8))
  have inner: "ri_red k ?L T (RIPPar (ri_pack_outputs c t hs) P) (RIPPar (ri_pack_outputs c t hs) A)"
    by (rule ri_red.ActRight, fact pkt, fact run_at)
  show ?thesis unfolding ri_pack_process_def
    by (rule ri_pack_restrict_red_forward, fact layout(1), fact layout(2), fact dist, fact layout(3), fact layout(4), fact layout(5), fact inner)
qed

lemma ri_pack_tau_reflect:
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and red: "ri_red k (ri_pack_env G H t) T (ri_pack_process H c t hs P) V"
  shows "\<exists>A. ri_red k (ri_chart_env G H c) T P A \<and> ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs A) V"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  have selftok: "ri_pack_trigger_ok G H c P P t" by (rule ri_pack_trigger_chart[OF cp cp, THEN iffD2], fact tok)
  note layout = ri_pack_open_layout[OF cp selftok dist sets]
  have fresh: "t ` set hs \<inter> ri_proc_names P = {}" using selftok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def sets by blast
  from ri_pack_restrict_red_reflect[OF layout(1) layout(2) dist layout(3) layout(4) layout(5) red[unfolded ri_pack_process_def]]
  obtain W where step_at: "ri_red k ?L T (RIPPar (ri_pack_outputs c t hs) P) W"
    and post: "ri_sc ?J T (ri_pack_restrict H c hs W) V" by (elim exE conjE)
  from ri_pack_outputs_red_reflect[OF step_at fresh] obtain A where
    inner: "ri_red k ?L T P A" and sc_at: "ri_sc ?L T (RIPPar (ri_pack_outputs c t hs) A) W" by (elim exE conjE)
  have actual: "ri_red k (ri_chart_env G H c) T P A"
    by (rule ri_red_strengthen_names, fact inner, fact layout(7), rule ri_proc_wf_names, rule ri_config_rep_proc, fact cp)
  have lift_at: "ri_sc ?J T (ri_pack_process H c t hs A) (ri_pack_restrict H c hs W)"
    unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc, fact layout(1), fact layout(2), fact dist, fact layout(3), fact layout(4), fact layout(5), fact sc_at)
  have terminal: "ri_sc ?J T (ri_pack_process H c t hs A) V" by (rule ri_sc.SCTrans, fact lift_at, fact post)
  show ?thesis by (rule exI[where x=A], rule conjI, fact actual, fact terminal)
qed

lemma ri_pack_tau_star_reflect:
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and run_at: "ri_red_star k (ri_pack_env G H t) T (ri_pack_process H c t hs P) V"
  shows "\<exists>A. ri_red_star k (ri_chart_env G H c) T P A \<and> ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs A) V"
  using run_at
proof (induction rule: rtranclp_induct)
  case base
  have selftok: "ri_pack_trigger_ok G H c P P t" by (rule ri_pack_trigger_chart[OF cp cp, THEN iffD2], fact tok)
  have wf: "ri_proc_wf (ri_pack_env G H t) T (ri_pack_process H c t hs P)" by (rule ri_pack_process_wf, fact cp, fact selftok, fact dist, fact sets)
  show ?case by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule ri_sc.SCRef, fact wf)
next
  case (step V W)
  from step.IH obtain A where path_at: "ri_red_star k (ri_chart_env G H c) T P A"
    and pre: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs A) V" by (elim exE conjE)
  have ca: "ri_config_rep G H T c A" by (rule ri_pack_rep_after_red, fact cp, fact path_at)
  have run: "ri_red k (ri_pack_env G H t) T (ri_pack_process H c t hs A) W"
    by (rule ri_red.RedCong, fact pre, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
  from ri_pack_tau_reflect[OF ca tok dist sets run] obtain B where next_at: "ri_red k (ri_chart_env G H c) T A B"
    and post: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs B) W" by (elim exE conjE)
  have full: "ri_red_star k (ri_chart_env G H c) T P B" by (rule rtranclp.rtrancl_into_rtrancl, fact path_at, fact next_at)
  show ?case by (rule exI[where x=B], rule conjI, fact full, fact post)
qed

text \<open>Pack9 Tau. The attack is lifted into the original EWBC; every
  defender step is reflected using actual primitive provenance, not an
  assumption that adding a packet is cancellative.\<close>
theorem ri_pack_candidate_tau:
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_tau_at k (ri_pack_candidate k) G H T X Y"
proof -
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have tc: "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  show ?thesis unfolding ri_nwss_tau_at_def
  proof (intro allI impI)
    fix A assume attack: "ri_sem_tau k G H T X A"
    from ri_sem_tau_rep[OF cp, THEN iffD1, OF attack[unfolded xx]] obtain P1 where
      run_at: "ri_red k (ri_chart_env G H c) T P P1" and aa: "A = ri_config_class G H T c P1" by (elim exE conjE)
    have ca: "ri_config_rep G H T c P1" by (rule ri_pack_rep_after_red, fact cp, rule r_into_rtranclp, fact run_at)
    have lifted: "ri_red k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs P1)"
      by (rule ri_pack_tau_forward, fact cp, fact tok, fact dist, fact sets, fact run_at)
    from ri_weak_equiv_red_step[OF ew lifted] obtain W where
      defend: "ri_red_star k (ri_pack_env G H t) T (ri_pack_process H c t hs Q) W"
      and related: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P1) W" by (elim exE conjE)
    from ri_pack_tau_star_reflect[OF cq tc dist sets defend] obtain Q1 where
      run_q: "ri_red_star k (ri_chart_env G H c) T Q Q1"
      and post: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs Q1) W" by (elim exE conjE)
    have cb: "ri_config_rep G H T c Q1" by (rule ri_pack_rep_after_red, fact cq, fact run_q)
    have newtok: "ri_pack_trigger_ok G H c P1 Q1 t" by (rule ri_pack_trigger_chart[OF ca cb, THEN iffD2], fact tc)
    have ew1: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P1) (ri_pack_process H c t hs Q1)"
      by (rule ri_weak_equiv_trans, fact related, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact post)
    let ?B = "ri_config_class G H T c Q1"
    have sem_run: "ri_sem_tau_star k G H T Y ?B" unfolding yy
      by (rule ri_sem_tau_star_rep[OF cq, THEN iffD2], rule exI[where x=Q1], rule conjI, fact run_q, rule refl)
    have pack_at: "ri_pack_candidate k G H T A ?B" unfolding ri_pack_candidate_def
      by (rule exI[where x=c], rule exI[where x=P1], rule exI[where x=Q1], rule exI[where x=t], rule exI[where x=hs],
          rule conjI, fact ca, rule conjI, fact cb, rule conjI, fact aa, rule conjI, rule refl,
          rule conjI, fact newtok, rule conjI, fact dist, rule conjI, fact sets, fact ew1)
    show "\<exists>B. ri_sem_tau_star k G H T Y B \<and> ri_pack_candidate k G H T A B"
      by (rule exI[where x="?B"], rule conjI, fact sem_run, fact pack_at)
  qed
qed

end
