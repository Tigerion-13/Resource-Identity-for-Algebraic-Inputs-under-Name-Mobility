theory RI_Pack_Public_Context
  imports RI_Pack_Tau
begin

text \<open>Contextual insertion of a public process is not insertion of a
  process using a hidden handle. All the closing binders are traversed,
  and the original trigger packet is unchanged.\<close>
lemma ri_pack_ewbc_public_par:
  assumes ew: "ri_ewbc k J T P Q" and wf: "ri_proc_wf J T S"
  shows "ri_ewbc k J T (RIPPar S P) (RIPPar S Q)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have ctx: "ri_ctx_wf J T [RICRight S] J T"
    by (rule ri_ctx_wf.CRight, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact wf,
      rule ri_ctx_wf.CHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have e: "ri_ewbc k J T (ri_ctx_plug [RICRight S] P) (ri_ctx_plug [RICRight S] Q)"
    by (rule ri_weak_equiv_ctx[where H=J and U=T], fact ew, fact ctx)
  show ?thesis by (fact e[unfolded ri_ctx_plug.simps])
qed

lemma ri_pack_ewbc_public_new:
  assumes ew: "ri_ewbc k (J(n := Some K)) T P Q" and nf: "n \<notin> dom J"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
  shows "ri_ewbc k J T (RIPNew n K P) (RIPNew n K Q)"
proof -
  have ctx: "ri_ctx_wf J T [RICNew n K] (J(n := Some K)) T"
    by (rule ri_ctx_wf.CNew, fact fj, fact ft, fact nf, rule ri_ctx_wf.CHole,
      rule ri_ctx_update_finite, fact fj, fact ft)
  have e: "ri_ewbc k J T (ri_ctx_plug [RICNew n K] P) (ri_ctx_plug [RICNew n K] Q)"
    by (rule ri_weak_equiv_ctx[where H="J(n := Some K)" and U=T], fact ew, fact ctx)
  show ?thesis by (fact e[unfolded ri_ctx_plug.simps])
qed

lemma ri_pack_ewbc_sc_replace:
  assumes ew: "ri_ewbc k J T P Q" and lp: "ri_sc J T P A" and rq: "ri_sc J T Q B"
  shows "ri_ewbc k J T A B"
proof -
  have left_at: "ri_ewbc k J T A P" by (rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact lp)
  have mid: "ri_ewbc k J T A Q" by (rule ri_weak_equiv_trans, fact left_at, fact ew)
  show ?thesis by (rule ri_weak_equiv_trans, fact mid, rule ri_sc_weak_equiv, fact rq)
qed

lemma ri_pack_restrict_public_par:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and sw: "ri_proc_wf J T S" and body: "ri_proc_wf (ri_pack_open_env J H c hs) T W"
  shows "ri_sc J T (RIPPar S (ri_pack_restrict H c hs W))
    (ri_pack_restrict H c hs (RIPPar S W))"
  using fj dist inj dis decl sw body
proof (induction hs arbitrary: J)
  case Nil
  have w: "ri_proc_wf J T W" by (fact Nil.prems(7)[unfolded ri_pack_open_env.simps])
  show ?case unfolding ri_pack_restrict.simps
    by (rule ri_sc.SCRef, rule ri_proc_wf.WFPar, fact Nil.prems(1), fact ft, fact Nil.prems(6), fact w)
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(5) by (cases "H h") auto
  let ?J = "J(c h := Some K)"
  have nf: "c h \<notin> dom J" using Cons.prems(4) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(2) by simp_all
  have it: "inj_on c (set hs)" using Cons.prems(3) unfolding inj_on_def by auto
  have notin_at: "c h \<notin> c ` set hs" using Cons.prems(3) ht unfolding inj_on_def by auto
  have dis_tail: "c ` set hs \<inter> dom ?J = {}" using Cons.prems(4) notin_at by auto
  have decl_tail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(5) by simp
  have fjh: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have wb: "ri_proc_wf (ri_pack_open_env ?J H c hs) T W"
    by (fact Cons.prems(7)[unfolded ri_pack_open_env.simps hk])
  have sb: "ri_proc_wf ?J T S" by (rule ri_owner_weaken_one, fact Cons.prems(6), fact nf)
  have avoid: "c h \<notin> ri_proc_names S" using ri_proc_wf_names[OF Cons.prems(6)] nf by blast
  have wt: "ri_proc_wf ?J T (ri_pack_restrict H c hs W)"
    by (rule ri_pack_restrict_wf, fact fjh, fact ft, fact dt, fact it, fact dis_tail, fact decl_tail, fact wb)
  have out: "ri_sc J T (RIPPar S (RIPNew (c h) K (ri_pack_restrict H c hs W)))
      (RIPNew (c h) K (RIPPar S (ri_pack_restrict H c hs W)))"
    by (rule ri_sc.SCSym, rule ri_sc_extrusion, fact nf, fact avoid, fact sb, fact wt)
  have inner: "ri_sc ?J T (RIPPar S (ri_pack_restrict H c hs W)) (ri_pack_restrict H c hs (RIPPar S W))"
    by (rule Cons.IH, fact fjh, fact dt, fact it, fact dis_tail, fact decl_tail, fact sb, fact wb)
  have lifted: "ri_sc J T (RIPNew (c h) K (RIPPar S (ri_pack_restrict H c hs W)))
      (RIPNew (c h) K (ri_pack_restrict H c hs (RIPPar S W)))"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact ft, fact nf, fact inner)
  have end_at: "ri_sc J T (RIPPar S (RIPNew (c h) K (ri_pack_restrict H c hs W)))
      (RIPNew (c h) K (ri_pack_restrict H c hs (RIPPar S W)))"
    by (rule ri_sc.SCTrans, fact out, fact lifted)
  have kind_eq: "the (H h) = K" using hk by simp
  show ?case unfolding ri_pack_restrict.simps(2) kind_eq by (fact end_at)
qed

lemma ri_pack_public_par_sc:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H" and sw: "ri_proc_wf G T S"
  shows "ri_sc (ri_pack_env G H t) T (RIPPar S (ri_pack_process H c t hs P))
    (ri_pack_process H c t hs (RIPPar S P))"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  note lay = ri_pack_open_layout[OF cp tok dist sets]
  have tdis: "t ` dom H \<inter> dom G = {}" using tok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def by blast
  have ext: "ri_ctx_extends G ?J" using tdis unfolding ri_pack_env_def ri_ctx_extends_def dom_def by auto
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have sj: "ri_proc_wf ?J T S" by (rule ri_proc_wf_weaken, fact sw, fact lay(1), fact lay(2), fact ext, fact tex)
  have ce: "ri_ctx_extends G (ri_chart_env G H c)"
    unfolding ri_ctx_extends_def ri_chart_env_def by (auto simp: dom_def)
  have le: "ri_ctx_extends G ?L" using ce lay(7) unfolding ri_ctx_extends_def by blast
  have sl: "ri_proc_wf ?L T S" by (rule ri_proc_wf_weaken, fact sw, fact lay(6), fact lay(2), fact le, fact tex)
  have fw: "ri_proc_wf ?L T ?F" by (rule ri_pack_outputs_wf, fact lay(6), fact lay(2), fact lay(8))
  have w: "ri_proc_wf ?L T (RIPPar ?F P)" by (rule ri_proc_wf.WFPar, fact lay(6), fact lay(2), fact fw, fact lay(9))
  have first: "ri_sc ?J T (RIPPar S (ri_pack_process H c t hs P))
      (ri_pack_restrict H c hs (RIPPar S (RIPPar ?F P)))"
    unfolding ri_pack_process_def
    by (rule ri_pack_restrict_public_par, fact lay(1), fact lay(2), fact dist, fact lay(3), fact lay(4), fact lay(5), fact sj, fact w)
  have body: "ri_sc ?L T (RIPPar S (RIPPar ?F P)) (RIPPar ?F (RIPPar S P))"
    by (rule ri_sc_par_swap_heads, fact sl, fact fw, fact lay(9))
  have second: "ri_sc ?J T (ri_pack_restrict H c hs (RIPPar S (RIPPar ?F P))) (ri_pack_process H c t hs (RIPPar S P))"
    unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc, fact lay(1), fact lay(2), fact dist, fact lay(3), fact lay(4), fact lay(5), fact body)
  show ?thesis by (rule ri_sc.SCTrans, fact first, fact second)
qed

lemma ri_pack_public_rep:
  assumes cp: "ri_config_rep G H T c P" and sw: "ri_proc_wf G T S"
  shows "ri_config_rep G H T c S"
proof -
  note fin = ri_proc_wf_finite[OF ri_config_rep_proc[OF cp]]
  have ce: "ri_ctx_extends G (ri_chart_env G H c)"
    unfolding ri_ctx_extends_def ri_chart_env_def by (auto simp: dom_def)
  show ?thesis by (rule ri_causal_rep_from_wf, fact cp, rule ri_proc_wf_weaken,
      fact sw, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact ce, simp add: ri_ctx_extends_def)
qed

text \<open>The old Pack witnesses can be reused. Unlike arbitrary handle
  challenges this requires the added process to be typed at G alone.\<close>
theorem ri_pack_candidate_public_par:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q" and sw: "ri_proc_wf G T S"
  shows "ri_pack_candidate k G H T (ri_config_class G H T c (RIPPar S P)) (ri_config_class G H T c (RIPPar S Q))"
proof -
  from ri_pack_trigger_exists[OF cp, where Q=Q] obtain t where tok: "ri_pack_trigger_ok G H c P Q t" by (elim exE)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_pack_handle_enum[OF fh] obtain hs where dist: "distinct hs" and sets: "set hs = dom H" by (elim exE conjE)
  have ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    by (rule ri_pack_candidate_at, fact rel, fact cp, fact cq, rule refl, rule refl, fact tok, fact dist, fact sets)
  have tokq: "ri_pack_trigger_ok G H c Q P t" using tok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def by (simp add: Un_commute Un_left_commute Un_assoc)
  have tc: "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have sp: "ri_sc (ri_pack_env G H t) T (RIPPar S (ri_pack_process H c t hs P)) (ri_pack_process H c t hs (RIPPar S P))"
    by (rule ri_pack_public_par_sc, fact cp, fact tok, fact dist, fact sets, fact sw)
  have sq: "ri_sc (ri_pack_env G H t) T (RIPPar S (ri_pack_process H c t hs Q)) (ri_pack_process H c t hs (RIPPar S Q))"
    by (rule ri_pack_public_par_sc, fact cq, fact tokq, fact dist, fact sets, fact sw)
  have sj: "ri_proc_wf (ri_pack_env G H t) T S" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_source, fact sp)
  have ext_ew: "ri_ewbc k (ri_pack_env G H t) T (RIPPar S (ri_pack_process H c t hs P)) (RIPPar S (ri_pack_process H c t hs Q))"
    by (rule ri_pack_ewbc_public_par, fact ew, fact sj)
  have ends: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs (RIPPar S P)) (ri_pack_process H c t hs (RIPPar S Q))"
    by (rule ri_pack_ewbc_sc_replace, fact ext_ew, fact sp, fact sq)
  have cs: "ri_config_rep G H T c S" by (rule ri_pack_public_rep, fact cp, fact sw)
  have ap: "ri_config_rep G H T c (RIPPar S P)" by (rule ri_cpar_rep, fact cs, fact cp)
  have bq: "ri_config_rep G H T c (RIPPar S Q)" by (rule ri_cpar_rep, fact cs, fact cq)
  have newtok: "ri_pack_trigger_ok G H c (RIPPar S P) (RIPPar S Q) t" by (rule ri_pack_trigger_chart[OF ap bq, THEN iffD2], fact tc)
  show ?thesis unfolding ri_pack_candidate_def
    by (rule exI[where x=c], rule exI[where x="RIPPar S P"], rule exI[where x="RIPPar S Q"], rule exI[where x=t], rule exI[where x=hs],
        rule conjI, fact ap, rule conjI, fact bq, rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, fact newtok, rule conjI, fact dist, rule conjI, fact sets, fact ends)
qed

end
