theory RI_Pack_Actual_Discharge
  imports RI_Pack_Tau
begin

section \<open>Pack Public Context\<close>

(* Source theory: RI_Pack_Public_Context (v1.1.0). Original body follows. *)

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
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Pack Public Close\<close>

(* Source theory: RI_Pack_Public_Close (v1.1.0). Original body follows. *)

lemma ri_pack_restrict_public_new:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and nf: "n \<notin> dom J" and avoid: "n \<notin> c ` set hs"
    and body: "ri_proc_wf (ri_pack_open_env (J(n := Some K)) H c hs) T W"
  shows "ri_sc J T (RIPNew n K (ri_pack_restrict H c hs W))
    (ri_pack_restrict H c hs (RIPNew n K W))"
  using fj dist inj dis decl nf avoid body
proof (induction hs arbitrary: J)
  case Nil
  have w: "ri_proc_wf (J(n := Some K)) T W" by (fact Nil.prems(8)[unfolded ri_pack_open_env.simps])
  show ?case unfolding ri_pack_restrict.simps
    by (rule ri_sc.SCRef, rule ri_proc_wf.WFNew, fact Nil.prems(1), fact ft, fact Nil.prems(6), fact w)
next
  case (Cons h hs)
  obtain L where hk: "H h = Some L" using Cons.prems(5) by (cases "H h") auto
  let ?J = "J(c h := Some L)"
  let ?Jn = "J(n := Some K)"
  have hf: "c h \<notin> dom J" using Cons.prems(4) by auto
  have nh: "n \<noteq> c h" and nt: "n \<notin> c ` set hs" using Cons.prems(7) by auto+
  have hn: "c h \<noteq> n" by (rule not_sym, fact nh)
  have nf_big: "n \<notin> dom ?J" using Cons.prems(6) nh unfolding ri_scope_dom_update by simp
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(2) by simp_all
  have it: "inj_on c (set hs)" using Cons.prems(3) unfolding inj_on_def by auto
  have hnot: "c h \<notin> c ` set hs" using Cons.prems(3) ht unfolding inj_on_def by auto
  have dis_tail: "c ` set hs \<inter> dom ?J = {}" using Cons.prems(4) hnot by auto
  have decl_tail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(5) by simp
  have fjh: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have fjhn: "finite (dom (?J(n := Some K)))" by (rule ri_ctx_update_finite, fact fjh)
  have dis_big: "c ` set hs \<inter> dom (?J(n := Some K)) = {}" using dis_tail nt by auto
  have env: "?Jn(c h := Some L) = ?J(n := Some K)" by (rule ri_sc_update_comm, fact nh)
  have wb: "ri_proc_wf (ri_pack_open_env (?J(n := Some K)) H c hs) T W"
    by (fact Cons.prems(8)[unfolded ri_pack_open_env.simps hk env])
  have wt: "ri_proc_wf (?J(n := Some K)) T (ri_pack_restrict H c hs W)"
    by (rule ri_pack_restrict_wf, fact fjhn, fact ft, fact dt, fact it, fact dis_big, fact decl_tail, fact wb)
  have sw: "ri_sc J T (RIPNew (c h) L (RIPNew n K (ri_pack_restrict H c hs W)))
    (RIPNew n K (RIPNew (c h) L (ri_pack_restrict H c hs W)))"
    by (rule ri_pack_new_exchange, fact Cons.prems(1), fact ft, fact hf, fact Cons.prems(6), fact hn, fact wt)
  have inner: "ri_sc ?J T (RIPNew n K (ri_pack_restrict H c hs W)) (ri_pack_restrict H c hs (RIPNew n K W))"
    by (rule Cons.IH, fact fjh, fact dt, fact it, fact dis_tail, fact decl_tail, fact nf_big, fact nt, fact wb)
  have lift: "ri_sc J T (RIPNew (c h) L (RIPNew n K (ri_pack_restrict H c hs W)))
    (RIPNew (c h) L (ri_pack_restrict H c hs (RIPNew n K W)))"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact ft, fact hf, fact inner)
  have end_at: "ri_sc J T (RIPNew n K (RIPNew (c h) L (ri_pack_restrict H c hs W)))
    (RIPNew (c h) L (ri_pack_restrict H c hs (RIPNew n K W)))"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact sw, fact lift)
  have kind_eq: "the (H h) = L" using hk by simp
  show ?case unfolding ri_pack_restrict.simps(2) kind_eq by (fact end_at)
qed

lemma ri_pack_open_update_outside:
  assumes avoid: "n \<notin> c ` set hs"
  shows "ri_pack_open_env (J(n := Some K)) H c hs = (ri_pack_open_env J H c hs)(n := Some K)"
  using avoid
proof (induction hs arbitrary: J)
  case Nil show ?case by simp
next
  case (Cons h hs)
  have nh: "c h \<noteq> n" and nt: "n \<notin> c ` set hs" using Cons.prems by auto+
  have eq: "(J(n := Some K))(c h := H h) = (J(c h := H h))(n := Some K)"
    by (rule ext, simp add: fun_upd_apply nh)
  show ?case unfolding ri_pack_open_env.simps(2) eq by (rule Cons.IH, fact nt)
qed

lemma ri_pack_env_update_outside:
  assumes nf: "n \<notin> t ` dom H"
  shows "ri_pack_env (G(n := Some K)) H t = (ri_pack_env G H t)(n := Some K)"
proof (rule ext)
  fix a :: ri_name
  show "ri_pack_env (G(n := Some K)) H t a = ((ri_pack_env G H t)(n := Some K)) a"
  proof (cases "a = n")
    case True
    have absent: "a \<notin> t ` dom H" using nf True by simp
    show ?thesis using True absent
      by (simp add: ri_pack_env_def fun_upd_apply)
  next
    case False
    show ?thesis using False
      by (simp add: ri_pack_env_def fun_upd_apply)
  qed
qed

lemma ri_pack_outputs_names:
  "ri_proc_names (ri_pack_outputs c t hs :: 'd::fs ri_proc) \<subseteq> t ` set hs \<union> c ` set hs"
  by (induction hs) (auto simp: ri_names_par ri_names_nout ri_names_zero)

lemma ri_pack_public_new_sc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep (G(n := Some K)) H T c P" and tok: "ri_pack_trigger_ok (G(n := Some K)) H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H" and nf: "n \<notin> dom G"
  shows "ri_sc (ri_pack_env G H t) T (RIPNew n K (ri_pack_process H c t hs P))
    (ri_pack_process H c t hs (RIPNew n K P))"
proof -
  let ?J = "ri_pack_env G H t"
  let ?Jb = "ri_pack_env (G(n := Some K)) H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  note lay = ri_pack_open_layout[OF cp tok dist sets]
  have nmem: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  have nt: "n \<notin> t ` dom H" using tok nmem unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def by blast
  have nc: "n \<notin> c ` set hs" using ri_config_rep_chart[OF cp] nmem unfolding ri_chart_ok_def sets by blast
  have nj: "n \<notin> dom ?J" using nf nt unfolding ri_pack_env_dom by blast
  have env: "?Jb = ?J(n := Some K)" by (rule ri_pack_env_update_outside, fact nt)
  have open_eq: "ri_pack_open_env ?Jb H c hs = ?L(n := Some K)"
    unfolding env by (rule ri_pack_open_update_outside, fact nc)
  have world_small: "ri_world_wf G H T" by (rule ri_public_discharge_world, fact nf, rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF world_small]
  have fj: "finite (dom ?J)" by (rule ri_pack_env_finite, fact fin(1), fact fin(2))
  have dis: "c ` set hs \<inter> dom ?J = {}" using lay(4) nj unfolding env ri_scope_dom_update by auto
  have fw: "ri_proc_wf (?L(n := Some K)) T ?F"
    by (fact ri_pack_outputs_wf[OF lay(6) lay(2) lay(8), unfolded open_eq])
  have pw: "ri_proc_wf (?L(n := Some K)) T P" by (fact lay(9)[unfolded open_eq])
  have names_at: "ri_proc_names ?F \<subseteq> t ` set hs \<union> c ` set hs" by (rule ri_pack_outputs_names)
  have nw: "n \<notin> ri_proc_names ?F" using names_at nt nc unfolding sets by blast
  have ln_eq: "?L n = ?J n" by (rule ri_pack_open_outside, fact nc)
  have jnone: "?J n = None" using nj unfolding dom_def by simp
  have lnone: "?L n = None" by (rule trans, fact ln_eq, fact jnone)
  have ln: "n \<notin> dom ?L" using lnone unfolding dom_def by simp
  have both: "ri_proc_wf (ri_pack_open_env (?J(n := Some K)) H c hs) T (RIPPar ?F P)"
    by (rule ri_proc_wf.WFPar, fact lay(6)[unfolded env], fact lay(2),
      fact ri_pack_outputs_wf[OF lay(6) lay(2) lay(8), unfolded env], fact lay(9)[unfolded env])
  have first: "ri_sc ?J T (RIPNew n K (ri_pack_process H c t hs P))
    (ri_pack_restrict H c hs (RIPNew n K (RIPPar ?F P)))"
    unfolding ri_pack_process_def by (rule ri_pack_restrict_public_new, fact fj, fact lay(2), fact dist, fact lay(3), fact dis, fact lay(5), fact nj, fact nc, fact both)
  have body: "ri_sc ?L T (RIPNew n K (RIPPar ?F P)) (RIPPar ?F (RIPNew n K P))"
    by (rule ri_sc_extrusion, fact ln, fact nw, fact fw, fact pw)
  have second: "ri_sc ?J T (ri_pack_restrict H c hs (RIPNew n K (RIPPar ?F P))) (ri_pack_process H c t hs (RIPNew n K P))"
    unfolding ri_pack_process_def by (rule ri_pack_restrict_sc, fact fj, fact lay(2), fact dist, fact lay(3), fact dis, fact lay(5), fact body)
  show ?thesis by (rule ri_sc.SCTrans, fact first, fact second)
qed

text \<open>Common public closing is an exact operation on the original
  Pack candidate, not an assumed closure of an NWSS relation.\<close>
theorem ri_pack_candidate_public_close:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k (G(n := Some K)) H T X Y"
    and cx: "ri_name_close_at G H T n K X A" and cy: "ri_name_close_at G H T n K Y B"
  shows "ri_pack_candidate k G H T A B"
proof -
  let ?G = "G(n := Some K)"
  from rel obtain c P Q t hs where cp: "ri_config_rep ?G H T c P" and cq: "ri_config_rep ?G H T c Q"
    and xx: "X = ri_config_class ?G H T c P" and yy: "Y = ri_config_class ?G H T c Q"
    and tok: "ri_pack_trigger_ok ?G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env ?G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have nf: "n \<notin> dom G" using cx unfolding ri_name_close_at_def by blast
  have ca: "ri_config_rep G H T c (RIPNew n K P)" by (rule ri_name_close_rep_wf, fact nf, fact cp)
  have cb: "ri_config_rep G H T c (RIPNew n K Q)" by (rule ri_name_close_rep_wf, fact nf, fact cq)
  have aa: "A = ri_config_class G H T c (RIPNew n K P)" by (rule ri_name_close_at_rep, fact cx, fact cp, fact xx)
  have bb: "B = ri_config_class G H T c (RIPNew n K Q)" by (rule ri_name_close_at_rep, fact cy, fact cq, fact yy)
  have tc: "ri_chart_ok (ri_chart_env ?G H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have nmem: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  have nt: "n \<notin> t ` dom H" using tc nmem unfolding ri_chart_ok_def ri_chart_env_dom by blast
  have nj: "n \<notin> dom (ri_pack_env G H t)" using nf nt unfolding ri_pack_env_dom by blast
  have env: "ri_pack_env ?G H t = (ri_pack_env G H t)(n := Some K)" by (rule ri_pack_env_update_outside, fact nt)
  have ext: "ri_ctx_extends (ri_chart_env G H c) (ri_chart_env ?G H c)"
    by (rule ri_chart_public_env_extends, rule ri_ctx_fresh_extend, fact nf, rule ri_config_rep_chart, fact cp)
  have tc_small: "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_chart_public_shrink, fact ext, fact tc)
  have newtok: "ri_pack_trigger_ok G H c (RIPNew n K P) (RIPNew n K Q) t" by (rule ri_pack_trigger_chart[OF ca cb, THEN iffD2], fact tc_small)
  note lay = ri_pack_open_layout[OF ca newtok dist sets]
  have ewnew: "ri_ewbc k (ri_pack_env G H t) T (RIPNew n K (ri_pack_process H c t hs P)) (RIPNew n K (ri_pack_process H c t hs Q))"
    by (rule ri_pack_ewbc_public_new, fact ew[unfolded env], fact nj, fact lay(1), fact lay(2))
  have tokq: "ri_pack_trigger_ok ?G H c Q P t" using tok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def by (simp add: Un_commute Un_left_commute Un_assoc)
  have sp: "ri_sc (ri_pack_env G H t) T (RIPNew n K (ri_pack_process H c t hs P)) (ri_pack_process H c t hs (RIPNew n K P))"
    by (rule ri_pack_public_new_sc, fact cp, fact tok, fact dist, fact sets, fact nf)
  have sq: "ri_sc (ri_pack_env G H t) T (RIPNew n K (ri_pack_process H c t hs Q)) (ri_pack_process H c t hs (RIPNew n K Q))"
    by (rule ri_pack_public_new_sc, fact cq, fact tokq, fact dist, fact sets, fact nf)
  have ends: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs (RIPNew n K P)) (ri_pack_process H c t hs (RIPNew n K Q))"
    by (rule ri_pack_ewbc_sc_replace, fact ewnew, fact sp, fact sq)
  show ?thesis unfolding ri_pack_candidate_def
    by (rule exI[where x=c], rule exI[where x="RIPNew n K P"], rule exI[where x="RIPNew n K Q"], rule exI[where x=t], rule exI[where x=hs],
        rule conjI, fact ca, rule conjI, fact cb, rule conjI, fact aa, rule conjI, fact bb,
        rule conjI, fact newtok, rule conjI, fact dist, rule conjI, fact sets, fact ends)
qed


section \<open>Pack Public Inputs\<close>

(* Source theory: RI_Pack_Public_Inputs (v1.1.0). Original body follows. *)

lemma ri_pack_supplied_public_tau:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q" and sw: "ri_proc_wf G T S"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar S P)) A"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar S Q)) Z \<and> ri_pack_candidate k G H T A Z"
proof -
  have pair_at: "ri_pack_candidate k G H T (ri_config_class G H T c (RIPPar S P)) (ri_config_class G H T c (RIPPar S Q))"
    by (rule ri_pack_candidate_public_par, fact rel, fact cp, fact cq, fact sw)
  have field_at: "ri_nwss_tau_at k (ri_pack_candidate k) G H T (ri_config_class G H T c (RIPPar S P)) (ri_config_class G H T c (RIPPar S Q))"
    by (rule ri_pack_candidate_tau, fact pair_at)
  show ?thesis using field_at attack unfolding ri_nwss_tau_at_def by blast
qed

lemma ri_pack_known_public_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and step_at: "ri_nin_res_step k G H T (ri_config_class G H T c P) (RIPublic a) K C"
    and decl: "G b = Some K"
  shows "\<exists>A B Z. ri_known_receive_res G H T K (RIPublic b) C A \<and>
    ri_known_challenge G H T (RIPublic a) (RIPublic b) K (ri_config_class G H T c Q) B \<and>
    ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
proof -
  let ?u = "RIPublic a"
  let ?w = "RIPublic b"
  let ?S = "RIPNOut a b :: 'd ri_proc"
  have chan: "ri_ref_kind G H ?u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have chan_at: "G a = Some RINameKind" by (fact chan[unfolded ri_ref_kind.simps])
  have dec: "ri_ref_kind G H ?w = Some K" unfolding ri_ref_kind.simps by (fact decl)
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cp]]
  have sw: "ri_proc_wf G T ?S" by (rule ri_proc_wf.WFNOut, fact fin(1), fact fin(3), fact chan_at, fact decl)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_known_receive_res_exists_unique[OF cc dec] obtain A where recv_at: "ri_known_receive_res G H T K ?w C A" by blast
  have chp0: "ri_known_challenge G H T ?u ?w K (ri_config_class G H T c P)
    (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c ?u) (ri_realize_ref c ?w)) P))"
    by (rule ri_known_challengeI, fact cp, fact chan, fact dec)
  have chq0: "ri_known_challenge G H T ?u ?w K (ri_config_class G H T c Q)
    (ri_config_class G H T c (RIPPar (RIPNOut (ri_realize_ref c ?u) (ri_realize_ref c ?w)) Q))"
    by (rule ri_known_challengeI, fact cq, fact chan, fact dec)
  have chp: "ri_known_challenge G H T ?u ?w K (ri_config_class G H T c P) (ri_config_class G H T c (RIPPar ?S P))"
    by (fact chp0[unfolded ri_realize_ref.simps])
  have chq: "ri_known_challenge G H T ?u ?w K (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?S Q))"
    by (fact chq0[unfolded ri_realize_ref.simps])
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S P)) A"
    by (rule ri_known_challenge_completion, fact step_at, fact recv_at, fact chp)
  from ri_pack_supplied_public_tau[OF rel cp cq sw attack] obtain Z where
    run_at: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S Q)) Z"
    and rr: "ri_pack_candidate k G H T A Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x="ri_config_class G H T c (RIPPar ?S Q)"], rule exI[where x=Z],
    rule conjI, fact recv_at, rule conjI, fact chq, rule conjI, fact run_at, fact rr)
qed

lemma ri_pack_public_supply_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and pay: "ri_sem_supply_ok G H T d v"
    and pub: "\<And>z u. d z = Some u \<Longrightarrow> \<exists>a. u = RIPublic a"
    and sub: "set zs \<subseteq> dom d"
  shows "ri_proc_wf G T (ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc)"
proof -
  have raw: "ri_demand_assignment G T (ri_realize_demand c d) v"
  proof (unfold ri_demand_assignment_def, intro allI impI)
    fix z :: ri_vvar and a :: ri_name
    assume at: "ri_realize_demand c d z = Some a"
    obtain u where row: "d z = Some u" and eq: "a = ri_realize_ref c u" using at unfolding ri_realize_demand_def by (cases "d z") auto
    from pub[OF row] obtain b where ub: "u = RIPublic b" by (elim exE)
    from ri_sem_supply_row[OF pay row] obtain D where kind: "ri_ref_kind G H u = Some (RIValueKind D)" and adm: "ri_value_adm T (v z) D" by (elim exE conjE)
    have ab: "a = b" by (fact eq[unfolded ub ri_realize_ref.simps])
    have dec: "G a = Some (RIValueKind D)" unfolding ab by (fact kind[unfolded ub ri_ref_kind.simps])
    show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (v z) D" by (rule exI[where x=D], rule conjI, fact dec, fact adm)
  qed
  have ds: "set zs \<subseteq> dom (ri_realize_demand c d)" unfolding ri_realize_demand_dom by (fact sub)
  show ?thesis by (rule ri_demand_providers_wf, fact fg, fact ft, fact raw, fact ds)
qed

text \<open>All supplied indices are retained, including several indices
  naming the same public subject. No injectivity of the demand map is used.\<close>
theorem ri_pack_demand_public_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and step_at: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d A"
    and pay: "ri_sem_supply_ok G H T d v"
    and pub: "\<And>z u. d z = Some u \<Longrightarrow> \<exists>a. u = RIPublic a"
  shows "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
    ri_demand_challenge G H T d v (ri_config_class G H T c Q) C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_pack_candidate k G H T B Z"
proof -
  have dem: "ri_sem_demand_ok G H T d" by (fact step_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have fd: "finite (dom d)" by (fact dem[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  from ri_sem_provider_enum[OF fd] obtain zs where dist: "distinct zs" and enum_at: "set zs = dom d" by (elim exE conjE)
  let ?S = "ri_demand_providers (ri_realize_demand c d) v zs :: 'd ri_proc"
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF world_at]
  have sw: "ri_proc_wf G T ?S"
    by (rule ri_pack_public_supply_wf[where H=H], fact fin(1), fact fin(3), fact pay, rule pub, assumption, unfold enum_at, rule subset_refl)
  from ri_sem_demand_class_step_rep[OF cp dem, THEN iffD1, OF step_at] obtain W where
    raw: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) W"
    and aeq: "A = ri_config_class G H (ri_sem_demand_target G H T d) c W" by (elim exE conjE)
  have cw: "ri_config_rep G H (ri_sem_demand_target G H T d) c W" by (rule ri_sem_demand_endpoint, fact cp, fact dem, fact raw)
  have ac: "A \<in> ri_config_carrier G H (ri_sem_demand_target G H T d)" unfolding aeq by (rule ri_config_class_member, fact cw)
  from ri_sem_discharge_total[OF world_at dem pay ac] obtain B where dis: "ri_sem_discharge G H T d v A B" by (elim exE)
  have chp: "ri_demand_challenge G H T d v (ri_config_class G H T c P) (ri_config_class G H T c (RIPPar ?S P))"
    by (rule ri_demand_challengeI, fact cp, fact dem, fact pay, fact dist, fact enum_at)
  have chq: "ri_demand_challenge G H T d v (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?S Q))"
    by (rule ri_demand_challengeI, fact cq, fact dem, fact pay, fact dist, fact enum_at)
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar ?S P)) B"
    by (rule ri_demand_challenge_completion, fact step_at, fact dis, fact chp)
  from ri_pack_supplied_public_tau[OF rel cp cq sw attack] obtain Z where
    run_at: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?S Q)) Z" and rr: "ri_pack_candidate k G H T B Z" by (elim exE conjE)
  show ?thesis by (rule exI[where x=B], rule exI[where x="ri_config_class G H T c (RIPPar ?S Q)"], rule exI[where x=Z],
    rule conjI, fact dis, rule conjI, fact chq, rule conjI, fact run_at, fact rr)
qed


section \<open>Pack Fresh Public Inputs\<close>

(* Source theory: RI_Pack_Fresh_Public_Inputs (v1.1.0). Original body follows. *)

text \<open>A public-fresh challenge is exactly extension, public parallel,
  and name closing. The chosen fresh name is made fresh in the common chart
  rather than assumed fresh there. No handle-world restriction is imposed.\<close>
lemma ri_pack_fresh_public_congruence:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
    and chx: "ri_fresh_challenge G H T (RIPublic a) d K X A"
    and chy: "ri_fresh_challenge G H T (RIPublic a) d K Y B"
  shows "ri_pack_candidate k G H T A B"
proof -
  have df: "d \<notin> dom G" by (fact chx[unfolded ri_fresh_challenge_def, THEN conjunct1])
  have chan: "ri_ref_kind G H (RIPublic a) = Some RINameKind" by (fact chx[unfolded ri_fresh_challenge_def, THEN conjunct2, THEN conjunct1])
  have ca: "G a = Some RINameKind" by (fact chan[unfolded ri_ref_kind.simps])
  note car = ri_pack_candidate_carriers[OF rel]
  from ri_nwss_pair_fresh_chart[OF car df] obtain c P Q where cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and xx: "X = ri_config_class G H T c P"
    and yy: "Y = ri_config_class G H T c Q" and fresh_at: "d \<notin> dom (ri_chart_env G H c)" by (elim exE conjE)
  let ?J = "G(d := Some K)"
  let ?S = "RIPNOut a d :: 'd ri_proc"
  have cpj: "ri_config_rep ?J H T c P" by (rule ri_causal_public_open_rep(1), fact cp, fact fresh_at)
  have cqj: "ri_config_rep ?J H T c Q" by (rule ri_causal_public_open_rep(1), fact cq, fact fresh_at)
  have ex: "ri_public_extension G H T ?J X (ri_config_class ?J H T c P)"
    unfolding xx by (rule ri_causal_public_open_rep(2), fact cp, fact fresh_at)
  have ey: "ri_public_extension G H T ?J Y (ri_config_class ?J H T c Q)"
    unfolding yy by (rule ri_causal_public_open_rep(2), fact cq, fact fresh_at)
  have mon: "ri_nwss_mon_at (ri_pack_candidate k) G H T X Y" by (rule ri_pack_candidate_mon, fact rel)
  have relj: "ri_pack_candidate k ?J H T (ri_config_class ?J H T c P) (ri_config_class ?J H T c Q)"
    using mon ex ey unfolding ri_nwss_mon_at_def by blast
  have decl: "?J a = Some RINameKind" by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact df, fact ca)
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cpj]]
  have sw: "ri_proc_wf ?J T ?S" by (rule ri_proc_wf.WFNOut, fact fin(1), fact fin(3), fact decl, rule fun_upd_same)
  have cs: "ri_config_rep ?J H T c ?S" by (rule ri_pack_public_rep, fact cpj, fact sw)
  have mid: "ri_pack_candidate k ?J H T (ri_config_class ?J H T c (RIPPar ?S P)) (ri_config_class ?J H T c (RIPPar ?S Q))"
    by (rule ri_pack_candidate_public_par, fact relj, fact cpj, fact cqj, fact sw)
  have aa0: "A = ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c (RIPublic a)) d) P))"
    by (rule ri_fresh_challenge_rep, fact chx, fact cp, fact xx, fact fresh_at)
  have bb0: "B = ri_config_class G H T c (RIPNew d K (RIPPar (RIPNOut (ri_realize_ref c (RIPublic a)) d) Q))"
    by (rule ri_fresh_challenge_rep, fact chy, fact cq, fact yy, fact fresh_at)
  have aa: "A = ri_config_class G H T c (RIPNew d K (RIPPar ?S P))" by (fact aa0[unfolded ri_realize_ref.simps])
  have bb: "B = ri_config_class G H T c (RIPNew d K (RIPPar ?S Q))" by (fact bb0[unfolded ri_realize_ref.simps])
  have close_p: "ri_name_close_at G H T d K (ri_config_class ?J H T c (RIPPar ?S P)) A"
    unfolding aa by (rule ri_name_close_atI, fact df, rule ri_cpar_rep, fact cs, fact cpj)
  have close_q: "ri_name_close_at G H T d K (ri_config_class ?J H T c (RIPPar ?S Q)) B"
    unfolding bb by (rule ri_name_close_atI, fact df, rule ri_cpar_rep, fact cs, fact cqj)
  show ?thesis by (rule ri_pack_candidate_public_close, fact mid, fact close_p, fact close_q)
qed

theorem ri_pack_fresh_public_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y" and step_at: "ri_nin_res_step k G H T X (RIPublic a) K C"
    and df: "d \<notin> dom G"
  shows "\<exists>A B Z. ri_fresh_receive G H T K C A \<and>
    ri_fresh_challenge G H T (RIPublic a) d K Y B \<and> ri_sem_tau_star k G H T B Z \<and> ri_pack_candidate k G H T A Z"
proof -
  have chan: "ri_ref_kind G H (RIPublic a) = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
  have cc: "C \<in> ri_name_res_carrier G H T K" by (rule ri_nin_res_step_target, fact step_at)
  from ri_fresh_receive_exists_unique[OF cc] obtain A where recv_at: "ri_fresh_receive G H T K C A" by blast
  note car = ri_pack_candidate_carriers[OF rel]
  from ri_fresh_challenge_exists_unique[OF car(1) chan df] obtain U where chx: "ri_fresh_challenge G H T (RIPublic a) d K X U" by blast
  from ri_fresh_challenge_exists_unique[OF car(2) chan df] obtain B where chy: "ri_fresh_challenge G H T (RIPublic a) d K Y B" by blast
  have mid: "ri_pack_candidate k G H T U B" by (rule ri_pack_fresh_public_congruence, fact rel, fact chx, fact chy)
  have attack: "ri_sem_tau k G H T U A" by (rule ri_fresh_challenge_completion, fact step_at, fact recv_at, fact chx)
  have tau_at: "ri_nwss_tau_at k (ri_pack_candidate k) G H T U B" by (rule ri_pack_candidate_tau, fact mid)
  from tau_at attack obtain Z where run_at: "ri_sem_tau_star k G H T B Z" and rr: "ri_pack_candidate k G H T A Z"
    unfolding ri_nwss_tau_at_def by blast
  show ?thesis by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule conjI, fact recv_at, rule conjI, fact chy, rule conjI, fact run_at, fact rr)
qed

text \<open>At the root there are no handle references. Both original input
  clauses follow, with no restriction on the resources, actual residuals,
  values or fresh challenge indices. This is not the nonempty-world clause.\<close>
lemma ri_pack_empty_ref_public:
  assumes decl: "ri_ref_kind G Map.empty u = Some K"
  shows "\<exists>a. u = RIPublic a"
  using decl by (cases u) auto

lemma ri_pack_candidate_root_nin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G Map.empty T X Y"
  shows "ri_nwss_nin_at k (ri_pack_candidate k) G Map.empty T X Y"
proof -
  from rel obtain c P Q where cp: "ri_config_rep G Map.empty T c P" and cq: "ri_config_rep G Map.empty T c Q"
    and xx: "X = ri_config_class G Map.empty T c P" and yy: "Y = ri_config_class G Map.empty T c Q"
    unfolding ri_pack_candidate_def by blast
  have rel_at: "ri_pack_candidate k G Map.empty T (ri_config_class G Map.empty T c P) (ri_config_class G Map.empty T c Q)"
    by (fact rel[unfolded xx yy])
  show ?thesis unfolding ri_nwss_nin_at_def
  proof (intro allI impI conjI)
    fix u K C w
    assume step_at: "ri_nin_res_step k G Map.empty T X u K C" and decl: "ri_ref_kind G Map.empty w = Some K"
    have chan: "ri_ref_kind G Map.empty u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
    from ri_pack_empty_ref_public[OF chan] obtain a where ua: "u = RIPublic a" by (elim exE)
    from ri_pack_empty_ref_public[OF decl] obtain b where wb: "w = RIPublic b" by (elim exE)
    have dec: "G b = Some K" by (fact decl[unfolded wb ri_ref_kind.simps])
    show "\<exists>A B Z. ri_known_receive_res G Map.empty T K w C A \<and> ri_known_challenge G Map.empty T u w K Y B \<and>
      ri_sem_tau_star k G Map.empty T B Z \<and> ri_pack_candidate k G Map.empty T A Z"
      unfolding ua wb yy by (rule ri_pack_known_public_match, fact rel_at, fact cp, fact cq, fact step_at[unfolded xx ua], fact dec)
  next
    fix u K C d
    assume step_at: "ri_nin_res_step k G Map.empty T X u K C" and df: "d \<notin> dom G"
    have chan: "ri_ref_kind G Map.empty u = Some RINameKind" by (rule ri_nin_step_source_parts(2), fact step_at)
    from ri_pack_empty_ref_public[OF chan] obtain a where ua: "u = RIPublic a" by (elim exE)
    show "\<exists>A B Z. ri_fresh_receive G Map.empty T K C A \<and> ri_fresh_challenge G Map.empty T u d K Y B \<and>
      ri_sem_tau_star k G Map.empty T B Z \<and> ri_pack_candidate k G Map.empty T A Z"
      unfolding ua by (rule ri_pack_fresh_public_match, fact rel, fact step_at[unfolded ua], fact df)
  qed
qed

lemma ri_pack_candidate_root_vin:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G Map.empty T X Y"
  shows "ri_nwss_vin_at k (ri_pack_candidate k) G Map.empty T X Y"
proof -
  from rel obtain c P Q where cp: "ri_config_rep G Map.empty T c P" and cq: "ri_config_rep G Map.empty T c Q"
    and xx: "X = ri_config_class G Map.empty T c P" and yy: "Y = ri_config_class G Map.empty T c Q"
    unfolding ri_pack_candidate_def by blast
  have rel_at: "ri_pack_candidate k G Map.empty T (ri_config_class G Map.empty T c P) (ri_config_class G Map.empty T c Q)" by (fact rel[unfolded xx yy])
  show ?thesis unfolding ri_nwss_vin_at_def
  proof (intro allI impI)
    fix d A v
    assume step_at: "ri_sem_demand_class_step k G Map.empty T X d A" and pay: "ri_sem_supply_ok G Map.empty T d v"
    have pub: "\<And>z u. d z = Some u \<Longrightarrow> \<exists>a. u = RIPublic a"
    proof -
      fix z u assume row: "d z = Some u"
      from ri_sem_supply_row[OF pay row] obtain D where kind: "ri_ref_kind G Map.empty u = Some (RIValueKind D)" by (elim exE conjE)
      show "\<exists>a. u = RIPublic a" by (rule ri_pack_empty_ref_public, fact kind)
    qed
    show "\<exists>B C Z. ri_sem_discharge G Map.empty T d v A B \<and> ri_demand_challenge G Map.empty T d v Y C \<and>
      ri_sem_tau_star k G Map.empty T C Z \<and> ri_pack_candidate k G Map.empty T B Z"
      unfolding yy by (rule ri_pack_demand_public_match, fact rel_at, fact cp, fact cq, fact step_at[unfolded xx], fact pay, rule pub, assumption)
  qed
qed


section \<open>Pack Actual Discharge\<close>

(* Source theory: RI_Pack_Actual_Discharge (v1.1.0). Original body follows. *)

text \<open>Actual substitution square for the entire Pack. This is a graph
  theorem, not a claim that EWBC already preserves the substitution.\<close>
lemma ri_pack_restrict_act_wf:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
  shows "ri_act_wf J T (map (\<lambda>h. RIANew (c h) (the (H h))) hs) (ri_pack_open_env J H c hs) T"
  using fj dist inj dis decl
proof (induction hs arbitrary: J)
  case Nil show ?case by (simp only: list.map ri_pack_open_env.simps, rule ri_act_wf.AHole, fact Nil.prems(1), fact ft)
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
  have big: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have inner: "ri_act_wf ?J T (map (\<lambda>h. RIANew (c h) (the (H h))) hs) (ri_pack_open_env ?J H c hs) T"
    by (rule Cons.IH, fact big, fact dt, fact it, fact dis_tail, fact decl_tail)
  have outer_at: "ri_act_wf J T (RIANew (c h) K # map (\<lambda>h. RIANew (c h) (the (H h))) hs) (ri_pack_open_env ?J H c hs) T"
    by (rule ri_act_wf.ANew, fact Cons.prems(1), fact ft, fact nf, fact inner)
  show ?case using outer_at by (simp only: list.map ri_pack_open_env.simps hk option.sel)
qed

lemma ri_pack_restrict_act_plug:
  "ri_act_plug (map (\<lambda>h. RIANew (c h) (the (H h))) hs) W = ri_pack_restrict H c hs W"
  by (induction hs) (simp_all only: list.map ri_act_plug.simps ri_pack_restrict.simps)

lemma ri_pack_process_act_plug:
  "ri_act_plug (map (\<lambda>h. RIANew (c h) (the (H h))) hs @ [RIAParR (ri_pack_outputs c t hs)]) P = ri_pack_process H c t hs P"
  unfolding ri_act_plug_append ri_act_plug.simps ri_pack_restrict_act_plug ri_pack_process_def by (rule refl)

lemma ri_pack_process_act_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
  shows "ri_act_wf (ri_pack_env G H t) T
    (map (\<lambda>h. RIANew (c h) (the (H h))) hs @ [RIAParR (ri_pack_outputs c t hs)])
    (ri_pack_open_env (ri_pack_env G H t) H c hs) T"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  note lay = ri_pack_open_layout[OF cp tok dist sets]
  have outer_at: "ri_act_wf ?J T (map (\<lambda>h. RIANew (c h) (the (H h))) hs) ?L T"
    by (rule ri_pack_restrict_act_wf, fact lay(1), fact lay(2), fact dist, fact lay(3), fact lay(4), fact lay(5))
  have fw: "ri_proc_wf ?L T (ri_pack_outputs c t hs :: 'd ri_proc)"
    by (rule ri_pack_outputs_wf, fact lay(6), fact lay(2), fact lay(8))
  have inner: "ri_act_wf ?L T [RIAParR (ri_pack_outputs c t hs)] ?L T"
    by (rule ri_act_wf.ARight, fact fw, rule ri_act_wf.AHole, fact lay(6), fact lay(2))
  show ?thesis by (rule ri_act_append[where H="?L" and U=T
      and A="map (\<lambda>h. RIANew (c h) (the (H h))) hs" and B="[RIAParR (ri_pack_outputs c t hs)]"], fact outer_at, fact inner)
qed

lemma ri_pack_value_pair:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
  shows "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
  unfolding ri_subst_pair_def
  by (rule conjI, rule ri_typed_map_id, fact fg, rule ri_value_receive_map, fact ft, fact xf, fact adm)

lemma ri_pack_value_passive:
  assumes wf: "ri_proc_wf G T P" and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
  shows "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P P"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have pair_at: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
    by (rule ri_pack_value_pair, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact xf, fact adm)
  have ext_at: "ri_ctx_extends T (T(x := Some D))" by (rule ri_ctx_fresh_extend, fact xf)
  have agree_at: "ri_maps_agree G T id RI_X id (RI_X(x := v))" using xf unfolding ri_maps_agree_def by (auto simp: fun_upd_apply)
  show ?thesis
    by (rule ri_proc_subst_context_extension, rule ri_proc_subst_identity, fact wf, fact pair_at,
      simp add: ri_ctx_extends_def, fact ext_at, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, fact agree_at)
qed

lemma ri_pack_value_receive_context:
  assumes ctx: "ri_act_wf G T C J U" and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and graph: "ri_proc_subst J (U(x := Some D)) J U id (RI_X(x := v)) A B"
  shows "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) (ri_act_plug C A) (ri_act_plug C B)"
  using ctx xf adm graph
proof (induction rule: ri_act_wf.induct)
  case AHole show ?case unfolding ri_act_plug.simps by (fact AHole.prems(3))
next
  case (ALeft G T C J U P)
  have inner: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ALeft.IH, fact ALeft.prems(1), fact ALeft.prems(2), fact ALeft.prems(3))
  have pg: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P P"
    by (rule ri_pack_value_passive, fact ALeft.hyps(2), fact ALeft.prems(1), fact ALeft.prems(2))
  show ?case unfolding ri_act_plug.simps by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact inner, fact inner, fact pg)
next
  case (ARight G T P C J U)
  have inner: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ARight.IH, fact ARight.prems(1), fact ARight.prems(2), fact ARight.prems(3))
  have pg: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P P"
    by (rule ri_pack_value_passive, fact ARight.hyps(1), fact ARight.prems(1), fact ARight.prems(2))
  show ?case unfolding ri_act_plug.simps by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact inner, fact pg, fact inner)
next
  case (ANew G T r L C J U)
  have inner: "ri_proc_subst (G(r := Some L)) (T(x := Some D)) (G(r := Some L)) T id (RI_X(x := v)) (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ANew.IH, fact ANew.prems(1), fact ANew.prems(2), fact ANew.prems(3))
  have map_eq: "(id(r := r)) = id" by (rule ext, simp add: fun_upd_apply)
  have pair_at: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
    by (rule ri_pack_value_pair, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.prems(1), fact ANew.prems(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_subst.PSNew, fact pair_at, fact ANew.hyps(3), fact ANew.hyps(3), unfold map_eq, fact inner)
qed

text \<open>Public discharge commutes with the fixed Pack at every finite
  handle world, retaining the actual noninjective graph and the prescribed
  result. The trigger chart is fresh in the source, not only the target.\<close>
theorem ri_pack_actual_public_discharge:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep (G(n := Some K)) H T c P"
    and nf: "n \<notin> dom G" and dec: "G b = Some K"
    and tc: "ri_chart_ok (ri_chart_env (G(n := Some K)) H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and graph: "ri_public_discharge_raw G H T n K b c P A"
  shows "ri_proc_subst (ri_pack_env (G(n := Some K)) H t) T (ri_pack_env G H t) T
    (id(n := b)) RI_X (ri_pack_process H c t hs P) (ri_pack_process H c t hs A)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?E = "ri_chart_env G H c"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?C = "map (\<lambda>h. RIANew (c h) (the (H h))) hs @ [RIAParR (ri_pack_outputs c t hs :: 'd ri_proc)]"
  have ca: "ri_config_rep G H T c A" by (rule ri_public_discharge_raw_endpoint, fact nf, fact cp, fact graph)
  have chart: "ri_chart_ok (G(n := Some K)) H c" by (rule ri_config_rep_chart, fact cp)
  have ext: "ri_ctx_extends ?E (ri_chart_env (G(n := Some K)) H c)"
    by (rule ri_chart_public_env_extends, rule ri_ctx_fresh_extend, fact nf, fact chart)
  have tc_small: "ri_chart_ok ?E H t" by (rule ri_chart_public_shrink, fact ext, fact tc)
  have tok: "ri_pack_trigger_ok G H c A A t" by (rule ri_pack_trigger_chart[OF ca ca, THEN iffD2], fact tc_small)
  note lay = ri_pack_open_layout[OF ca tok dist sets]
  have nmem: "n \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update by (rule insertI1)
  have nt: "n \<notin> t ` dom H" using tc nmem unfolding ri_chart_ok_def ri_chart_env_dom by blast
  have nc: "n \<notin> c ` set hs" using chart nmem unfolding ri_chart_ok_def sets by blast
  have nj: "n \<notin> dom ?J" using nf nt unfolding ri_pack_env_dom by blast
  have le: "?L n = ?J n" by (rule ri_pack_open_outside, fact nc)
  have jnone: "?J n = None" using nj unfolding dom_def by simp
  have lnone: "?L n = None" by (rule trans, fact le, fact jnone)
  have nl: "n \<notin> dom ?L" using lnone unfolding dom_def by simp
  have bm: "b \<in> dom G" by (rule domI, fact dec)
  have tb: "b \<notin> t ` dom H" using tc_small bm unfolding ri_chart_ok_def ri_chart_env_dom by blast
  have bj: "?J b = Some K" unfolding ri_pack_env_def using tb dec by simp
  have be: "?E b = Some K" by (rule trans, rule ri_chart_public_at, fact bm, fact dec)
  have bl: "?L b = Some K" by (rule ri_ctx_extends_at, fact lay(7), fact be)
  have big: "ri_proc_subst (?L(n := Some K)) T ?L T (id(n := b)) RI_X P A"
    by (rule ri_name_receive_weaken, fact graph[unfolded ri_public_discharge_raw_def], fact lay(6), fact lay(2), fact lay(7),
      simp add: ri_ctx_extends_def, fact nl, fact bl)
  have ctx: "ri_act_wf ?J T ?C ?L T" by (rule ri_pack_process_act_wf, fact ca, fact tok, fact dist, fact sets)
  have full: "ri_proc_subst (?J(n := Some K)) T ?J T (id(n := b)) RI_X (ri_act_plug ?C P) (ri_act_plug ?C A)"
    by (rule ri_causal_receive_context[where J="?L" and U=T], fact ctx, fact nl, fact bj, fact big)
  have env: "ri_pack_env (G(n := Some K)) H t = ?J(n := Some K)" by (rule ri_pack_env_update_outside, fact nt)
  show ?thesis unfolding env by (fact full[unfolded ri_pack_process_act_plug])
qed

theorem ri_pack_actual_value_discharge:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H (T(x := Some D)) c P"
    and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and tc: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and graph: "ri_value_discharge_raw G H T x D v c P A"
  shows "ri_proc_subst (ri_pack_env G H t) (T(x := Some D)) (ri_pack_env G H t) T
    id (RI_X(x := v)) (ri_pack_process H c t hs P) (ri_pack_process H c t hs A)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?C = "map (\<lambda>h. RIANew (c h) (the (H h))) hs @ [RIAParR (ri_pack_outputs c t hs :: 'd ri_proc)]"
  have ca: "ri_config_rep G H T c A" by (rule ri_value_discharge_raw_endpoint, fact xf, fact cp, fact graph)
  have tok: "ri_pack_trigger_ok G H c A A t" by (rule ri_pack_trigger_chart[OF ca ca, THEN iffD2], fact tc)
  note lay = ri_pack_open_layout[OF ca tok dist sets]
  have big: "ri_proc_subst ?L (T(x := Some D)) ?L T id (RI_X(x := v)) P A"
    by (rule ri_value_receive_weaken, fact graph[unfolded ri_value_discharge_raw_def], fact lay(6), fact lay(2), fact lay(7),
      simp add: ri_ctx_extends_def, fact xf, fact adm)
  have ctx: "ri_act_wf ?J T ?C ?L T" by (rule ri_pack_process_act_wf, fact ca, fact tok, fact dist, fact sets)
  have full: "ri_proc_subst ?J (T(x := Some D)) ?J T id (RI_X(x := v)) (ri_act_plug ?C P) (ri_act_plug ?C A)"
    by (rule ri_pack_value_receive_context[where J="?L" and U=T], fact ctx, fact xf, fact adm, fact big)
  show ?thesis by (fact full[unfolded ri_pack_process_act_plug])
qed

end
