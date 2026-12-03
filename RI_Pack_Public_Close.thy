theory RI_Pack_Public_Close
  imports RI_Pack_Public_Context
begin

lemma ri_pack_restrict_public_new:
  fixes J :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
