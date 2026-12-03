theory RI_Pack_Representative
  imports RI_Pack_Monotonicity
begin

text \<open>Replacement by an actual SC-equivalent representative at
  a fixed chart. Both the packet and all closing binders are preserved.
  The open environment must be the very one used by that enumeration.\<close>
lemma ri_pack_restrict_sc:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and body: "ri_sc (ri_pack_open_env J H c hs) T P Q"
  shows "ri_sc J T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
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
  have inner: "ri_sc (ri_pack_open_env (J(c h := Some K)) H c hs) T P Q"
    by (fact Cons.prems(7)[unfolded ri_pack_open_env.simps hk])
  have sc_tail: "ri_sc (J(c h := Some K)) T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
    by (rule Cons.IH, fact big, fact Cons.prems(2), fact dt, fact it, fact dtail, fact decltail, fact inner)
  have sc_at: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c hs P)) (RIPNew (c h) K (ri_pack_restrict H c hs Q))"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact Cons.prems(2), fact nf, fact sc_tail)
  have kind_eq: "the (H h) = K" using hk by simp
  show ?case unfolding ri_pack_restrict.simps kind_eq by (fact sc_at)
qed

lemma ri_pack_open_extends_chart:
  fixes G :: "'d::fs ri_nctx"
  assumes chart_at: "ri_chart_ok G H c" and tok: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
  shows "ri_ctx_extends (ri_chart_env G H c) (ri_pack_open_env (ri_pack_env G H t) H c hs)"
  unfolding ri_ctx_extends_def
proof (intro allI impI)
  fix a K assume old: "ri_chart_env G H c a = Some K"
  let ?L = "ri_pack_open_env (ri_pack_env G H t) H c hs"
  have inj: "inj_on c (set hs)" using chart_at unfolding sets ri_chart_ok_def by blast
  have tdis: "t ` dom H \<inter> (dom G \<union> c ` dom H) = {}" using tok unfolding ri_chart_ok_def ri_chart_env_dom by blast
  show "?L a = Some K"
  proof (cases "a \<in> c ` dom H")
    case True
    from True obtain h where hm: "h \<in> dom H" and aa: "a = c h" by (elim imageE)
    have mem: "h \<in> set hs" unfolding sets by (fact hm)
    have eq: "?L (c h) = H h" by (rule ri_pack_open_at, fact dist, fact inj, fact mem)
    have old_eq: "ri_chart_env G H c (c h) = H h" by (rule ri_chart_handle_at, fact chart_at, fact hm)
    have hk: "H h = Some K" by (fact old[unfolded aa old_eq])
    show ?thesis unfolding aa eq by (fact hk)
  next
    case False
    have gm: "a \<in> dom G" using old False unfolding ri_chart_env_def by (auto simp: dom_def split: if_splits)
    have ge: "G a = Some K" using old gm unfolding ri_chart_env_def by simp
    have ta: "a \<notin> t ` dom H" using gm tdis by blast
    have outside: "a \<notin> c ` set hs" unfolding sets by (fact False)
    have eq: "?L a = ri_pack_env G H t a" by (rule ri_pack_open_outside, fact outside)
    show ?thesis unfolding eq ri_pack_env_def using ta ge by simp
  qed
qed

lemma ri_pack_process_sc:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and tok: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and sc: "ri_sc (ri_chart_env G H c) T P Q"
  shows "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cp]]
  have fj: "finite (dom ?J)" by (rule ri_pack_env_finite, fact fin(1), fact fin(2))
  have decl: "\<forall>h\<in>set hs. H h \<noteq> None" unfolding sets dom_def by simp
  have fl: "finite (dom ?L)" by (rule ri_pack_open_finite, fact fj, fact decl)
  have inj: "inj_on c (set hs)" using chart_at unfolding sets ri_chart_ok_def by blast
  have cdis: "c ` dom H \<inter> dom G = {}" using chart_at unfolding ri_chart_ok_def by blast
  have tdis: "t ` dom H \<inter> (dom G \<union> c ` dom H) = {}" using tok unfolding ri_chart_ok_def ri_chart_env_dom by blast
  have dis: "c ` set hs \<inter> dom ?J = {}" unfolding sets ri_pack_env_dom using cdis tdis by blast
  have ext: "ri_ctx_extends (ri_chart_env G H c) ?L" by (rule ri_pack_open_extends_chart, fact chart_at, fact tok, fact dist, fact sets)
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have weakened: "ri_sc ?L T P Q" by (rule ri_sc_weaken, fact sc, fact fl, fact fin(3), fact ext, fact tex)
  have rows: "\<forall>h\<in>set hs. ?L (t h) = Some RINameKind \<and> ?L (c h) \<noteq> None"
  proof (rule ballI)
    fix h assume hm: "h \<in> set hs"
    have ht: "h \<in> dom H" using hm unfolding sets by assumption
    have im: "t h \<in> t ` dom H" by (rule imageI, fact ht)
    have out: "t h \<notin> c ` set hs" using im tdis unfolding sets by blast
    have te: "?L (t h) = ?J (t h)" by (rule ri_pack_open_outside, fact out)
    have chan: "?L (t h) = Some RINameKind" unfolding te ri_pack_env_def using im by simp
    have he: "?L (c h) = H h" by (rule ri_pack_open_at, fact dist, fact inj, fact hm)
    have non: "?L (c h) \<noteq> None" unfolding he using ht unfolding dom_def by simp
    show "?L (t h) = Some RINameKind \<and> ?L (c h) \<noteq> None" by (rule conjI, fact chan, fact non)
  qed
  have outputs: "ri_proc_wf ?L T (ri_pack_outputs c t hs)" by (rule ri_pack_outputs_wf, fact fl, fact fin(3), fact rows)
  have body: "ri_sc ?L T (RIPPar (ri_pack_outputs c t hs) P) (RIPPar (ri_pack_outputs c t hs) Q)"
    by (rule ri_sc_par_right, fact outputs, fact weakened)
  show ?thesis unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc, fact fj, fact fin(3), fact dist, fact inj, fact dis, fact decl, fact body)
qed

text \<open>Fixed-chart class representative independence. This proof
  uses EWBC's already checked transitivity, not Root Full Abstraction.\<close>
theorem ri_pack_same_chart_replace:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and ca: "ri_config_rep G H T c A" and cb: "ri_config_rep G H T c B"
    and pe: "ri_config_class G H T c P = ri_config_class G H T c A"
    and qe: "ri_config_class G H T c Q = ri_config_class G H T c B"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
  shows "ri_pack_trigger_ok G H c A B t"
    and "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs A) (ri_pack_process H c t hs B)"
proof -
  have tc: "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  show "ri_pack_trigger_ok G H c A B t" by (rule ri_pack_trigger_chart[OF ca cb, THEN iffD2], fact tc)
  have po: "ri_config_orbit G H T c P c A" by (rule ri_config_class_eq[THEN iffD1], fact cp, fact ca, fact pe)
  have qo: "ri_config_orbit G H T c Q c B" by (rule ri_config_class_eq[THEN iffD1], fact cq, fact cb, fact qe)
  have ps: "ri_sc (ri_chart_env G H c) T P A" by (rule ri_config_orbit_same_chart, fact po)
  have qs: "ri_sc (ri_chart_env G H c) T Q B" by (rule ri_config_orbit_same_chart, fact qo)
  have pa: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs A)"
    by (rule ri_pack_process_sc, fact cp, fact ca, fact tc, fact dist, fact sets, fact ps)
  have qb: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs Q) (ri_pack_process H c t hs B)"
    by (rule ri_pack_process_sc, fact cq, fact cb, fact tc, fact dist, fact sets, fact qs)
  have left_at: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs A) (ri_pack_process H c t hs P)"
    by (rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact pa)
  have right_at: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs Q) (ri_pack_process H c t hs B)"
    by (rule ri_sc_weak_equiv, fact qb)
  have mid: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs A) (ri_pack_process H c t hs Q)"
    by (rule ri_weak_equiv_trans, fact left_at, fact ew)
  show "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs A) (ri_pack_process H c t hs B)"
    by (rule ri_weak_equiv_trans, fact mid, fact right_at)
qed


text \<open>Arbitrary common chart and trigger map, with the original
  enumeration retained. A temporary trigger map avoids BOTH charts.
  The two input class equalities are retained, not replaced by new classes.\<close>
theorem ri_pack_change_representation:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and da: "ri_config_rep G H T d A" and db: "ri_config_rep G H T d B"
    and pe: "ri_config_class G H T c P = ri_config_class G H T d A"
    and qe: "ri_config_class G H T c Q = ri_config_class G H T d B"
    and tok: "ri_pack_trigger_ok G H c P Q t" and vok: "ri_pack_trigger_ok G H d A B v"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
  shows "ri_ewbc k (ri_pack_env G H v) T (ri_pack_process H d v hs A) (ri_pack_process H d v hs B)"
proof -
  let ?E = "ri_pack_env (ri_pack_env G H c) H d"
  note fin = ri_world_finite_parts[OF ri_config_rep_world[OF cp]]
  have f0: "finite (dom (ri_pack_env G H c))" by (rule ri_pack_env_finite, fact fin(1), fact fin(2))
  have fe: "finite (dom ?E)" by (rule ri_pack_env_finite, fact f0, fact fin(2))
  have hsub: "set hs \<subseteq> dom H" unfolding sets by (rule subset_refl)
  from ri_chart_exists[OF fe fin(2)] obtain u where uc: "ri_chart_ok ?E H u" by (elim exE)
  have uinj: "inj_on u (dom H)" using uc unfolding ri_chart_ok_def by blast
  have dis: "u ` dom H \<inter> (dom G \<union> c ` dom H \<union> d ` dom H) = {}"
    using uc unfolding ri_chart_ok_def ri_pack_env_dom by blast
  have uold: "ri_chart_ok (ri_chart_env G H c) H u" unfolding ri_chart_ok_def ri_chart_env_dom using uinj dis by blast
  have uok: "ri_pack_trigger_ok G H c P Q u" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD2], fact uold)
  have ew_u: "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H c u hs P) (ri_pack_process H c u hs Q)"
    by (rule ri_pack_trigger_change[where t=t], fact cp, fact cq, fact tok, fact uok, fact hsub, fact ew)
  have d0: "ri_chart_ok G H d" by (rule ri_config_rep_chart, fact da)
  have d_ok: "ri_chart_ok (ri_pack_env G H u) H d" using d0 dis unfolding ri_chart_ok_def ri_pack_env_dom by blast
  have ex_ab: "\<exists>L M. ri_config_orbit G H T c P d L \<and> ri_config_orbit G H T c Q d M \<and>
    ri_pack_trigger_ok G H d L M u \<and>
    ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H d u hs L) (ri_pack_process H d u hs M)"
    by (rule ri_pack_rechart, fact cp, fact cq, fact uok, fact d_ok, fact hsub, fact ew_u)
  from ex_ab obtain L M where op: "ri_config_orbit G H T c P d L" and oq: "ri_config_orbit G H T c Q d M"
    and ut: "ri_pack_trigger_ok G H d L M u"
    and ew_d: "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H d u hs L) (ri_pack_process H d u hs M)" by (elim exE conjE)
  have dl: "ri_config_rep G H T d L" by (rule ri_config_orbit_rep(2), fact op)
  have dm: "ri_config_rep G H T d M" by (rule ri_config_orbit_rep(2), fact oq)
  have pl: "ri_config_class G H T c P = ri_config_class G H T d L" by (rule ri_config_class_eq[THEN iffD2], fact cp, fact dl, fact op)
  have qm: "ri_config_class G H T c Q = ri_config_class G H T d M" by (rule ri_config_class_eq[THEN iffD2], fact cq, fact dm, fact oq)
  have la: "ri_config_class G H T d L = ri_config_class G H T d A" by (rule trans, fact pl[symmetric], fact pe)
  have mb: "ri_config_class G H T d M = ri_config_class G H T d B" by (rule trans, fact qm[symmetric], fact qe)
  have u_chart: "ri_chart_ok (ri_chart_env G H d) H u"
    by (rule ri_pack_trigger_chart[OF dl dm, THEN iffD1], fact ut)
  have uab: "ri_pack_trigger_ok G H d A B u"
    by (rule ri_pack_trigger_chart[OF da db, THEN iffD2], fact u_chart)
  have ew_ab: "ri_ewbc k (ri_pack_env G H u) T (ri_pack_process H d u hs A) (ri_pack_process H d u hs B)"
    by (rule ri_pack_same_chart_replace(2)[where P=L and Q=M], fact dl, fact dm, fact da, fact db, fact la, fact mb, fact ut, fact dist, fact sets, fact ew_d)
  show ?thesis by (rule ri_pack_trigger_change[where t=u], fact da, fact db, fact uab, fact vok, fact hsub, fact ew_ab)
qed

end
