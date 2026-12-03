theory RI_Pack_Typing
  imports RI_Pack_Candidate
begin

text \<open>All trigger names are public and all chart names are privately
closed. No handle is replaced by a second coordinate, and the original
body is only weakened by the fresh trigger declarations.\<close>
lemma ri_pack_env_dom:
  "dom (ri_pack_env G H t) = dom G \<union> t ` dom H"
  unfolding ri_pack_env_def dom_def by auto

lemma ri_pack_env_finite:
  assumes fg: "finite (dom G)" and fh: "finite (dom H)"
  shows "finite (dom (ri_pack_env G H t))"
  unfolding ri_pack_env_dom using fg fh by simp

fun ri_pack_open_env :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> ri_chart \<Rightarrow> ri_handle list \<Rightarrow> 'd ri_nctx" where
  "ri_pack_open_env J H c [] = J"
| "ri_pack_open_env J H c (h # hs) = ri_pack_open_env (J(c h := H h)) H c hs"

lemma ri_pack_open_outside:
  assumes absent: "a \<notin> c ` set hs"
  shows "ri_pack_open_env J H c hs a = J a"
  using absent
proof (induction hs arbitrary: J)
  case Nil
  show ?case by simp
next
  case (Cons h hs)
  have ah: "a \<noteq> c h" and tail: "a \<notin> c ` set hs" using Cons.prems by auto+
  have eq: "ri_pack_open_env (J(c h := H h)) H c hs a = (J(c h := H h)) a"
    by (rule Cons.IH, fact tail)
  show ?case unfolding ri_pack_open_env.simps eq using ah by simp
qed

lemma ri_pack_open_at:
  assumes dist: "distinct hs" and inj: "inj_on c (set hs)" and mem: "h \<in> set hs"
  shows "ri_pack_open_env J H c hs (c h) = H h"
  using dist inj mem
proof (induction hs arbitrary: J)
  case Nil
  then show ?case by simp
next
  case (Cons j hs)
  have dt: "distinct hs" and jt: "j \<notin> set hs" using Cons.prems(1) by auto+
  have it: "inj_on c (set hs)" using Cons.prems(2) unfolding inj_on_def by auto
  show ?case
  proof (cases "h = j")
    case True
    have absent: "c j \<notin> c ` set hs" using Cons.prems(2) jt unfolding inj_on_def by auto
    have eq: "ri_pack_open_env (J(c j := H j)) H c hs (c j) = (J(c j := H j)) (c j)"
      by (rule ri_pack_open_outside, fact absent)
    show ?thesis unfolding True ri_pack_open_env.simps eq by simp
  next
    case False
    have ht: "h \<in> set hs" using Cons.prems(3) False by simp
    have eq: "ri_pack_open_env (J(c j := H j)) H c hs (c h) = H h"
      by (rule Cons.IH, fact dt, fact it, fact ht)
    show ?thesis unfolding ri_pack_open_env.simps by (fact eq)
  qed
qed

lemma ri_pack_open_finite:
  assumes fj: "finite (dom J)" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
  shows "finite (dom (ri_pack_open_env J H c hs))"
  using fj decl
proof (induction hs arbitrary: J)
  case Nil
  show ?case unfolding ri_pack_open_env.simps by (fact Nil.prems(1))
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(2) by (cases "H h") auto
  have big: "finite (dom (J(c h := H h)))" unfolding hk by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have tail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(2) by simp
  show ?case unfolding ri_pack_open_env.simps by (rule Cons.IH, fact big, fact tail)
qed

lemma ri_pack_restrict_wf:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and body: "ri_proc_wf (ri_pack_open_env J H c hs) T P"
  shows "ri_proc_wf J T (ri_pack_restrict H c hs P)"
  using fj ft dist inj dis decl body
proof (induction hs arbitrary: J)
  case Nil
  show ?case using Nil.prems(7) by simp
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(6) by (cases "H h") auto
  have fresh_at: "c h \<notin> dom J" using Cons.prems(5) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(3) by auto+
  have it: "inj_on c (set hs)" using Cons.prems(4) unfolding inj_on_def by auto
  have notin_at: "c h \<notin> c ` set hs" using Cons.prems(4) ht unfolding inj_on_def by auto
  have dtail: "c ` set hs \<inter> dom (J(c h := Some K)) = {}" using Cons.prems(5) notin_at by auto
  have decltail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(6) by simp
  have big: "finite (dom (J(c h := Some K)))" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have inner: "ri_proc_wf (ri_pack_open_env (J(c h := Some K)) H c hs) T P"
    using Cons.prems(7) unfolding ri_pack_open_env.simps hk by assumption
  have wf_tail: "ri_proc_wf (J(c h := Some K)) T (ri_pack_restrict H c hs P)"
    by (rule Cons.IH, fact big, fact Cons.prems(2), fact dt, fact it, fact dtail, fact decltail, fact inner)
  have result_at: "ri_proc_wf J T (RIPNew (c h) K (ri_pack_restrict H c hs P))"
    by (rule ri_proc_wf.WFNew, fact Cons.prems(1), fact Cons.prems(2), fact fresh_at, fact wf_tail)
  have kind_eq: "the (H h) = K" using hk by simp
  show ?case unfolding ri_pack_restrict.simps kind_eq by (fact result_at)
qed

lemma ri_pack_outputs_wf:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and rows: "\<forall>h\<in>set hs. J (t h) = Some RINameKind \<and> J (c h) \<noteq> None"
  shows "ri_proc_wf J T (ri_pack_outputs c t hs)"
  using rows
proof (induction hs)
  case Nil
  show ?case unfolding ri_pack_outputs.simps by (rule ri_proc_wf.WFZero, fact fj, fact ft)
next
  case (Cons h hs)
  have chan: "J (t h) = Some RINameKind" using Cons.prems by simp
  obtain K where hk: "J (c h) = Some K" using Cons.prems by (cases "J (c h)") auto
  have out_at: "ri_proc_wf J T (RIPNOut (t h) (c h))" by (rule ri_proc_wf.WFNOut, fact fj, fact ft, fact chan, fact hk)
  have tail: "\<forall>j\<in>set hs. J (t j) = Some RINameKind \<and> J (c j) \<noteq> None" using Cons.prems by simp
  show ?case unfolding ri_pack_outputs.simps by (rule ri_proc_wf.WFPar, fact fj, fact ft, fact out_at, rule Cons.IH, fact tail)
qed

theorem ri_pack_process_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
  shows "ri_proc_wf (ri_pack_env G H t) T (ri_pack_process H c t hs P)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF world_at]
  have fj: "finite (dom ?J)" by (rule ri_pack_env_finite, fact fin(1), fact fin(2))
  have decl: "\<forall>h\<in>set hs. H h \<noteq> None" unfolding sets dom_def by simp
  have fl: "finite (dom ?L)" by (rule ri_pack_open_finite, fact fj, fact decl)
  have inj: "inj_on c (set hs)" using chart_at unfolding sets ri_chart_ok_def by blast
  have cdis: "c ` dom H \<inter> dom G = {}" using chart_at unfolding ri_chart_ok_def by blast
  have tdis: "t ` dom H \<inter> (dom G \<union> c ` dom H) = {}"
    using tok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def by auto
  have dis: "c ` set hs \<inter> dom ?J = {}" unfolding sets ri_pack_env_dom using cdis tdis by blast
  have ext: "ri_ctx_extends (ri_chart_env G H c) ?L"
    unfolding ri_ctx_extends_def
  proof (intro allI impI)
    fix a K assume old: "ri_chart_env G H c a = Some K"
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
      have eq: "?L a = ?J a" by (rule ri_pack_open_outside, fact outside)
      show ?thesis unfolding eq ri_pack_env_def using ta ge by simp
    qed
  qed
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have body: "ri_proc_wf ?L T P"
    by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cp, fact fl, fact fin(3), fact ext, fact tex)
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
  have both: "ri_proc_wf ?L T (RIPPar (ri_pack_outputs c t hs) P)"
    by (rule ri_proc_wf.WFPar, fact fl, fact fin(3), fact outputs, fact body)
  show ?thesis unfolding ri_pack_process_def
    by (rule ri_pack_restrict_wf, fact fj, fact fin(3), fact dist, fact inj, fact dis, fact decl, fact both)
qed

end
