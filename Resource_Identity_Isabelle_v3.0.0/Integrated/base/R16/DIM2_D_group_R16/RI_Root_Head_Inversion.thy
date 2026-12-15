theory RI_Root_Head_Inversion
  imports RI_Pack_Candidate
begin

section \<open>Pack Typing\<close>

(* Source theory: RI_Pack_Typing (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Root FA Bridge\<close>

(* Source theory: RI_Root_FA_Bridge (v1.1.0). Original body follows. *)

text \<open>The exact two proof obligations still missing from Root-FA.
The actual original full-context family and the explicit Pack candidate
are used; neither premise is asserted as a theorem here.\<close>
theorem ri_root_fa_if_context_and_pack:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ctx_at: "\<And>J V L U C A B. ri_root_nwss k (L :: 'd ri_nctx) U A B \<Longrightarrow> ri_ctx_wf J V C L U \<Longrightarrow>
    ri_root_nwss k J V (ri_ctx_plug C A) (ri_ctx_plug C B)"
    and pack9: "ri_nwss k (ri_pack_candidate k :: 'd ri_nwss_family)"
  shows "ri_ewbc k G T P Q \<longleftrightarrow> ri_root_nwss k G T P Q"
proof (rule iffI)
  assume ew: "ri_ewbc k G T P Q"
  show "ri_root_nwss k G T P Q" by (rule ri_root_completeness_if_pack, fact pack9, fact ew)
next
  assume rel: "ri_root_nwss k G T P Q"
  have fam: "ri_weak_family k True (ri_root_nwss k :: 'd ri_relation_family)"
    by (rule ri_root_family_if_context[where k=k], fact ctx_at)
  show "ri_ewbc k G T P Q" by (rule ri_weak_equivI, fact fam, fact rel)
qed


section \<open>Root Actual Discharge\<close>

(* Source theory: RI_Root_Actual_Discharge (v1.1.0). Original body follows. *)

text \<open>Root continuation obligations: retain the actual source receive
  graph, rather than replacing a noninjective receive by a permutation.
  These lemmas do not assume prefix compatibility or Root Soundness.\<close>
lemma ri_root_nwss_name_discharge:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k (G(n := Some K)) T P Q"
    and nf: "n \<notin> dom G" and decl: "G b = Some K"
    and gp: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
    and gq: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B"
  shows "ri_root_nwss k G T A B"
proof -
  let ?c = ri_root_chart
  let ?J = "G(n := Some K)"
  have cp: "ri_config_rep ?J Map.empty T ?c P"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep ?J Map.empty T ?c Q"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have raw_p: "ri_public_discharge_raw G Map.empty T n K b ?c P A"
    unfolding ri_public_discharge_raw_def ri_root_env by (fact gp)
  have raw_q: "ri_public_discharge_raw G Map.empty T n K b ?c Q B"
    unfolding ri_public_discharge_raw_def ri_root_env by (fact gq)
  have dp: "ri_public_discharge G Map.empty T n K b (ri_root_class ?J T P) (ri_root_class G T A)"
    unfolding ri_root_class_def
    by (rule ri_public_dischargeI, fact nf, fact decl, fact cp, fact raw_p)
  have dq: "ri_public_discharge G Map.empty T n K b (ri_root_class ?J T Q) (ri_root_class G T B)"
    unfolding ri_root_class_def
    by (rule ri_public_dischargeI, fact nf, fact decl, fact cq, fact raw_q)
  note fld = ri_nwss_obligations_parts(6)[OF ri_nwss_equiv_parts(4)[OF rel[unfolded ri_root_nwss_def]]]
  show ?thesis unfolding ri_root_nwss_def
    using fld dp dq unfolding ri_nwss_pdis_at_def by blast
qed

lemma ri_root_nwss_value_discharge:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k G (T(x := Some D)) P Q"
    and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and gp: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
    and gq: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) Q B"
  shows "ri_root_nwss k G T A B"
proof -
  let ?c = ri_root_chart
  let ?U = "T(x := Some D)"
  have cp: "ri_config_rep G Map.empty ?U ?c P"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep G Map.empty ?U ?c Q"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have raw_p: "ri_value_discharge_raw G Map.empty T x D v ?c P A"
    unfolding ri_value_discharge_raw_def ri_root_env by (fact gp)
  have raw_q: "ri_value_discharge_raw G Map.empty T x D v ?c Q B"
    unfolding ri_value_discharge_raw_def ri_root_env by (fact gq)
  have dp: "ri_value_discharge G Map.empty T x D v (ri_root_class G ?U P) (ri_root_class G T A)"
    unfolding ri_root_class_def
    by (rule ri_value_dischargeI, fact xf, fact adm, fact cp, fact raw_p)
  have dq: "ri_value_discharge G Map.empty T x D v (ri_root_class G ?U Q) (ri_root_class G T B)"
    unfolding ri_root_class_def
    by (rule ri_value_dischargeI, fact xf, fact adm, fact cq, fact raw_q)
  note fld = ri_nwss_obligations_parts(7)[OF ri_nwss_equiv_parts(4)[OF rel[unfolded ri_root_nwss_def]]]
  show ?thesis unfolding ri_root_nwss_def
    using fld dp dq unfolding ri_nwss_vdis_at_def by blast
qed

lemma ri_root_nwss_name_receive:
  assumes rel: "ri_root_nwss k (G(n := Some K)) T P Q"
    and nf: "n \<notin> dom G" and decl: "G b = Some K"
    and gp: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  shows "\<exists>B. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B \<and> ri_root_nwss k G T A B"
proof -
  have pair_at: "ri_subst_pair (G(n := Some K)) T G T (id(n := b)) RI_X"
    by (rule ri_proc_subst_pair, fact gp)
  have wf: "ri_proc_wf (G(n := Some K)) T Q" by (rule ri_root_nwss_typed(2), fact rel)
  from ri_proc_subst_total[OF wf pair_at] obtain B where gq: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B" by (elim exE)
  have rr: "ri_root_nwss k G T A B"
    by (rule ri_root_nwss_name_discharge[where n=n and K=K and b=b], fact rel, fact nf, fact decl, fact gp, fact gq)
  show ?thesis by (rule exI[where x=B], rule conjI, fact gq, fact rr)
qed

lemma ri_root_nwss_value_receive:
  assumes rel: "ri_root_nwss k G (T(x := Some D)) P Q"
    and xf: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and gp: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
  shows "\<exists>B. ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) Q B \<and> ri_root_nwss k G T A B"
proof -
  have pair_at: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
    by (rule ri_proc_subst_pair, fact gp)
  have wf: "ri_proc_wf G (T(x := Some D)) Q" by (rule ri_root_nwss_typed(2), fact rel)
  from ri_proc_subst_total[OF wf pair_at] obtain B where gq: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) Q B" by (elim exE)
  have rr: "ri_root_nwss k G T A B"
    by (rule ri_root_nwss_value_discharge[where x=x and D=D and v=v], fact rel, fact xf, fact adm, fact gp, fact gq)
  show ?thesis by (rule exI[where x=B], rule conjI, fact gq, fact rr)
qed

text \<open>Both actual fresh receive graphs, with a prescribed fresh name.
  The closed result is compared at the original root world.\<close>
lemma ri_root_nwss_fresh_receive:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k (G(n := Some K)) T P Q"
    and nf: "n \<notin> dom G" and mf: "m \<notin> dom G"
    and gp: "ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X P A"
  shows "\<exists>B. ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X Q B \<and>
    ri_root_nwss k G T (RIPNew m K A) (RIPNew m K B)"
proof -
  let ?c = ri_root_chart
  have cp: "ri_config_rep (G(n := Some K)) Map.empty T ?c P"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(1), fact rel)
  have cq: "ri_config_rep (G(n := Some K)) Map.empty T ?c Q"
    by (rule ri_root_rep_iff[THEN iffD2], rule ri_root_nwss_typed(2), fact rel)
  have fresh_at: "m \<notin> dom (ri_chart_env G Map.empty ?c)" unfolding ri_root_env by (fact mf)
  from ri_fresh_receive_subst[OF cp nf fresh_at] obtain A0 where
    ga: "ri_proc_subst ((ri_chart_env G Map.empty ?c)(n := Some K)) T ((ri_chart_env G Map.empty ?c)(m := Some K)) T (id(n := m)) RI_X P A0"
    and ea: "ri_config_class G Map.empty T ?c (RIPNew n K P) = ri_config_class G Map.empty T ?c (RIPNew m K A0)" by (elim exE conjE)
  have aa: "A0 = A" by (rule ri_proc_subst_unique, fact ga[unfolded ri_root_env], fact gp)
  from ri_fresh_receive_subst[OF cq nf fresh_at] obtain B where
    gb: "ri_proc_subst ((ri_chart_env G Map.empty ?c)(n := Some K)) T ((ri_chart_env G Map.empty ?c)(m := Some K)) T (id(n := m)) RI_X Q B"
    and eb: "ri_config_class G Map.empty T ?c (RIPNew n K Q) = ri_config_class G Map.empty T ?c (RIPNew m K B)" by (elim exE conjE)
  have rr0: "ri_root_nwss k G T (RIPNew n K P) (RIPNew n K Q)" by (rule ri_root_nwss_new, fact nf, fact rel)
  have rr: "ri_root_nwss k G T (RIPNew m K A) (RIPNew m K B)"
    unfolding ri_root_nwss_def ri_root_class_def
    by (fact rr0[unfolded ri_root_nwss_def ri_root_class_def ea aa eb])
  show ?thesis by (rule exI[where x=B], rule conjI, fact gb[unfolded ri_root_env], fact rr)
qed

text \<open>Actual primitive completion, including an arbitrary chosen
  provider enumeration and the original aggregate; no injection assumption
  on the name receive, and no choice of a different attacking derivative.\<close>
theorem ri_root_nwss_ncom_continuation:
  assumes rel: "ri_root_nwss k (G(n := Some K)) T P Q"
    and ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and decl: "G b = Some K"
    and gp: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
  shows "\<exists>B. ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B \<and>
    ri_red k G T (RIPPar (RIPNOut a b) (RIPNIn a n K Q)) B \<and> ri_root_nwss k G T A B"
proof -
  from ri_root_nwss_name_receive[OF rel nf decl gp] obtain B where gb: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X Q B" and rr: "ri_root_nwss k G T A B" by (elim exE conjE)
  have edge: "ri_red k G T (RIPPar (RIPNOut a b) (RIPNIn a n K Q)) B"
    by (rule ri_red.Prim, rule ri_prim.NCom, fact ch, fact decl, fact nf, fact gb)
  show ?thesis by (rule exI[where x=B], rule conjI, fact gb, rule conjI, fact edge, fact rr)
qed

theorem ri_root_nwss_vsync_continuation:
  assumes rel: "ri_root_nwss k G (T(x := Some D)) P Q"
    and en: "ri_provider_enum k e rs" and pay: "ri_payload_resources G T k e u"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T"
    and gp: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P A"
  shows "\<exists>B. ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) Q B \<and>
    ri_red k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x Q)) B \<and> ri_root_nwss k G T A B"
proof -
  have adm: "ri_value_adm T (ri_aggregate k e u) D" by (rule ri_aggregate_adm, fact dim, fact pay)
  from ri_root_nwss_value_receive[OF rel xf adm gp] obtain B where gb: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) Q B" and rr: "ri_root_nwss k G T A B" by (elim exE conjE)
  have edge: "ri_red k G T (RIPPar (ri_provider_list e u rs) (RIPVIn e x Q)) B"
    by (rule ri_red.Prim, rule ri_prim.VSync, fact en, fact pay, fact dim, fact xf, fact gb)
  show ?thesis by (rule exI[where x=B], rule conjI, fact gb, rule conjI, fact edge, fact rr)
qed


section \<open>Root Head Inversion\<close>

(* Source theory: RI_Root_Head_Inversion (v1.1.0). Original body follows. *)

text \<open>Tag support of the actual active positions. This is an
  observation on certificates, not a replacement transition system.
  In particular replication is opaque until Spawn.\<close>
definition ri_active_tags where
  "ri_active_tags P = {t. ri_prefix_positions t P \<noteq> {}}"

lemma ri_active_tags_par [simp]:
  "ri_active_tags (RIPPar P Q) = ri_active_tags P \<union> ri_active_tags Q"
  unfolding ri_active_tags_def ri_prefix_positions_par ri_path_prefix_def by auto

lemma ri_active_tags_new [simp]:
  "ri_active_tags (RIPNew n K P) = ri_active_tags P"
  unfolding ri_active_tags_def ri_prefix_positions_new ri_path_prefix_def by auto

lemma ri_active_tags_heads [simp]:
  "ri_active_tags (RIPZero :: 'd::fs ri_proc) = {}"
  "ri_active_tags (RIPNOut a b :: 'd ri_proc) = {RITagNOut}"
  "ri_active_tags (RIPVOut a v :: 'd ri_proc) = {RITagVOut}"
  "ri_active_tags (RIPNIn a n K P :: 'd ri_proc) = {RITagNIn}"
  "ri_active_tags (RIPVIn e x P :: 'd ri_proc) = {RITagVIn}"
  "ri_active_tags (RIPNGuard c P :: 'd ri_proc) = {RITagNGuard}"
  "ri_active_tags (RIPVGuard d P :: 'd ri_proc) = {RITagVGuard}"
  "ri_active_tags (RIPRep P :: 'd ri_proc) = {RITagRep}"
  unfolding ri_active_tags_def
  by (auto simp: ri_prefix_positions_zero ri_prefix_positions_nout ri_prefix_positions_vout
      ri_prefix_positions_nin ri_prefix_positions_vin ri_prefix_positions_nguard
      ri_prefix_positions_vguard ri_prefix_positions_rep split: if_splits)

lemma ri_route_nonempty_iff:
  assumes bij: "ri_route_bij A B M"
  shows "A \<noteq> {} \<longleftrightarrow> B \<noteq> {}"
  using ri_route_bij_parts(1,2)[OF bij] by auto

lemma ri_active_tags_sc:
  assumes sc: "ri_sc G T P Q"
  shows "ri_active_tags P = ri_active_tags Q"
proof -
  from ri_sc_route_exists[OF sc] obtain c M where rr: "ri_sc_route G T P Q c M" by (elim exE)
  show ?thesis
  proof (rule set_eqI)
    fix t
    have bij: "ri_route_bij (ri_prefix_positions t P) (ri_prefix_positions t Q) (ri_prefix_route t c)"
      by (rule ri_sc_prefix_route_bij, fact rr)
    show "(t \<in> ri_active_tags P) = (t \<in> ri_active_tags Q)"
      unfolding ri_active_tags_def mem_Collect_eq by (rule ri_route_nonempty_iff, fact bij)
  qed
qed

lemma ri_provider_tags_nonempty:
  assumes ne: "rs \<noteq> []"
  shows "RITagVOut \<in> ri_active_tags (ri_provider_list e u rs :: 'd::fs ri_proc)"
  using ne by (cases rs) simp_all

text \<open>Every real reduction requires a head that cannot occur in an
  isolated input. This covers all SC intermediates and all finite active
  contexts. In the VSync case the resource class list is nonempty.\<close>
lemma ri_prim_required_tag:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prim: "ri_prim k G T P Q"
  shows "ri_active_tags P \<inter> {RITagRep,RITagNGuard,RITagVGuard,RITagNOut,RITagVOut} \<noteq> {}"
  using prim
proof (induction rule: ri_prim.induct)
  case NCom show ?case by simp
next
  case Spawn show ?case by simp
next
  case NGTrue show ?case by simp
next
  case NGFalse show ?case by simp
next
  case VGTrue show ?case by simp
next
  case VGFalse show ?case by simp
next
  case (VSync k e rs G T u D x P Q)
  have sets: "set rs = ri_resources k e" using VSync.hyps(1) unfolding ri_provider_enum_def by blast
  have ne: "rs \<noteq> []" using sets ri_resources_nonempty[of k e] by auto
  have hit: "RITagVOut \<in> ri_active_tags (ri_provider_list e u rs :: 'd ri_proc)"
    by (rule ri_provider_tags_nonempty, fact ne)
  show ?case using hit by auto
qed

lemma ri_red_required_tag:
  assumes step_at: "ri_red k G T P Q"
  shows "ri_active_tags P \<inter> {RITagRep,RITagNGuard,RITagVGuard,RITagNOut,RITagVOut} \<noteq> {}"
  using step_at
proof (induction rule: ri_red.induct)
  case Prim show ?case by (rule ri_prim_required_tag, fact Prim.hyps)
next
  case ActLeft show ?case using ActLeft.IH by auto
next
  case ActRight show ?case using ActRight.IH by auto
next
  case ActNew show ?case using ActNew.IH by simp
next
  case RedCong
  show ?case using RedCong.IH ri_active_tags_sc[OF RedCong.hyps(1)] by metis
qed

lemma ri_isolated_nin_no_red:
  "\<not> ri_red k G T (RIPNIn a n K P) Q"
  by (rule notI, drule ri_red_required_tag, simp)
lemma ri_isolated_vin_no_red:
  "\<not> ri_red k G T (RIPVIn e x P) Q"
  by (rule notI, drule ri_red_required_tag, simp)

fun ri_visible_required_tags :: "'d ri_action \<Rightarrow> ri_prefix_tag set" where
  "ri_visible_required_tags RITau = {}"
| "ri_visible_required_tags (RIANIn a n K) = {RITagNIn}"
| "ri_visible_required_tags (RIADemand d) = {RITagVIn}"
| "ri_visible_required_tags (RIANOut a b) = {RITagNOut}"
| "ri_visible_required_tags (RIAVOut a v) = {RITagVOut}"
| "ri_visible_required_tags (RIABOut a b K) = {RITagNOut}"

lemma ri_lts_required_tags:
  assumes edge: "ri_lts k G T P l Q"
  shows "ri_visible_required_tags l \<subseteq> ri_active_tags P"
  using edge
proof (induction rule: ri_lts.induct)
  case LNIn show ?case by simp
next
  case LVIn show ?case by simp
next
  case LVOut show ?case by simp
next
  case LNOut show ?case by simp
next
  case LPar show ?case using LPar.IH by auto
next
  case LRes show ?case using LRes.IH by simp
next
  case LOpen show ?case using LOpen.IH by simp
next
  case LCong
  note eq = ri_active_tags_sc[OF LCong.hyps(1)]
  show ?case unfolding eq by (fact LCong.IH)
next
  case LTau show ?case by simp
next
  case LVFill show ?case using LVFill.IH by auto
qed

text \<open>Inversion of the action sort, not yet inversion of the binder
  or the derivative. The latter must retain the actual SC route.\<close>
lemma ri_isolated_nin_action:
  assumes edge: "ri_lts k G T (RIPNIn a n K P) l Q"
  shows "\<exists>b m L. l = RIANIn b m L"
proof -
  have req: "ri_visible_required_tags l \<subseteq> {RITagNIn}"
    using ri_lts_required_tags[OF edge] by simp
  have not_tau: "l \<noteq> RITau"
  proof (rule notI)
    assume eq: "l = RITau"
    have red: "ri_red k G T (RIPNIn a n K P) Q" by (rule ri_lts_tau_reflection_aux[OF edge, THEN mp], fact eq)
    show False by (rule notE[OF ri_isolated_nin_no_red red])
  qed
  show ?thesis using req not_tau by (cases l) auto
qed

lemma ri_isolated_vin_action:
  assumes edge: "ri_lts k G T (RIPVIn e x P) l Q"
  shows "\<exists>d. l = RIADemand d"
proof -
  have req: "ri_visible_required_tags l \<subseteq> {RITagVIn}"
    using ri_lts_required_tags[OF edge] by simp
  have not_tau: "l \<noteq> RITau"
  proof (rule notI)
    assume eq: "l = RITau"
    have red: "ri_red k G T (RIPVIn e x P) Q" by (rule ri_lts_tau_reflection_aux[OF edge, THEN mp], fact eq)
    show False by (rule notE[OF ri_isolated_vin_no_red red])
  qed
  show ?thesis using req not_tau by (cases l) auto
qed

lemma ri_isolated_ng_action:
  assumes edge: "ri_lts k G T (RIPNGuard c P) l Q"
  shows "l = RITau"
  using ri_lts_required_tags[OF edge] by (cases l) auto
lemma ri_isolated_vg_action:
  assumes edge: "ri_lts k G T (RIPVGuard c P) l Q"
  shows "l = RITau"
  using ri_lts_required_tags[OF edge] by (cases l) auto
lemma ri_isolated_rep_action:
  assumes edge: "ri_lts k G T (RIPRep P) l Q"
  shows "l = RITau"
  using ri_lts_required_tags[OF edge] by (cases l) auto

end
