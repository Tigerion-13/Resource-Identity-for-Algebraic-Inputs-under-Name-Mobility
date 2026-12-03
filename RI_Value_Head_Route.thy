theory RI_Value_Head_Route
  imports RI_Value_Head_Continuation
begin

definition ri_vin_view where
  "ri_vin_view B T P i L \<longleftrightarrow> (\<exists>A. ri_free_leaf P i A \<and> ri_vin_head_eq B T A L)"

lemma ri_vin_view_position:
  "ri_vin_view B T P i L \<Longrightarrow> i \<in> ri_all_positions P"
  unfolding ri_vin_view_def by (blast intro: ri_free_leaf_position)

lemma ri_vin_view_typed:
  assumes h: "ri_vin_view B T P i L"
  shows "ri_proc_wf B T L"
  using h unfolding ri_vin_view_def by (meson ri_vin_head_eq_sc ri_sc_target)

lemma ri_vin_view_left [simp]:
  "ri_vin_view B T (RIPPar P Q) (RIBLeft # i) L \<longleftrightarrow> ri_vin_view B T P i L"
  unfolding ri_vin_view_def by simp
lemma ri_vin_view_right [simp]:
  "ri_vin_view B T (RIPPar P Q) (RIBRight # i) L \<longleftrightarrow> ri_vin_view B T Q i L"
  unfolding ri_vin_view_def by simp
lemma ri_vin_view_new:
  assumes nf: "r \<notin> dom B"
  shows "ri_vin_view B T (RIPNew r K P) (RIBBody # i) L \<longleftrightarrow> ri_vin_view B T P i L"
proof (rule iffI)
  assume h: "ri_vin_view B T (RIPNew r K P) (RIBBody # i) L"
  show "ri_vin_view B T P i L" using h unfolding ri_vin_view_def ri_free_leaf_new by blast
next
  assume h: "ri_vin_view B T P i L"
  from h obtain A where leaf: "ri_free_leaf P i A" and eq: "ri_vin_head_eq B T A L"
    unfolding ri_vin_view_def by (elim exE conjE)
  have aw: "ri_proc_wf B T A" by (rule ri_sc_source, rule ri_vin_head_eq_sc, fact eq)
  have names: "ri_proc_names A \<subseteq> dom B" by (rule ri_proc_wf_names, fact aw)
  have absent: "r \<notin> ri_proc_names A" using names nf by blast
  have outer: "ri_free_leaf (RIPNew r K P) (RIBBody # i) A"
    by (rule ri_free_leaf.FLNew, fact leaf, fact absent)
  show "ri_vin_view B T (RIPNew r K P) (RIBBody # i) L" unfolding ri_vin_view_def
    by (rule exI[where x=A], rule conjI, fact outer, fact eq)
qed

lemma ri_vin_view_root:
  assumes root: "[] \<in> ri_all_positions P"
  shows "ri_vin_view B T P i L \<longleftrightarrow> i = [] \<and> ri_vin_head_eq B T P L"
  unfolding ri_vin_view_def ri_free_leaf_root[OF root] by auto

lemma ri_vin_head_eq_other:
  "\<not> ri_vin_head_eq B T (RIPVOut a v :: 'd::fs ri_proc) L"
  "\<not> ri_vin_head_eq B T (RIPNOut a b :: 'd::fs ri_proc) L"
  "\<not> ri_vin_head_eq B T (RIPNIn a n K P) L"
  "\<not> ri_vin_head_eq B T (RIPNGuard c P) L"
  "\<not> ri_vin_head_eq B T (RIPVGuard d P) L"
  "\<not> ri_vin_head_eq B T (RIPRep P) L"
  unfolding ri_vin_head_eq_def by (auto simp: ri_proc.eq_iff)

lemma ri_vin_view_other:
  "\<not> ri_vin_view B T (RIPVOut a v :: 'd::fs ri_proc) i L"
  "\<not> ri_vin_view B T (RIPNOut a b :: 'd::fs ri_proc) i L"
  "\<not> ri_vin_view B T (RIPNIn a n K P) i L"
  "\<not> ri_vin_view B T (RIPNGuard c P) i L"
  "\<not> ri_vin_view B T (RIPVGuard d P) i L"
  "\<not> ri_vin_view B T (RIPRep P) i L"
  by (simp_all add: ri_vin_view_root ri_vin_head_eq_other)

lemma ri_vin_head_eq_local_iff:
  fixes G :: "'d::fs ri_nctx"
  assumes ext: "ri_ctx_extends B G" and xf: "x \<notin> dom T" and dim: "ri_input_dim G e D"
    and sc: "ri_sc G (T(x := Some D)) P Q"
  shows "ri_vin_head_eq B T (RIPVIn e x P) L \<longleftrightarrow> ri_vin_head_eq B T (RIPVIn e x Q) L"
proof (rule iffI)
  assume rel: "ri_vin_head_eq B T (RIPVIn e x P) L"
  have wf: "ri_proc_wf B T (RIPVIn e x P)" by (rule ri_sc_source, rule ri_vin_head_eq_sc, fact rel)
  have pq: "ri_vin_head_eq B T (RIPVIn e x P) (RIPVIn e x Q)"
    by (rule ri_vin_head_eq_local, fact ext, fact xf, fact dim, fact sc, fact wf)
  show "ri_vin_head_eq B T (RIPVIn e x Q) L"
    by (rule ri_vin_head_eq_trans, rule ri_vin_head_eq_sym, fact pq, fact rel)
next
  assume rel: "ri_vin_head_eq B T (RIPVIn e x Q) L"
  have wf: "ri_proc_wf B T (RIPVIn e x Q)" by (rule ri_sc_source, rule ri_vin_head_eq_sc, fact rel)
  have qp: "ri_vin_head_eq B T (RIPVIn e x Q) (RIPVIn e x P)"
    by (rule ri_vin_head_eq_local, fact ext, fact xf, fact dim, rule ri_sc.SCSym, fact sc, fact wf)
  show "ri_vin_head_eq B T (RIPVIn e x P) L"
    by (rule ri_vin_head_eq_trans, rule ri_vin_head_eq_sym, fact qp, fact rel)
qed

text \<open>The original all-occurrence certificate preserves the selected
free input abstraction modulo direct continuation congruence. The base
public environment stays fixed even when the actual SC proof goes under
an active restriction.\<close>
theorem ri_sc_vin_view:
  assumes sc: "ri_all_sc_route G T P Q c M" and pair: "(i,j) \<in> M"
    and ext: "ri_ctx_extends B G"
  shows "ri_vin_view B T P i L \<longleftrightarrow> ri_vin_view B T Q j L"
  using sc pair ext
proof (induction arbitrary: i j rule: ri_all_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems(1) by simp
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems(1) obtain b where l: "(i,b) \<in> m1" and rr: "(b,j) \<in> m2"
    by (auto simp only: ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_vin_view B T P i L \<longleftrightarrow> ri_vin_view B T Q b L"
    by (rule SCTrans.IH(1), fact l, fact SCTrans.prems(2))
  have e2: "ri_vin_view B T Q b L \<longleftrightarrow> ri_vin_view B T R j L"
    by (rule SCTrans.IH(2), fact rr, fact SCTrans.prems(2))
  show ?case by (rule trans, fact e1, fact e2)
next
  case SCParUnit
  show ?case using SCParUnit.prems(1) by auto
next
  case SCParComm
  show ?case using SCParComm.prems(1) by auto
next
  case SCParAssoc
  show ?case using SCParAssoc.prems(1) by auto
next
  case SCNewUnit
  show ?case using SCNewUnit.prems(1) by simp
next
  case (SCNewComm a G b T K D P)
  have af: "a \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCNewComm.prems(2), fact SCNewComm.hyps(1))
  have bf: "b \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCNewComm.prems(2), fact SCNewComm.hyps(2))
  show ?case using SCNewComm.prems(1) by (auto simp: ri_vin_view_new[OF af] ri_vin_view_new[OF bf])
next
  case (SCExtr a G P T K Q)
  have af: "a \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCExtr.prems(2), fact SCExtr.hyps(1))
  show ?case using SCExtr.prems(1) by (auto simp: ri_vin_view_new[OF af])
next
  case SCAlgOut
  show ?case by (simp add: ri_vin_view_other)
next
  case SCAlgNGuard
  show ?case by (simp add: ri_vin_view_other)
next
  case SCAlgVGuard
  show ?case by (simp add: ri_vin_view_other)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case by (simp add: ri_vin_view_other)
next
  case (SCNew G T a K P Q c1 m1)
  have af: "a \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCNew.prems(2), fact SCNew.hyps(3))
  have eg: "ri_ctx_extends B (G(a := Some K))"
    using SCNew.prems(2) SCNew.hyps(3) unfolding ri_ctx_extends_def dom_def by (auto simp: fun_upd_apply)
  show ?case using SCNew.prems(1) SCNew.IH[OF _ eg] by (auto simp: ri_vin_view_new[OF af])
next
  case SCNIn
  show ?case by (simp add: ri_vin_view_other)
next
  case (SCVIn G T e D x P Q c1 m1)
  have body: "ri_sc G (T(x := Some D)) P Q" by (rule ri_all_sc_route_forget, fact SCVIn.hyps(5))
  have eq: "ri_vin_head_eq B T (RIPVIn e x P) L \<longleftrightarrow> ri_vin_head_eq B T (RIPVIn e x Q) L"
    by (rule ri_vin_head_eq_local_iff, fact SCVIn.prems(2), fact SCVIn.hyps(4), fact SCVIn.hyps(3), fact body)
  show ?case using SCVIn.prems(1) by (simp add: ri_vin_view_root eq)
next
  case SCNGuard
  show ?case by (simp add: ri_vin_view_other)
next
  case SCVGuard
  show ?case by (simp add: ri_vin_view_other)
qed

lemma ri_vin_view_sc_singleton:
  assumes sc: "ri_sc G T P Q" and ext: "ri_ctx_extends B G"
    and view: "ri_vin_view B T P i L" and one: "ri_all_positions P = {i}"
  shows "\<exists>j. ri_all_positions Q = {j} \<and> ri_vin_view B T Q j L"
proof -
  from ri_sc_route_exists[OF sc] obtain c M where rr: "ri_sc_route G T P Q c M" by (elim exE)
  from ri_all_sc_route_lift[OF rr] obtain N where all_at: "ri_all_sc_route G T P Q c N" by (elim exE)
  have bij: "ri_route_bij (ri_all_positions P) (ri_all_positions Q) N" by (rule ri_all_sc_route_bij, fact all_at)
  have im: "i \<in> ri_all_positions P" unfolding one by simp
  have pair: "(i,ri_route_at N i) \<in> N" by (rule ri_route_at_pair, fact bij, fact im)
  have v: "ri_vin_view B T Q (ri_route_at N i) L"
    by (rule ri_sc_vin_view[OF all_at pair ext, THEN iffD1], fact view)
  have img: "ri_route_at N ` ri_all_positions P = ri_all_positions Q" by (rule ri_route_at_image, fact bij)
  have img0: "{ri_route_at N i} = ri_all_positions Q" using img unfolding one by simp
  have singleton: "ri_all_positions Q = {ri_route_at N i}" by (rule sym, fact img0)
  show ?thesis by (rule exI[where x="ri_route_at N i"], rule conjI, fact singleton, fact v)
qed

text \<open>Cancellation preserves the exact input syntax and the
continuation at a common fresh value binder.\<close>
theorem ri_sc_vin_body_injective:
  fixes G :: "'d::fs ri_nctx"
  assumes sc: "ri_sc G T (RIPVIn e x P) (RIPVIn e x Q)"
    and xf: "x \<notin> dom T" and dim: "ri_input_dim G e D"
    and pw: "ri_proc_wf G (T(x := Some D)) P"
  shows "ri_sc G (T(x := Some D)) P Q"
proof -
  have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have he: "ri_vin_head_eq G T (RIPVIn e x P) (RIPVIn e x P)"
    by (rule ri_vin_head_eqI, fact dim, fact xf, rule ri_sc.SCRef, fact pw)
  have view: "ri_vin_view G T (RIPVIn e x P) [] (RIPVIn e x P)"
    by (simp add: ri_vin_view_root he)
  have one: "ri_all_positions (RIPVIn e x P) = {[]}" by simp
  from ri_vin_view_sc_singleton[OF sc ext view one] obtain j where v: "ri_vin_view G T (RIPVIn e x Q) j (RIPVIn e x P)" by blast
  have head: "ri_vin_head_eq G T (RIPVIn e x Q) (RIPVIn e x P)" using v by (simp add: ri_vin_view_root)
  show ?thesis by (rule ri_vin_head_eq_body, rule ri_vin_head_eq_sym, fact head, fact xf, fact dim)
qed

lemma ri_vin_view_singleton_sc:
  assumes wf: "ri_proc_wf G T P" and ext: "ri_ctx_extends B G"
    and one: "ri_all_positions P = {i}" and view: "ri_vin_view B T P i L"
  shows "ri_sc G T P L"
proof -
  from view obtain A where leaf: "ri_free_leaf P i A" and he: "ri_vin_head_eq B T A L"
    unfolding ri_vin_view_def by (elim exE conjE)
  have small: "ri_sc B T A L" by (rule ri_vin_head_eq_sc, fact he)
  note fin = ri_proc_wf_finite[OF wf]
  have big: "ri_sc G T A L"
    by (rule ri_sc_weaken, fact small, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact ext, simp add: ri_ctx_extends_def)
  have raw: "ri_sc G T P A"
    by (rule ri_free_leaf_singleton_sc, fact wf, fact leaf, fact one, rule ri_sc_source, fact big)
  show ?thesis by (rule ri_sc.SCTrans, fact raw, fact big)
qed

end
