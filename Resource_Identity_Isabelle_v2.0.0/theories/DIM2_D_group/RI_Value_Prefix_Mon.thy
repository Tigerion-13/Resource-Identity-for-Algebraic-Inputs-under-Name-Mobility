theory RI_Value_Prefix_Mon
  imports RI_Name_Prefix_Compatibility
begin

section \<open>Value Head Continuation\<close>

(* Source theory: RI_Value_Head_Continuation (v1.1.0). Original body follows. *)

text \<open>Comparison of actual algebraic input abstractions. The input
expression is retained exactly, not merely its polynomial or dimension.
The witness is original SC of the continuations at a common value binder.\<close>
definition ri_vin_head_eq :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_vin_head_eq G T L M \<longleftrightarrow>
    (\<exists>e x D P Q. L = RIPVIn e x P \<and> M = RIPVIn e x Q \<and>
      ri_input_dim G e D \<and> x \<notin> dom T \<and> ri_sc G (T(x := Some D)) P Q)"

lemma ri_vin_head_eqI:
  assumes dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and sc: "ri_sc G (T(x := Some D)) P Q"
  shows "ri_vin_head_eq G T (RIPVIn e x P) (RIPVIn e x Q)"
  unfolding ri_vin_head_eq_def
  by (rule exI[where x=e], rule exI[where x=x], rule exI[where x=D], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, rule refl, rule conjI, rule refl, rule conjI, fact dim, rule conjI, fact xf, fact sc)

lemma ri_vin_head_eq_sc:
  assumes h: "ri_vin_head_eq G T L M"
  shows "ri_sc G T L M"
proof -
  from h obtain e x D P Q where eq: "L = RIPVIn e x P" "M = RIPVIn e x Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and sc: "ri_sc G (T(x := Some D)) P Q"
    unfolding ri_vin_head_eq_def by (elim exE conjE)
  note fin = ri_sc_finite[OF sc]
  have ft: "finite (dom T)" using fin[THEN conjunct2] unfolding ri_scope_dom_update by simp
  show ?thesis unfolding eq by (rule ri_sc.SCVIn, fact fin[THEN conjunct1], fact ft, fact dim, fact xf, fact sc)
qed

lemma ri_vin_head_eq_sym:
  assumes h: "ri_vin_head_eq G T L M"
  shows "ri_vin_head_eq G T M L"
proof -
  from h obtain e x D P Q where eq: "L = RIPVIn e x P" "M = RIPVIn e x Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and sc: "ri_sc G (T(x := Some D)) P Q"
    unfolding ri_vin_head_eq_def by (elim exE conjE)
  show ?thesis unfolding eq by (rule ri_vin_head_eqI, fact dim, fact xf, rule ri_sc.SCSym, fact sc)
qed

lemma ri_vin_head_eq_align:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes h: "ri_vin_head_eq G T (RIPVIn e x P) L" and xf: "x \<notin> dom T"
    and dim: "ri_input_dim G e D"
  shows "\<exists>Q. L = RIPVIn e x Q \<and> ri_sc G (T(x := Some D)) P Q"
proof -
  from h obtain f y F A B where first: "RIPVIn e x P = RIPVIn f y A"
    and second: "L = RIPVIn f y B" and df: "ri_input_dim G f F"
    and yf: "y \<notin> dom T" and sc: "ri_sc G (T(y := Some F)) A B"
    unfolding ri_vin_head_eq_def by (elim exE conjE)
  have fe: "f = e" using first by (simp add: ri_proc.eq_iff)
  have fd: "F = D" by (rule ri_input_dim_unique, fact df[unfolded fe], fact dim)
  note fin = ri_sc_finite[OF sc]
  have ft: "finite (dom T)" using fin[THEN conjunct2] unfolding ri_scope_dom_update by simp
  let ?p = "(atom y \<rightleftharpoons> atom x)"
  have al: "RIPVIn f y A = RIPVIn f x (?p \<bullet> A)"
    by (rule ri_vin_typed_alpha, rule ri_sc_source, fact sc, fact xf)
  have ar: "RIPVIn f y B = RIPVIn f x (?p \<bullet> B)"
    by (rule ri_vin_typed_alpha, rule ri_sc_target, fact sc, fact xf)
  have same: "RIPVIn e x P = RIPVIn f x (?p \<bullet> A)" by (rule trans, fact first, fact al)
  have body: "?p \<bullet> A = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
  note fixed = ri_value_swap_outer[OF fin[THEN conjunct1] ft yf xf]
  have py: "?p \<bullet> y = x" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (T(y := Some F)) = T(x := Some F)"
    by (simp only: ri_ctx_update_perm fixed(2) py)
  have moved: "ri_sc (?p \<bullet> G) (?p \<bullet> (T(y := Some F))) (?p \<bullet> A) (?p \<bullet> B)"
    by (rule ri_sc_perm_forward, fact sc)
  have moved_at: "ri_sc G (T(x := Some F)) (?p \<bullet> A) (?p \<bullet> B)"
    by (fact moved[unfolded fixed(1) env])
  have out: "ri_sc G (T(x := Some D)) P (?p \<bullet> B)" using moved_at by (simp only: fd body)
  have eq0: "L = RIPVIn f x (?p \<bullet> B)" by (rule trans, fact second, fact ar)
  have eq: "L = RIPVIn e x (?p \<bullet> B)" using eq0 by (simp only: fe)
  show ?thesis by (rule exI[where x="?p \<bullet> B"], rule conjI, fact eq, fact out)
qed

lemma ri_vin_head_eq_trans:
  assumes l: "ri_vin_head_eq G T L M" and r: "ri_vin_head_eq G T M N"
  shows "ri_vin_head_eq G T L N"
proof -
  from l obtain e x D P Q where eq: "L = RIPVIn e x P" "M = RIPVIn e x Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T" and sc: "ri_sc G (T(x := Some D)) P Q"
    unfolding ri_vin_head_eq_def by (elim exE conjE)
  have ex: "\<exists>A. N = RIPVIn e x A \<and> ri_sc G (T(x := Some D)) Q A"
    by (rule ri_vin_head_eq_align, fact r[unfolded eq(2)], fact xf, fact dim)
  from ex obtain A where eq_at: "N = RIPVIn e x A" and qa: "ri_sc G (T(x := Some D)) Q A" by (elim exE conjE)
  show ?thesis unfolding eq(1) eq_at by (rule ri_vin_head_eqI, fact dim, fact xf, rule ri_sc.SCTrans, fact sc, fact qa)
qed

lemma ri_vin_head_eq_body:
  assumes h: "ri_vin_head_eq G T (RIPVIn e x P) (RIPVIn e x Q)"
    and xf: "x \<notin> dom T" and dim: "ri_input_dim G e D"
  shows "ri_sc G (T(x := Some D)) P Q"
proof -
  from ri_vin_head_eq_align[OF h xf dim] obtain A where eq: "RIPVIn e x Q = RIPVIn e x A"
    and sc: "ri_sc G (T(x := Some D)) P A" by (elim exE conjE)
  have same: "A = Q" using eq by (simp add: ri_proc.eq_iff Abs1_eq)
  show ?thesis by (fact sc[unfolded same])
qed

lemma ri_vin_head_eq_local:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ext: "ri_ctx_extends B G" and xf: "x \<notin> dom T"
    and dim: "ri_input_dim G e D" and sc: "ri_sc G (T(x := Some D)) P Q"
    and wf: "ri_proc_wf B T (RIPVIn e x P)"
  shows "ri_vin_head_eq B T (RIPVIn e x P) (RIPVIn e x Q)"
proof -
  have names: "ri_proc_names (RIPVIn e x P) \<subseteq> dom B" by (rule ri_proc_wf_names, fact wf)
  have en: "ri_input_names e \<subseteq> dom B" and pn: "ri_proc_names P \<subseteq> dom B"
    using names unfolding ri_names_vin ri_input_names_support by blast+
  have small_dim: "ri_input_dim B e D" by (rule ri_marked_input_dim_restrict, fact dim, fact ext, fact en)
  have small_sc: "ri_sc B (T(x := Some D)) P Q" by (rule ri_sc_strengthen_names, fact sc, fact ext, fact pn)
  show ?thesis by (rule ri_vin_head_eqI, fact small_dim, fact xf, fact small_sc)
qed


section \<open>Value Head Route\<close>

(* Source theory: RI_Value_Head_Route (v1.1.0). Original body follows. *)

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
  "\<not> ri_vin_head_eq B T (RIPVOut a v :: 'd::{fs,ab_group_add} ri_proc) L"
  "\<not> ri_vin_head_eq B T (RIPNOut a b :: 'd::{fs,ab_group_add} ri_proc) L"
  "\<not> ri_vin_head_eq B T (RIPNIn a n K P) L"
  "\<not> ri_vin_head_eq B T (RIPNGuard c P) L"
  "\<not> ri_vin_head_eq B T (RIPVGuard d P) L"
  "\<not> ri_vin_head_eq B T (RIPRep P) L"
  unfolding ri_vin_head_eq_def by (auto simp: ri_proc.eq_iff)

lemma ri_vin_view_other:
  "\<not> ri_vin_view B T (RIPVOut a v :: 'd::{fs,ab_group_add} ri_proc) i L"
  "\<not> ri_vin_view B T (RIPNOut a b :: 'd::{fs,ab_group_add} ri_proc) i L"
  "\<not> ri_vin_view B T (RIPNIn a n K P) i L"
  "\<not> ri_vin_view B T (RIPNGuard c P) i L"
  "\<not> ri_vin_view B T (RIPVGuard d P) i L"
  "\<not> ri_vin_view B T (RIPRep P) i L"
  by (simp_all add: ri_vin_view_root ri_vin_head_eq_other)

lemma ri_vin_head_eq_local_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Value Head Residual\<close>

(* Source theory: RI_Value_Head_Residual (v1.1.0). Original body follows. *)

lemma ri_demand_target_small_eq:
  assumes ok: "ri_demand_ok B T d" and extension: "ri_ctx_extends B G"
  shows "ri_demand_target G T d = ri_demand_target B T d"
proof (rule ext)
  fix x :: ri_vvar
  show "ri_demand_target G T d x = ri_demand_target B T d x"
  proof (cases "d x")
    case None
    show ?thesis unfolding ri_demand_target_def None by simp
  next
    case (Some a)
    from ok Some obtain D where dec: "B a = Some (RIValueKind D)" unfolding ri_demand_ok_def by blast
    have dec_big: "G a = Some (RIValueKind D)" by (rule ri_ctx_extends_at, fact extension, fact dec)
    have l: "ri_demand_target G T d x = Some D" by (rule ri_demand_target_new, fact Some, fact dec_big)
    have r: "ri_demand_target B T d x = Some D" by (rule ri_demand_target_new, fact Some, fact dec)
    show ?thesis by (rule trans, fact l, rule sym, fact r)
  qed
qed

lemma ri_vin_head_eq_dim:
  assumes h: "ri_vin_head_eq B T (RIPVIn e x P) L" and ext: "ri_ctx_extends B G"
    and dim: "ri_input_dim G e D"
  shows "ri_input_dim B e D"
proof -
  from h obtain f y F A where eq: "RIPVIn e x P = RIPVIn f y A" and df: "ri_input_dim B f F"
    unfolding ri_vin_head_eq_def by blast
  have fe: "f = e" using eq by (simp add: ri_proc.eq_iff)
  have big: "ri_input_dim G e F" by (rule ri_input_dim_weaken, fact df[unfolded fe], fact ext)
  have fd: "F = D" by (rule ri_input_dim_unique, fact big, fact dim)
  show ?thesis by (fact df[unfolded fe fd])
qed

text \<open>The canonical witness retains the original resource assignment
z, the actual input expression, a fresh value binder presentation of the
reference prefix, and a typed symbolic aggregate graph in the small base.
It does not identify indices having the same subject.\<close>
definition ri_vin_residual_at where
  "ri_vin_residual_at k B T L d A \<longleftrightarrow>
    (\<exists>e x D C z. L = RIPVIn e x C \<and> ri_input_dim B e D \<and> x \<notin> dom T \<and>
      inj_on z (ri_resources k e) \<and> z ` ri_resources k e \<inter> insert x (dom T) = {} \<and>
      d = ri_canonical_demand k e z \<and>
      ri_proc_subst B (T(x := Some D)) B (ri_demand_target B T d) id
        (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) C A)"

lemma ri_vin_residual_atI:
  assumes dim: "ri_input_dim B e D" and xf: "x \<notin> dom T" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst B (T(x := Some D)) B (ri_demand_target B T (ri_canonical_demand k e z)) id
        (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) C A"
  shows "ri_vin_residual_at k B T (RIPVIn e x C) (ri_canonical_demand k e z) A"
  unfolding ri_vin_residual_at_def
  by (rule exI[where x=e], rule exI[where x=x], rule exI[where x=D], rule exI[where x=C], rule exI[where x=z],
      rule conjI, rule refl, rule conjI, fact dim, rule conjI, fact xf, rule conjI, fact inj, rule conjI, fact fr,
      rule conjI, rule refl, fact graph)

lemma ri_vin_residual_at_ok:
  assumes h: "ri_vin_residual_at k B T L d A"
  shows "ri_demand_ok B T d"
proof -
  from h obtain e x D z where dim: "ri_input_dim B e D" and inj: "inj_on z (ri_resources k e)"
    and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}" and eq: "d = ri_canonical_demand k e z"
    unfolding ri_vin_residual_at_def by blast
  have fresh: "z ` ri_resources k e \<inter> dom T = {}" using fr by auto
  show ?thesis unfolding eq by (rule ri_canonical_demand_ok, fact dim, fact inj, fact fresh)
qed

lemma ri_vin_residual_at_wf:
  assumes h: "ri_vin_residual_at k B T L d A"
  shows "ri_proc_wf B (ri_demand_target B T d) A"
  using h unfolding ri_vin_residual_at_def by (blast intro: ri_proc_subst_target)

lemma ri_vin_residual_base:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes he: "ri_vin_head_eq B T (RIPVIn e x P) L" and ext: "ri_ctx_extends B G"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T"
    and inj: "inj_on z (ri_resources k e)" and fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
    and graph: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
      (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
  shows "\<exists>A. ri_vin_residual_at k B T L (ri_canonical_demand k e z) A \<and>
    ri_sc G (ri_demand_target G T (ri_canonical_demand k e z)) Q A"
proof -
  let ?d = "ri_canonical_demand k e z"
  let ?s = "RI_X(x := ri_aggregate k e (RI_X \<circ> z))"
  have small_dim: "ri_input_dim B e D" by (rule ri_vin_head_eq_dim, fact he, fact ext, fact dim)
  from ri_vin_head_eq_align[OF he xf small_dim] obtain C where eq: "L = RIPVIn e x C"
    and body: "ri_sc B (T(x := Some D)) P C" by (elim exE conjE)
  note fin = ri_sc_finite[OF body]
  have ft: "finite (dom T)" using fin[THEN conjunct2] unfolding ri_scope_dom_update by simp
  have fresh: "z ` ri_resources k e \<inter> dom T = {}" using fr by auto
  have ok: "ri_demand_ok B T ?d" by (rule ri_canonical_demand_ok, fact small_dim, fact inj, fact fresh)
  have target: "ri_demand_target G T ?d = ri_demand_target B T ?d" by (rule ri_demand_target_small_eq, fact ok, fact ext)
  from ri_canonical_receive_exists[OF small_dim ft inj fr ri_sc_target[OF body]] obtain A where
    small: "ri_proc_subst B (T(x := Some D)) B (ri_demand_target B T ?d) id ?s C A" by (elim exE)
  have pair: "ri_subst_pair G (T(x := Some D)) G (ri_demand_target G T ?d) id ?s"
    by (rule ri_proc_subst_pair, fact graph)
  have big: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T ?d) id ?s C A"
    by (rule ri_proc_subst_context_extension, fact small, fact pair, fact ext, simp add: ri_ctx_extends_def,
        fact ext, unfold target, simp add: ri_ctx_extends_def, simp add: ri_maps_agree_def)
  have big_body: "ri_sc G (T(x := Some D)) P C"
    by (rule ri_sc_weaken, fact body, rule ri_proc_wf_finite[THEN conjunct1], rule ri_proc_subst_source, fact graph,
        fact fin[THEN conjunct2], fact ext, simp add: ri_ctx_extends_def)
  have out: "ri_sc G (ri_demand_target G T ?d) Q A" by (rule ri_sc_subst, fact big_body, fact graph, fact big)
  have w: "ri_vin_residual_at k B T L ?d A" unfolding eq
    by (rule ri_vin_residual_atI, fact small_dim, fact xf, fact inj, fact fr, fact small)
  show ?thesis by (rule exI[where x=A], rule conjI, fact w, fact out)
qed

lemma ri_demand_packet_vout_tag:
  assumes ne: "zs \<noteq> []"
  shows "RITagVOut \<in> ri_active_tags (ri_demand_providers d u zs :: 'd::fs ri_proc)"
  using ne unfolding ri_demand_providers_def by (cases zs) (simp_all add: ri_test_list.simps)

lemma ri_demand_fill_provider_tag:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc: "ri_sc G T Q (RIPPar (ri_demand_providers d u zs) Q')"
    and ne: "set zs \<noteq> {}"
  shows "RITagVOut \<in> ri_active_tags Q"
proof -
  have nz: "zs \<noteq> []" using ne by auto
  have tag: "RITagVOut \<in> ri_active_tags (ri_demand_providers d u zs :: 'd ri_proc)"
    by (rule ri_demand_packet_vout_tag, fact nz)
  show ?thesis unfolding ri_active_tags_sc[OF sc] ri_active_tags_par using tag by simp
qed

text \<open>All original LTS cases. In particular LVFill cannot occur in a
source with one free value input leaf: its real provider SC entails an
active value-output tag, contradicting the singleton source view.\<close>
theorem ri_lts_single_vin_view_aux:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_lts k G T P l Q" and eq: "l = RIADemand d"
    and ext: "ri_ctx_extends B G" and one: "ri_all_positions P = {i}"
    and view: "ri_vin_view B T P i (RIPVIn e x C)"
  shows "\<exists>A. ri_vin_residual_at k B T (RIPVIn e x C) d A \<and>
    ri_sc G (ri_demand_target G T d) Q A"
  using edge eq ext one view
proof (induction arbitrary: d i rule: ri_lts.induct)
  case LNIn show ?case using LNIn.prems(1) by simp
next
  case (LVIn G0 f D y T0 z k0 P0 Q0)
  have head: "ri_vin_head_eq B T0 (RIPVIn f y P0) (RIPVIn e x C)"
    using LVIn.prems(4) by (simp add: ri_vin_view_root)
  have deq: "d = ri_canonical_demand k0 f z" using LVIn.prems(1) by simp
  show ?case unfolding deq by (rule ri_vin_residual_base, fact head, fact LVIn.prems(2), fact LVIn.hyps(1),
      fact LVIn.hyps(2), fact LVIn.hyps(3), fact LVIn.hyps(4), fact LVIn.hyps(5))
next
  case LVOut show ?case using LVOut.prems(1) by simp
next
  case LNOut show ?case using LNOut.prems(1) by simp
next
  case (LPar k0 G0 T0 P0 l0 P1 R0)
  have req: "RITagVIn \<in> ri_active_tags P0"
    using ri_lts_required_tags[OF LPar.hyps(1), unfolded LPar.prems(1)] by simp
  from req obtain j where jm: "j \<in> ri_prefix_positions RITagVIn P0" unfolding ri_active_tags_def by blast
  have ja: "j \<in> ri_all_positions P0" unfolding ri_all_positions_member by (rule exI[where x=RITagVIn], fact jm)
  have left_at: "RIBLeft # j \<in> ri_all_positions (RIPPar P0 R0)"
    using ja unfolding ri_all_positions_par ri_path_prefix_def by auto
  have ix: "i = RIBLeft # j" using left_at LPar.prems(3) by simp
  have single: "ri_all_positions P0 = {j}" and emp: "ri_all_positions R0 = {}"
    using LPar.prems(3) ja unfolding ix ri_all_positions_par ri_path_prefix_def by auto+
  have cv: "ri_vin_view B T0 P0 j (RIPVIn e x C)" by (fact LPar.prems(4)[unfolded ix ri_vin_view_left])
  from LPar.IH[OF LPar.prems(1) LPar.prems(2) single cv] obtain A where w: "ri_vin_residual_at k0 B T0 (RIPVIn e x C) d A"
    and child: "ri_sc G0 (ri_demand_target G0 T0 d) P1 A" by (elim exE conjE)
  have passive_sc: "ri_sc G0 T0 R0 RIPZero" by (rule ri_all_positions_empty_sc, fact LPar.hyps(2), fact emp)
  have ok: "ri_demand_ok G0 T0 d" by (rule ri_lts_demand_ok, fact LPar.hyps(1)[unfolded LPar.prems(1)])
  note fin = ri_sc_finite[OF child]
  have pass_big: "ri_sc G0 (ri_demand_target G0 T0 d) R0 RIPZero"
    by (rule ri_sc_weaken, fact passive_sc, fact fin[THEN conjunct1], fact fin[THEN conjunct2], simp add: ri_ctx_extends_def,
        rule ri_demand_target_extends, fact ok)
  have out: "ri_sc G0 (ri_demand_target G0 T0 d) (RIPPar P1 R0) A"
    by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact child, fact pass_big, rule ri_sc_par_unit, rule ri_sc_target, fact child)
  show ?case by (rule exI[where x=A], rule conjI, fact w, fact out)
next
  case (LRes G0 T0 r0 k0 K0 P0 l0 P1)
  have pos: "i \<in> ri_all_positions (RIPNew r0 K0 P0)" by (rule ri_vin_view_position, fact LRes.prems(4))
  from pos obtain j where ix: "i = RIBBody # j" and jm: "j \<in> ri_all_positions P0"
    unfolding ri_all_positions_new ri_path_prefix_def by auto
  have single: "ri_all_positions P0 = {j}" using LRes.prems(3) jm unfolding ix ri_all_positions_new ri_path_prefix_def by auto
  have rb: "r0 \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact LRes.prems(2), fact LRes.hyps(3))
  have cv: "ri_vin_view B T0 P0 j (RIPVIn e x C)" by (fact LRes.prems(4)[unfolded ix ri_vin_view_new[OF rb]])
  have eg: "ri_ctx_extends B (G0(r0 := Some K0))" by (rule ri_receiver_ctx_extend, fact LRes.prems(2), fact LRes.hyps(3))
  from LRes.IH[OF LRes.prems(1) eg single cv] obtain A where w: "ri_vin_residual_at k0 B T0 (RIPVIn e x C) d A"
    and child: "ri_sc (G0(r0 := Some K0)) (ri_demand_target (G0(r0 := Some K0)) T0 d) P1 A" by (elim exE conjE)
  have ok: "ri_demand_ok G0 T0 d"
    using ri_lts_ok_label[OF LRes.hyps(6), unfolded LRes.prems(1) ri_action_wf.simps] by (rule conjunct1)
  have target: "ri_demand_target (G0(r0 := Some K0)) T0 d = ri_demand_target G0 T0 d"
    by (rule ri_demand_target_extend_name, fact ok, fact LRes.hyps(3))
  have small_ok: "ri_demand_ok B T0 d" by (rule ri_vin_residual_at_ok, fact w)
  have small_target: "ri_demand_target G0 T0 d = ri_demand_target B T0 d" by (rule ri_demand_target_small_eq, fact small_ok, fact LRes.prems(2))
  have aw: "ri_proc_wf B (ri_demand_target B T0 d) A" by (rule ri_vin_residual_at_wf, fact w)
  have fu: "finite (dom (ri_demand_target G0 T0 d))" by (rule ri_demand_target_finite, fact ok, fact LRes.hyps(2))
  have big: "ri_proc_wf G0 (ri_demand_target G0 T0 d) A"
    unfolding small_target by (rule ri_proc_wf_weaken, fact aw, fact LRes.hyps(1), fact fu[unfolded small_target], fact LRes.prems(2), simp add: ri_ctx_extends_def)
  have close: "ri_sc G0 (ri_demand_target G0 T0 d) (RIPNew r0 K0 P1) (RIPNew r0 K0 A)"
    by (rule ri_sc.SCNew, fact LRes.hyps(1), fact fu, fact LRes.hyps(3), fact child[unfolded target])
  have out: "ri_sc G0 (ri_demand_target G0 T0 d) (RIPNew r0 K0 P1) A"
    by (rule ri_sc.SCTrans, fact close, rule ri_sc_vacuous_new, fact big, fact LRes.hyps(3))
  show ?case by (rule exI[where x=A], rule conjI, fact w, fact out)
next
  case LOpen show ?case using LOpen.prems(1) by simp
next
  case (LCong G0 T0 P0 P1 k0 l0 P2 Q0)
  from ri_vin_view_sc_singleton[OF LCong.hyps(1) LCong.prems(2) LCong.prems(4) LCong.prems(3)] obtain j where
    single: "ri_all_positions P1 = {j}" and cv: "ri_vin_view B T0 P1 j (RIPVIn e x C)" by (elim exE conjE)
  from LCong.IH[OF LCong.prems(1) LCong.prems(2) single cv] obtain A where w: "ri_vin_residual_at k0 B T0 (RIPVIn e x C) d A"
    and child: "ri_sc G0 (ri_demand_target G0 T0 d) P2 A" by (elim exE conjE)
  note post = LCong.hyps(3)[unfolded LCong.prems(1) ri_action_nctx.simps ri_action_vctx.simps]
  have out: "ri_sc G0 (ri_demand_target G0 T0 d) Q0 A" by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact post, fact child)
  show ?case by (rule exI[where x=A], rule conjI, fact w, fact out)
next
  case LTau show ?case using LTau.prems(1) by simp
next
  case LVFill
  note src = ri_lts_ok_source[OF LVFill.hyps(8)]
  note whole = ri_vin_view_singleton_sc[OF src LVFill.prems(2) LVFill.prems(3) LVFill.prems(4)]
  note tags = ri_active_tags_sc[OF whole]
  note provider = ri_demand_fill_provider_tag[OF LVFill.hyps(6) LVFill.hyps(3)]
  have tag_at: "RITagVOut \<in> ri_active_tags (RIPVIn e x C)"
    unfolding tags[symmetric] ri_active_tags_par
    by (rule UnI2, fact provider)
  have impossible: "RITagVOut \<in> {RITagVIn}"
    using tag_at by (simp only: ri_active_tags_heads)
  have false_at: False using impossible by simp
  show ?case by (rule FalseE, fact false_at)
qed

theorem ri_isolated_vin_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_lts k G T (RIPVIn e x P) (RIADemand d) Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T"
    and pw: "ri_proc_wf G (T(x := Some D)) P"
  shows "\<exists>A. ri_vin_residual_at k G T (RIPVIn e x P) d A \<and>
    ri_sc G (ri_demand_target G T d) Q A"
proof -
  have he: "ri_vin_head_eq G T (RIPVIn e x P) (RIPVIn e x P)"
    by (rule ri_vin_head_eqI, fact dim, fact xf, rule ri_sc.SCRef, fact pw)
  have view: "ri_vin_view G T (RIPVIn e x P) [] (RIPVIn e x P)" by (simp add: ri_vin_view_root he)
  have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have single: "ri_all_positions (RIPVIn e x P) = {[]}" by simp
  show ?thesis by (rule ri_lts_single_vin_view_aux, fact edge, rule refl, fact ext, fact single, fact view)
qed


section \<open>Value Prefix Challenge\<close>

(* Source theory: RI_Value_Prefix_Challenge (v1.1.0). Original body follows. *)

text \<open>Full supply after an actual isolated demand. The exact label is
retained, as is the actual attacking discharge endpoint Y. The chosen
resource enumeration is mapped injectively to its actual demand indices.
Only after full discharge do we align the original input binder, so it
may coincide with an actual demand index.\<close>
theorem ri_isolated_vin_receive_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_root_nwss k G (T(x := Some D)) P Q"
    and dim: "ri_input_dim G e D" and xf: "x \<notin> dom T"
    and edge: "ri_lts k G T (RIPVIn e x P) (RIADemand d) X"
    and pay: "ri_demand_assignment G T d u"
    and actual: "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) X Y"
  shows "\<exists>zs B. distinct zs \<and> set zs = dom d \<and>
    ri_red k G T (RIPPar (ri_demand_providers d u zs) (RIPVIn e x Q)) B \<and>
    ri_root_nwss k G T Y B"
proof -
  have pw: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_root_nwss_typed(1), fact rel)
  note fin = ri_proc_wf_finite[OF pw]
  have ft: "finite (dom T)" using fin[THEN conjunct2] unfolding ri_scope_dom_update by simp
  from ri_isolated_vin_residual[OF edge dim xf pw] obtain A where w: "ri_vin_residual_at k G T (RIPVIn e x P) d A"
    and sc: "ri_sc G (ri_demand_target G T d) X A" by (elim exE conjE)
  from w obtain f y F C z where eq: "RIPVIn e x P = RIPVIn f y C"
    and df: "ri_input_dim G f F" and yf: "y \<notin> dom T"
    and inj: "inj_on z (ri_resources k f)" and fresh: "z ` ri_resources k f \<inter> insert y (dom T) = {}"
    and de: "d = ri_canonical_demand k f z"
    and first: "ri_proc_subst G (T(y := Some F)) G (ri_demand_target G T d) id
      (RI_X(y := ri_aggregate k f (RI_X \<circ> z))) C A"
    unfolding ri_vin_residual_at_def by (elim exE conjE)
  have fe: "f = e" using eq by (simp add: ri_proc.eq_iff)
  have fd: "F = D" by (rule ri_input_dim_unique, fact df[unfolded fe], fact dim)
  have ok: "ri_demand_ok G T d" by (rule ri_lts_demand_ok, fact edge)
  from ri_demand_full_total[OF ok pay ri_sc_target[OF sc] ft] obtain U where full:
    "ri_proc_subst G (ri_demand_target G T d) G T id (ri_demand_subst (dom d) u) A U" by (elim exE)
  have ysc: "ri_sc G T Y U" by (rule ri_sc_subst, fact sc, fact actual, fact full)
  have receive: "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := ri_aggregate k e (u \<circ> z))) C U"
    by (rule ri_canonical_full_receive, fact ok[unfolded de fe], fact first[unfolded de fe fd], fact full[unfolded de fe])
  have payload: "ri_payload_resources G T k e (u \<circ> z)"
    by (rule ri_canonical_assignment_payload, fact inj[unfolded fe], fact pay[unfolded de fe])
  have adm: "ri_value_adm T (ri_aggregate k e (u \<circ> z)) D" by (rule ri_aggregate_adm, fact dim, fact payload)
  from ri_proc_value_receive[OF pw ft xf adm] obtain A0 where gp: "ri_proc_subst G (T(x := Some D)) G T id
      (RI_X(x := ri_aggregate k e (u \<circ> z))) P A0" and aw: "ri_proc_wf G T A0" by (elim exE conjE)
  have alpha: "RIPVIn e x P = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
    by (rule ri_vin_typed_alpha, fact pw, fact yf)
  have aligned: "RIPVIn e y C = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
    by (rule trans, fact eq[symmetric, unfolded fe], fact alpha)
  have body: "(atom x \<rightleftharpoons> atom y) \<bullet> P = C" using aligned by (simp add: ri_proc.eq_iff Abs1_eq)
  have gp_y: "ri_proc_subst G (T(y := Some D)) G T id (RI_X(y := ri_aggregate k e (u \<circ> z))) C A0"
    by (fact ri_boundary_receive_refresh(2)[OF gp xf yf adm, unfolded body])
  have same: "U = A0" by (rule ri_proc_subst_unique, fact receive, fact gp_y)
  have enum_exists: "\<exists>rs. ri_provider_enum k e rs" by (rule ri_provider_enum_exists)
  from enum_exists obtain rs where en: "ri_provider_enum k e rs" by (elim exE)
  from ri_root_nwss_vsync_continuation[OF rel en payload dim xf gp] obtain B where
    run_at: "ri_red k G T (RIPPar (ri_provider_list e (u \<circ> z) rs) (RIPVIn e x Q)) B"
    and rr: "ri_root_nwss k G T A0 B" by (elim exE conjE)
  have rs: "set rs = ri_resources k e" and dist: "distinct rs" using en unfolding ri_provider_enum_def by blast+
  have sub: "set rs \<subseteq> ri_resources k e" unfolding rs by (rule subset_refl)
  have prov: "ri_demand_providers d u (map z rs) = (ri_provider_list e (u \<circ> z) rs :: 'd ri_proc)"
    unfolding de fe by (rule ri_canonical_provider_exact, fact inj[unfolded fe], fact sub)
  have ids: "set (map z rs) = dom d" unfolding de fe ri_canonical_demand_dom by (simp only: set_map rs)
  have dis: "distinct (map z rs)" by (subst distinct_map, rule conjI, fact dist, unfold rs, fact inj[unfolded fe])
  have terminal: "ri_sc G T Y A0" by (fact ysc[unfolded same])
  have yrel: "ri_root_nwss k G T Y B"
  proof -
    have left: "ri_root_nwss k G T Y A0" unfolding ri_root_nwss_def ri_root_sc_class[OF terminal]
      by (fact ri_root_nwss_refl[OF aw, unfolded ri_root_nwss_def])
    show ?thesis by (rule ri_root_nwss_trans, fact left, fact rr)
  qed
  have run_final: "ri_red k G T (RIPPar (ri_demand_providers d u (map z rs)) (RIPVIn e x Q)) B"
    unfolding prov by (fact run_at)
  show ?thesis by (rule exI[where x="map z rs"], rule exI[where x=B], rule conjI, fact dis,
      rule conjI, fact ids, rule conjI, fact run_final, fact yrel)
qed

text \<open>Universal VIn matching on an arbitrary finite handle world.
The argument uses the actual raw demand and its full discharge graph;
finite Promotion returns the two resulting classes to the original world.
No Pack condition or unproved constructor compatibility is assumed.\<close>
theorem ri_vin_prefix_demand_field:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) d A"
    and pay: "ri_sem_supply_ok G H T d u"
  shows "\<exists>B C Z. ri_sem_discharge G H T d u A B \<and>
    ri_demand_challenge G H T d u (ri_config_class G H T c (RIPVIn e x Q)) C \<and>
    ri_sem_tau_star k G H T C Z \<and> ri_nwss_equiv k G H T B Z"
proof -
  let ?E = "ri_chart_env G H c"
  let ?delta = "ri_realize_demand c d"
  have dem: "ri_sem_demand_ok G H T d" by (fact st[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  from ri_sem_demand_class_step_rep[OF cp dem, THEN iffD1, OF st] obtain X where raw:
    "ri_lts k ?E T (RIPVIn e x P) (RIADemand ?delta) X"
    and ae: "A = ri_config_class G H (ri_sem_demand_target G H T d) c X" by (elim exE conjE)
  have xr: "ri_config_rep G H (ri_sem_demand_target G H T d) c X" by (rule ri_sem_demand_endpoint, fact cp, fact dem, fact raw)
  have dr: "ri_dres_rep G H T d c X" unfolding ri_dres_rep_def by (rule conjI, fact dem, fact xr)
  from ri_sem_discharge_raw_total[OF world dr pay] obtain Y where g: "ri_sem_discharge_raw G H T d u c X Y" by (elim exE)
  have dis: "ri_sem_discharge G H T d u A (ri_config_class G H T c Y)"
    unfolding ae by (rule ri_sem_dischargeI, fact world, fact pay, fact dr, fact g)
  have target: "ri_demand_target ?E T ?delta = ri_sem_demand_target G H T d"
    by (rule ri_sem_demand_target_realize, fact chart, fact dem)
  have raw_pay: "ri_demand_assignment ?E T ?delta u" by (rule ri_sem_supply_realize[THEN iffD1], fact chart, fact dem, fact pay)
  have graph: "ri_proc_subst ?E (ri_demand_target ?E T ?delta) ?E T id (ri_demand_subst (dom ?delta) u) X Y"
    unfolding target ri_realize_demand_dom by (fact g[unfolded ri_sem_discharge_raw_def])
  from ri_isolated_vin_receive_match[OF rel dim xf raw raw_pay graph] obtain zs B where dist: "distinct zs"
    and en: "set zs = dom ?delta" and run_at: "ri_red k ?E T (RIPPar (ri_demand_providers ?delta u zs) (RIPVIn e x Q)) B"
    and rr: "ri_root_nwss k ?E T Y B" by (elim exE conjE)
  have enum_at: "set zs = dom d" by (fact en[unfolded ri_realize_demand_dom])
  let ?S = "RIPPar (ri_demand_providers ?delta u zs) (RIPVIn e x Q)"
  have ch: "ri_demand_challenge G H T d u (ri_config_class G H T c (RIPVIn e x Q)) (ri_config_class G H T c ?S)"
    by (rule ri_demand_challengeI, fact cq, fact dem, fact pay, fact dist, fact enum_at)
  have cs: "ri_config_rep G H T c ?S" by (rule ri_demand_challenge_rep_wf, fact cq, fact dem, fact pay, fact enum_at)
  have sem: "ri_sem_tau k G H T (ri_config_class G H T c ?S) (ri_config_class G H T c B)"
    by (rule ri_sem_tau_rep[THEN iffD2], fact cs, rule exI[where x=B], rule conjI, fact run_at, rule refl)
  have cy: "ri_config_rep G H T c Y" by (rule ri_sem_discharge_raw_endpoint, fact world, fact dr, fact g)
  have cb: "ri_config_rep G H T c B" by (rule ri_cpar_red_rep, fact cs, fact run_at)
  have related: "ri_nwss_equiv k G H T (ri_config_class G H T c Y) (ri_config_class G H T c B)"
    by (rule ri_root_nwss_promote_chart, fact cy, fact cb, fact rr)
  show ?thesis by (rule exI[where x="ri_config_class G H T c Y"], rule exI[where x="ri_config_class G H T c ?S"],
      rule exI[where x="ri_config_class G H T c B"], rule conjI, fact dis, rule conjI, fact ch,
      rule conjI, rule ri_sem_tau_star_one, fact sem, fact related)
qed


section \<open>Value Prefix Image\<close>

(* Source theory: RI_Value_Prefix_Image (v1.1.0). Original body follows. *)

text \<open>A one-prefix image of the greatest root relation, interpreted on
an arbitrary finite chart. No closure is asserted by its definition.\<close>
definition ri_vin_image :: "ri_discipline \<Rightarrow> 'd::{fs,ab_group_add} ri_nwss_family" where
  "ri_vin_image k G H T X Y \<longleftrightarrow>
    (\<exists>c e x D P Q. ri_config_rep G H T c (RIPVIn e x P) \<and>
      ri_config_rep G H T c (RIPVIn e x Q) \<and>
      ri_input_dim (ri_chart_env G H c) e D \<and>
      x \<notin> dom T \<and>
      ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q \<and>
      X = ri_config_class G H T c (RIPVIn e x P) \<and>
      Y = ri_config_class G H T c (RIPVIn e x Q))"

lemma ri_vin_prefix_rep:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes world: "ri_world_wf G H T" and chart: "ri_chart_ok G H c"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and wf: "ri_proc_wf (ri_chart_env G H c) (T(x := Some D)) P"
  shows "ri_config_rep G H T c (RIPVIn e x P)"
  unfolding ri_config_rep_def
  by (rule conjI, fact world, rule conjI, fact chart, rule ri_proc_wf.WFVIn,
      rule ri_chart_env_finite, rule ri_world_finite_parts(1), fact world, rule ri_world_finite_parts(2), fact world,
      rule ri_world_finite_parts(3), fact world, fact dim, fact xf, fact wf)

lemma ri_vin_imageI:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
    and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
  shows "ri_vin_image k G H T (ri_config_class G H T c (RIPVIn e x P)) (ri_config_class G H T c (RIPVIn e x Q))"
  unfolding ri_vin_image_def
  by (rule exI[where x=c], rule exI[where x=e], rule exI[where x=x], rule exI[where x=D], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, fact cp, rule conjI, fact cq, rule conjI, fact dim, rule conjI, fact xf, rule conjI, fact rel, rule conjI, rule refl, rule refl)

lemma ri_vin_image_carriers:
  assumes r: "ri_vin_image k G H T X Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H T"
  using r unfolding ri_vin_image_def by (blast intro: ri_config_class_member)+

lemma ri_vin_image_sym:
  assumes r: "ri_vin_image k G H T X Y"
  shows "ri_vin_image k G H T Y X"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  show ?thesis unfolding xx yy by (rule ri_vin_imageI, fact cq, fact cp, fact dim, fact xf, rule ri_root_nwss_sym, fact rel)
qed

lemma ri_vin_image_vin:
  assumes r: "ri_vin_image k G H T X Y"
  shows "ri_nwss_vin_at k (ri_nwss_equiv k) G H T X Y"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  show ?thesis unfolding ri_nwss_vin_at_def xx yy
  proof (intro allI impI)
    fix d A u
    assume st: "ri_sem_demand_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) d A"
      and pay: "ri_sem_supply_ok G H T d u"
    show "\<exists>B C Z. ri_sem_discharge G H T d u A B \<and>
      ri_demand_challenge G H T d u (ri_config_class G H T c (RIPVIn e x Q)) C \<and>
      ri_sem_tau_star k G H T C Z \<and> ri_nwss_equiv k G H T B Z"
      by (rule ri_vin_prefix_demand_field, fact cp, fact cq, fact dim, fact xf, fact rel, fact st, fact pay)
  qed
qed

lemma ri_vin_prefix_no_nb:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)" and nd: "\<And>d. l \<noteq> RISNDemand d"
  shows "\<not> ri_nb_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) l A"
proof
  assume st: "ri_nb_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) l A"
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  from ri_nb_class_step_rep[OF cp ok, THEN iffD1, OF st] obtain Q where edge: "ri_lts k (ri_chart_env G H c) T (RIPVIn e x P) (ri_nb_realize c l) Q" by (elim exE conjE)
  have only: "\<exists>d. (ri_nb_realize c l :: 'd ri_action) = RIADemand d" by (fact ri_isolated_vin_action[OF edge])
  have no: "\<not> (\<exists>d. (ri_nb_realize c l :: 'd ri_action) = RIADemand d)"
  proof (cases l)
    case RISNTau
    show ?thesis unfolding RISNTau by simp
  next
    case (RISNVOut u v)
    show ?thesis unfolding RISNVOut by simp
  next
    case (RISNNOut u w)
    show ?thesis unfolding RISNNOut by simp
  next
    case (RISNDemand delta)
    have neq: "l \<noteq> RISNDemand delta" by (rule nd)
    show ?thesis by (rule FalseE, rule notE, fact neq, fact RISNDemand)
  qed
  show False by (rule notE, fact no, fact only)
qed

lemma ri_vin_prefix_no_nin:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
  shows "\<not> ri_nin_res_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u K C"
proof
  assume st: "ri_nin_res_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u K C"
  have um: "u \<in> ri_refs G H" by (fact st[unfolded ri_nin_res_step_def, THEN conjunct1])
  from ri_nin_res_step_rep[OF cp um, THEN iffD1, OF st] obtain m Q where edge:
    "ri_lts k (ri_chart_env G H c) T (RIPVIn e x P) (RIANIn (ri_realize_ref c u) m K) Q" by (elim exE conjE)
  from ri_isolated_vin_action[OF edge] show False by simp
qed

lemma ri_vin_prefix_no_bout:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
  shows "\<not> ri_bout_res_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u L C"
proof
  assume st: "ri_bout_res_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u L C"
  from st obtain h A where edge: "ri_bout_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) u L h A"
    unfolding ri_bout_res_step_def by (elim exE conjE)
  have um: "u \<in> ri_refs G H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (fact edge[unfolded ri_bout_class_step_def, THEN conjunct2, THEN conjunct1])
  from ri_bout_res_step_rep[OF cp um hf, THEN iffD1, OF st] obtain m Q where raw: "ri_lts k (ri_chart_env G H c) T (RIPVIn e x P) (RIABOut (ri_realize_ref c u) m L) Q" by (elim exE conjE)
  from ri_isolated_vin_action[OF raw] show False by simp
qed

lemma ri_vin_prefix_no_tau:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
  shows "\<not> ri_nb_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) RISNTau A"
  by (rule ri_vin_prefix_no_nb, fact cp, simp)

lemma ri_vin_prefix_no_out:
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)" and out: "ri_sem_output_label l"
  shows "\<not> ri_nb_class_step k G H T (ri_config_class G H T c (RIPVIn e x P)) l A"
proof (rule ri_vin_prefix_no_nb, fact cp)
  fix d
  show "l \<noteq> RISNDemand d" using out by (cases l) simp_all
qed

lemma ri_vin_image_other_actions:
  assumes r: "ri_vin_image k G H T X Y"
  shows "ri_nwss_tau_at k R G H T X Y" "ri_nwss_nin_at k R G H T X Y"
    "ri_nwss_out_at k R G H T X Y" "ri_nwss_bout_at k R G H T X Y"
proof -
  from r obtain c e x P where cp: "ri_config_rep G H T c (RIPVIn e x P)" and xx: "X = ri_config_class G H T c (RIPVIn e x P)"
    unfolding ri_vin_image_def by blast
  show "ri_nwss_tau_at k R G H T X Y" unfolding ri_nwss_tau_at_def xx using ri_vin_prefix_no_tau[OF cp] by blast
  show "ri_nwss_nin_at k R G H T X Y" unfolding ri_nwss_nin_at_def xx using ri_vin_prefix_no_nin[OF cp] by blast
  show "ri_nwss_out_at k R G H T X Y" unfolding ri_nwss_out_at_def xx using ri_vin_prefix_no_out[OF cp] by blast
  show "ri_nwss_bout_at k R G H T X Y" unfolding ri_nwss_bout_at_def xx using ri_vin_prefix_no_bout[OF cp] by blast
qed


section \<open>Value Prefix Discharge\<close>

(* Source theory: RI_Value_Prefix_Discharge (v1.1.0). Original body follows. *)

lemma ri_vin_image_pdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_vin_image k G H T X Y" and ge: "G = J(n := Some K)"
    and dx: "ri_public_discharge J H T n K m X U" and dy: "ri_public_discharge J H T n K m Y V"
  shows "ri_vin_image k J H T U V"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  let ?E = "ri_chart_env J H c"
  let ?F = "ri_chart_env G H c"
  let ?g = "id(n := m)"
  have nf: "n \<notin> dom J" and md: "J m = Some K" using dx unfolding ri_public_discharge_def by blast+
  have ok: "ri_chart_ok (J(n := Some K)) H c" by (fact ri_config_rep_chart[OF cp, unfolded ge])
  have chart: "ri_chart_ok J H c" by (rule ri_public_discharge_chart(1), fact nf, fact ok)
  have ne: "n \<notin> dom ?E" by (rule ri_public_discharge_chart(2)[where K=K], fact nf, fact ok)
  have env: "?F = ?E(n := Some K)" unfolding ge by (rule ri_public_discharge_chart(3), fact nf, fact ok)
  have world: "ri_world_wf J H T" by (rule ri_public_discharge_world[where n=n and K=K], fact nf, fact ri_config_rep_world[OF cp, unfolded ge])
  note fin = ri_world_finite_parts[OF world]
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have mm: "m \<in> dom J" by (rule domI, fact md)
  have mdecl: "?E m = Some K" by (rule trans, rule ri_chart_public_at, fact mm, fact md)
  have rbody: "ri_root_nwss k (?E(n := Some K)) (T(x := Some D)) P Q" by (fact rel[unfolded env])
  from ri_proc_name_receive[OF ri_root_nwss_typed(1)[OF rbody] fe ne mdecl] obtain A where ga:
    "ri_proc_subst (?E(n := Some K)) (T(x := Some D)) ?E (T(x := Some D)) ?g RI_X P A" by (elim exE conjE)
  from ri_root_nwss_name_receive[OF rbody ne mdecl ga] obtain B where gb:
    "ri_proc_subst (?E(n := Some K)) (T(x := Some D)) ?E (T(x := Some D)) ?g RI_X Q B"
    and rr: "ri_root_nwss k ?E (T(x := Some D)) A B" by (elim exE conjE)
  have tm: "ri_typed_map ?F ?E ?g" unfolding env by (rule ri_name_receive_map, fact fe, fact ne, fact mdecl)
  have pair: "ri_subst_pair ?F T ?E T ?g RI_X" unfolding ri_subst_pair_def
    by (rule conjI, fact tm, rule ri_typed_vsubst_id, fact fin(3))
  have lift: "RI_X(x := RI_X x) = RI_X" by (rule ext) simp
  have pa: "ri_public_discharge_raw J H T n K m c (RIPVIn e x P) (RIPVIn (ri_rename ?g e) x A)"
    unfolding ri_public_discharge_raw_def env[symmetric]
    by (rule ri_proc_subst.PSVIn, fact pair, fact dim, fact xf, fact xf, unfold lift, fact ga[folded env])
  have pb: "ri_public_discharge_raw J H T n K m c (RIPVIn e x Q) (RIPVIn (ri_rename ?g e) x B)"
    unfolding ri_public_discharge_raw_def env[symmetric]
    by (rule ri_proc_subst.PSVIn, fact pair, fact dim, fact xf, fact xf, unfold lift, fact gb[folded env])
  have sa: "ri_public_discharge J H T n K m X (ri_config_class J H T c (RIPVIn (ri_rename ?g e) x A))"
    unfolding xx ge by (rule ri_public_dischargeI, fact nf, fact md, fact cp[unfolded ge], fact pa)
  have sb: "ri_public_discharge J H T n K m Y (ri_config_class J H T c (RIPVIn (ri_rename ?g e) x B))"
    unfolding yy ge by (rule ri_public_dischargeI, fact nf, fact md, fact cq[unfolded ge], fact pb)
  have ue: "U = ri_config_class J H T c (RIPVIn (ri_rename ?g e) x A)" by (rule ri_public_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class J H T c (RIPVIn (ri_rename ?g e) x B)" by (rule ri_public_discharge_unique, fact dy, fact sb)
  have nd: "ri_input_dim ?E (ri_rename ?g e) D" by (rule ri_input_dim_rename, fact dim, fact tm)
  have ca: "ri_config_rep J H T c (RIPVIn (ri_rename ?g e) x A)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact nd, fact xf, rule ri_root_nwss_typed(1), fact rr)
  have cb: "ri_config_rep J H T c (RIPVIn (ri_rename ?g e) x B)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact nd, fact xf, rule ri_root_nwss_typed(2), fact rr)
  show ?thesis unfolding ue ve by (rule ri_vin_imageI, fact ca, fact cb, fact nd, fact xf, fact rr)
qed

lemma ri_vin_image_vdis:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_vin_image k G H T X Y" and te: "T = W(n := Some K)"
    and dx: "ri_value_discharge G H W n K v X U" and dy: "ri_value_discharge G H W n K v Y V"
  shows "ri_vin_image k G H W U V"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  let ?E = "ri_chart_env G H c"
  let ?s = "RI_X(n := v)"
  let ?W = "W(x := Some D)"
  have nf: "n \<notin> dom W" and adm: "ri_value_adm W v K" using dx unfolding ri_value_discharge_def by blast+
  have xw: "x \<notin> dom W" and xn: "x \<noteq> n" using xf unfolding te ri_scope_dom_update by auto+
  have comm: "T(x := Some D) = ?W(n := Some K)" unfolding te by (rule ri_sc_update_comm, fact xn[symmetric])
  have nw: "n \<notin> dom ?W" using nf xn unfolding ri_scope_dom_update by auto
  have adm_big: "ri_value_adm ?W v K" by (rule ri_value_adm_weaken, fact adm, rule ri_ctx_fresh_extend, fact xw)
  have world: "ri_world_wf G H W" by (rule ri_value_discharge_world[where x=n and D=K], fact nf, fact ri_config_rep_world[OF cp, unfolded te])
  note fin = ri_world_finite_parts[OF world]
  have fw: "finite (dom ?W)" by (rule ri_ctx_update_finite, fact fin(3))
  have fe: "finite (dom ?E)" by (rule ri_chart_env_finite, fact fin(1), fact fin(2))
  have rb: "ri_root_nwss k ?E (?W(n := Some K)) P Q" by (fact rel[unfolded comm])
  from ri_proc_value_receive[OF ri_root_nwss_typed(1)[OF rb] fw nw adm_big] obtain A where ga:
    "ri_proc_subst ?E (?W(n := Some K)) ?E ?W id ?s P A" by (elim exE conjE)
  from ri_root_nwss_value_receive[OF rb nw adm_big ga] obtain B where gb:
    "ri_proc_subst ?E (?W(n := Some K)) ?E ?W id ?s Q B"
    and rr: "ri_root_nwss k ?E ?W A B" by (elim exE conjE)
  have pair: "ri_subst_pair ?E T ?E W id ?s" unfolding te ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, fact fe, rule ri_value_receive_map, fact fin(3), fact nf, fact adm)
  have at_x: "?s x = RI_X x" using xn by simp
  have lift: "?s(x := RI_X x) = ?s"
  proof (rule ext)
    fix y :: ri_vvar
    show "(?s(x := RI_X x)) y = ?s y"
    proof (cases "y = x")
      case True
      have lhs: "(?s(x := RI_X x)) y = RI_X x"
        unfolding True by (simp only: fun_upd_same)
      have rhs: "?s y = RI_X x" using at_x by (simp only: True)
      show ?thesis by (rule trans, fact lhs, rule sym, fact rhs)
    next
      case False
      show ?thesis using False by (simp only: fun_upd_apply if_False)
    qed
  qed
  have ga0: "ri_proc_subst ?E (T(x := Some D)) ?E ?W id (?s(x := RI_X x)) P A" unfolding comm lift by (fact ga)
  have gb0: "ri_proc_subst ?E (T(x := Some D)) ?E ?W id (?s(x := RI_X x)) Q B" unfolding comm lift by (fact gb)
  have pa0: "ri_proc_subst ?E T ?E W id ?s (RIPVIn e x P) (RIPVIn (ri_rename id e) x A)"
    by (rule ri_proc_subst.PSVIn, fact pair, fact dim, fact xf, fact xw, fact ga0)
  have pb0: "ri_proc_subst ?E T ?E W id ?s (RIPVIn e x Q) (RIPVIn (ri_rename id e) x B)"
    by (rule ri_proc_subst.PSVIn, fact pair, fact dim, fact xf, fact xw, fact gb0)
  have pa: "ri_value_discharge_raw G H W n K v c (RIPVIn e x P) (RIPVIn e x A)"
    unfolding ri_value_discharge_raw_def using pa0 by (simp only: ri_rename_id te)
  have pb: "ri_value_discharge_raw G H W n K v c (RIPVIn e x Q) (RIPVIn e x B)"
    unfolding ri_value_discharge_raw_def using pb0 by (simp only: ri_rename_id te)
  have sa: "ri_value_discharge G H W n K v X (ri_config_class G H W c (RIPVIn e x A))"
    unfolding xx te by (rule ri_value_dischargeI, fact nf, fact adm, fact cp[unfolded te], fact pa)
  have sb: "ri_value_discharge G H W n K v Y (ri_config_class G H W c (RIPVIn e x B))"
    unfolding yy te by (rule ri_value_dischargeI, fact nf, fact adm, fact cq[unfolded te], fact pb)
  have ue: "U = ri_config_class G H W c (RIPVIn e x A)" by (rule ri_value_discharge_unique, fact dx, fact sa)
  have ve: "V = ri_config_class G H W c (RIPVIn e x B)" by (rule ri_value_discharge_unique, fact dy, fact sb)
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have ca: "ri_config_rep G H W c (RIPVIn e x A)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact dim, fact xw, rule ri_root_nwss_typed(1), fact rr)
  have cb: "ri_config_rep G H W c (RIPVIn e x B)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact dim, fact xw, rule ri_root_nwss_typed(2), fact rr)
  show ?thesis unfolding ue ve by (rule ri_vin_imageI, fact ca, fact cb, fact dim, fact xw, fact rr)
qed


section \<open>Value Prefix World\<close>

(* Source theory: RI_Value_Prefix_World (v1.1.0). Original body follows. *)

lemma ri_vin_prefix_transport_body:
  fixes E F :: "'d::{fs,ab_group_add} ri_nctx"
  assumes dim: "ri_input_dim E e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k E (T(x := Some D)) P Q"
    and names: "ri_name_only_perm p" and env: "p \<bullet> E = F"
  shows "ri_input_dim F (p \<bullet> e) D"
    and "x \<notin> dom T"
    and "ri_root_nwss k F (T(x := Some D)) (p \<bullet> P) (p \<bullet> Q)"
proof -
  have fe: "finite (dom E)" by (rule ri_proc_wf_finite[THEN conjunct1], rule ri_root_nwss_typed(1), fact rel)
  show "ri_input_dim F (p \<bullet> e) D" unfolding env[symmetric]
    by (rule ri_input_dim_perm_forward, fact fe, fact dim)
  show "x \<notin> dom T" by (fact xf)
  show "ri_root_nwss k F (T(x := Some D)) (p \<bullet> P) (p \<bullet> Q)"
    unfolding env[symmetric] by (rule ri_root_nwss_name_perm, fact rel, fact names)
qed

lemma ri_vin_image_world:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_vin_image k G H T X Y"
    and dx: "ri_world_action G H T J L f g X U" and dy: "ri_world_action G H T J L f g Y V"
  shows "ri_vin_image k J L T U V"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  have iso: "ri_world_iso G H J L f g" by (fact dx[unfolded ri_world_action_def, THEN conjunct1])
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  have target: "ri_world_wf J L T" by (rule ri_world_iso_world, fact iso, fact world)
  obtain d where dc: "ri_chart_ok J L d" using ri_chart_exists[OF ri_world_finite_parts(1)[OF target] ri_world_finite_parts(2)[OF target]] by (elim exE)
  obtain p where real: "ri_iso_realizes G H f g c d p" using ri_iso_realizes_exists[OF iso world ri_config_rep_chart[OF cp] dc] by (elim exE)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env J L d" by (rule ri_iso_realizes_env, fact iso, fact real, rule ri_config_rep_chart, fact cp, fact dc)
  have names: "ri_name_only_perm p" by (rule ri_iso_realizes_only, fact real)
  note moved = ri_vin_prefix_transport_body[OF dim xf rel names env]
  let ?A = "RIPVIn (p \<bullet> e) x (p \<bullet> P)"
  let ?B = "RIPVIn (p \<bullet> e) x (p \<bullet> Q)"
  have pa: "p \<bullet> RIPVIn e x P = ?A" by (simp only: ri_proc.perm_simps ri_name_only_var[OF names])
  have pb: "p \<bullet> RIPVIn e x Q = ?B" by (simp only: ri_proc.perm_simps ri_name_only_var[OF names])
  have ca: "ri_config_rep J L T d ?A" by (rule ri_vin_prefix_rep, fact target, fact dc, fact moved(1), fact moved(2), rule ri_root_nwss_typed(1), fact moved(3))
  have cb: "ri_config_rep J L T d ?B" by (rule ri_vin_prefix_rep, fact target, fact dc, fact moved(1), fact moved(2), rule ri_root_nwss_typed(2), fact moved(3))
  have ax: "ri_world_action G H T J L f g X (ri_config_class J L T d (p \<bullet> RIPVIn e x P))"
    unfolding xx by (rule ri_world_action_intro, fact iso, fact cp, fact dc, fact real)
  have ay: "ri_world_action G H T J L f g Y (ri_config_class J L T d (p \<bullet> RIPVIn e x Q))"
    unfolding yy by (rule ri_world_action_intro, fact iso, fact cq, fact dc, fact real)
  have ue: "U = ri_config_class J L T d ?A" by (rule ri_world_action_unique, fact dx, fact ax[unfolded pa])
  have ve: "V = ri_config_class J L T d ?B" by (rule ri_world_action_unique, fact dy, fact ay[unfolded pb])
  show ?thesis unfolding ue ve by (rule ri_vin_imageI, fact ca, fact cb, fact moved(1), fact moved(2), fact moved(3))
qed


section \<open>Value Prefix Mon\<close>

(* Source theory: RI_Value_Prefix_Mon (v1.1.0). Original body follows. *)

text \<open>A public extension may collide with a chart realization, but
not with a value binder. Refresh the chart, then weaken the typed body.\<close>
lemma ri_vin_prefix_weaken:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c (RIPVIn e x P)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and ext: "ri_ctx_extends G J" and fj: "finite (dom J)" and chart: "ri_chart_ok J H c"
  shows "ri_vin_image k J H T (ri_config_class J H T c (RIPVIn e x P)) (ri_config_class J H T c (RIPVIn e x Q))"
proof -
  let ?E = "ri_chart_env G H c"
  let ?F = "ri_chart_env J H c"
  have w: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  note fin = ri_world_finite_parts[OF w]
  have ff: "finite (dom ?F)" by (rule ri_chart_env_finite, fact fj, fact fin(2))
  have ee: "ri_ctx_extends ?E ?F" by (rule ri_chart_public_env_extends, fact ext, fact chart)
  have re: "ri_root_nwss k ?F (T(x := Some D)) P Q" by (rule ri_root_nwss_ext, fact rel, fact ff, fact ee)
  have de: "ri_input_dim ?F e D" by (rule ri_input_dim_weaken, fact dim, fact ee)
  have world: "ri_world_wf J H T" by (rule ri_world_ext_public, fact w, fact fj)
  have ca: "ri_config_rep J H T c (RIPVIn e x P)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact de, fact xf, rule ri_root_nwss_typed(1), fact re)
  have cb: "ri_config_rep J H T c (RIPVIn e x Q)" by (rule ri_vin_prefix_rep, fact world, fact chart, fact de, fact xf, rule ri_root_nwss_typed(2), fact re)
  show ?thesis by (rule ri_vin_imageI, fact ca, fact cb, fact de, fact xf, fact re)
qed

lemma ri_vin_image_mon:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes r: "ri_vin_image k G H T X Y"
    and dx: "ri_public_extension G H T J X U" and dy: "ri_public_extension G H T J Y V"
  shows "ri_vin_image k J H T U V"
proof -
  from r obtain c e x D P Q where cp: "ri_config_rep G H T c (RIPVIn e x P)" and cq: "ri_config_rep G H T c (RIPVIn e x Q)"
    and dim: "ri_input_dim (ri_chart_env G H c) e D" and xf: "x \<notin> dom T"
    and rel: "ri_root_nwss k (ri_chart_env G H c) (T(x := Some D)) P Q"
    and xx: "X = ri_config_class G H T c (RIPVIn e x P)" and yy: "Y = ri_config_class G H T c (RIPVIn e x Q)"
    unfolding ri_vin_image_def by (elim exE conjE)
  have ext: "ri_ctx_extends G J" and fj: "finite (dom J)" using dx unfolding ri_public_extension_def by blast+
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  obtain d where dc: "ri_chart_ok J H d" using ri_chart_exists[OF fj fh] by (elim exE)
  have old: "ri_chart_ok G H d" by (rule ri_chart_public_shrink, fact ext, fact dc)
  have refresh_exists: "\<exists>p. ri_chart_refresh G H T c d p"
    by (rule ri_chart_refresh_exists, fact fh, rule ri_config_rep_chart, fact cp, fact old)
  from refresh_exists obtain p where refresh: "ri_chart_refresh G H T c d p"
    by (elim exE)
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H d" by (rule ri_chart_refresh_env, fact refresh, rule ri_config_rep_chart, fact cp, fact old)
  have names: "ri_name_only_perm p" by (fact refresh[unfolded ri_chart_refresh_def, THEN conjunct2, THEN conjunct2])
  note moved = ri_vin_prefix_transport_body[OF dim xf rel names env]
  let ?A = "RIPVIn (p \<bullet> e) x (p \<bullet> P)"
  let ?B = "RIPVIn (p \<bullet> e) x (p \<bullet> Q)"
  have pa: "p \<bullet> RIPVIn e x P = ?A" by (simp only: ri_proc.perm_simps ri_name_only_var[OF names])
  have pb: "p \<bullet> RIPVIn e x Q = ?B" by (simp only: ri_proc.perm_simps ri_name_only_var[OF names])
  have op: "ri_config_orbit G H T c (RIPVIn e x P) d ?A" unfolding pa[symmetric] by (rule ri_config_refresh_rep, fact cp, fact old, fact refresh)
  have oq: "ri_config_orbit G H T c (RIPVIn e x Q) d ?B" unfolding pb[symmetric] by (rule ri_config_refresh_rep, fact cq, fact old, fact refresh)
  have ca: "ri_config_rep G H T d ?A" by (rule ri_config_orbit_rep(2), fact op)
  have cb: "ri_config_rep G H T d ?B" by (rule ri_config_orbit_rep(2), fact oq)
  have xa: "X = ri_config_class G H T d ?A" unfolding xx by (rule ri_config_class_eq[THEN iffD2], fact cp, fact ca, fact op)
  have yb: "Y = ri_config_class G H T d ?B" unfolding yy by (rule ri_config_class_eq[THEN iffD2], fact cq, fact cb, fact oq)
  have ax: "ri_public_extension G H T J X (ri_config_class J H T d ?A)" unfolding xa by (rule ri_pack_extension_rep, fact ca, fact ext, fact fj, fact dc)
  have ay: "ri_public_extension G H T J Y (ri_config_class J H T d ?B)" unfolding yb by (rule ri_pack_extension_rep, fact cb, fact ext, fact fj, fact dc)
  have ue: "U = ri_config_class J H T d ?A" by (rule ri_public_extension_unique, fact dx, fact ax)
  have ve: "V = ri_config_class J H T d ?B" by (rule ri_public_extension_unique, fact dy, fact ay)
  show ?thesis unfolding ue ve by (rule ri_vin_prefix_weaken, fact ca, fact moved(1), fact moved(2), fact moved(3), fact ext, fact fj, fact dc)
qed

end
