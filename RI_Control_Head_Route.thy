theory RI_Control_Head_Route
  imports RI_Value_Prefix_Compatibility
begin

text \<open>Control heads retain their actual continuations and the original
all-future guard equality. Tags alone do not justify firing a guard.\<close>
definition ri_control_head_eq :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_control_head_eq G T L M \<longleftrightarrow>
    (\<exists>P Q. L = RIPRep P \<and> M = RIPRep Q \<and> ri_sc G T P Q) \<or>
    (\<exists>c d P Q. L = RIPNGuard c P \<and> M = RIPNGuard d Q \<and> ri_ncond_eq G c d \<and> ri_sc G T P Q) \<or>
    (\<exists>c d P Q. L = RIPVGuard c P \<and> M = RIPVGuard d Q \<and> ri_vcond_eq T c d \<and> ri_sc G T P Q)"

lemma ri_control_head_eq_sym:
  "ri_control_head_eq G T L M \<Longrightarrow> ri_control_head_eq G T M L"
  unfolding ri_control_head_eq_def by (blast intro: ri_sc.SCSym ri_ncond_eq_sym ri_vcond_eq_sym)

lemma ri_control_head_eq_trans:
  "ri_control_head_eq G T L M \<Longrightarrow> ri_control_head_eq G T M N \<Longrightarrow> ri_control_head_eq G T L N"
  unfolding ri_control_head_eq_def
  by (auto simp: ri_proc.eq_iff intro: ri_sc.SCTrans ri_ncond_eq_trans ri_vcond_eq_trans)

lemma ri_control_ng_sc:
  assumes e: "ri_ncond_eq G c d" and s: "ri_sc G T P Q"
  shows "ri_sc G T (RIPNGuard c P) (RIPNGuard d Q)"
proof -
  note fin = ri_sc_finite[OF s]
  have c: "ri_ncond_wf G c" and d: "ri_ncond_wf G d" using e unfolding ri_ncond_eq_def by blast+
  have x: "ri_proc_wf G T (RIPNGuard c P)" by (rule ri_proc_wf.WFNGuard, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact c, rule ri_sc_source, fact s)
  have y: "ri_proc_wf G T (RIPNGuard d P)" by (rule ri_proc_wf.WFNGuard, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact d, rule ri_sc_source, fact s)
  show ?thesis by (rule ri_sc.SCTrans, rule ri_sc.SCAlgNGuard, fact e, fact x, fact y,
    rule ri_sc.SCNGuard, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact d, fact s)
qed

lemma ri_control_vg_sc:
  assumes e: "ri_vcond_eq T c d" and s: "ri_sc G T P Q"
  shows "ri_sc G T (RIPVGuard c P) (RIPVGuard d Q)"
proof -
  note fin = ri_sc_finite[OF s]
  have c: "ri_vcond_wf T c" and d: "ri_vcond_wf T d" using e unfolding ri_vcond_eq_def by blast+
  have x: "ri_proc_wf G T (RIPVGuard c P)" by (rule ri_proc_wf.WFVGuard, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact c, rule ri_sc_source, fact s)
  have y: "ri_proc_wf G T (RIPVGuard d P)" by (rule ri_proc_wf.WFVGuard, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact d, rule ri_sc_source, fact s)
  show ?thesis by (rule ri_sc.SCTrans, rule ri_sc.SCAlgVGuard, fact e, fact x, fact y,
    rule ri_sc.SCVGuard, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact d, fact s)
qed

lemma ri_control_head_eq_sc:
  "ri_control_head_eq G T L M \<Longrightarrow> ri_sc G T L M"
  unfolding ri_control_head_eq_def by (blast intro: ri_sc.SCRep ri_control_ng_sc ri_control_vg_sc)

lemma ri_control_head_eq_restrict:
  assumes h: "ri_control_head_eq G T L M" and ext: "ri_ctx_extends B G" and wf: "ri_proc_wf B T L"
  shows "ri_control_head_eq B T L M"
proof -
  have n: "ri_proc_names L \<subseteq> dom B" by (rule ri_proc_wf_names, fact wf)
  have f: "finite (dom G)" by (rule ri_sc_finite[THEN conjunct1], rule ri_control_head_eq_sc, fact h)
  from h n f ext show ?thesis unfolding ri_control_head_eq_def
    by (auto simp: ri_names_rep ri_names_ng ri_names_vg intro: ri_sc_strengthen_names ri_ncond_eq_restrict)
qed

lemma ri_control_head_eq_local_iff:
  assumes ext: "ri_ctx_extends B G" and eq: "ri_control_head_eq G T P Q"
  shows "ri_control_head_eq B T P L \<longleftrightarrow> ri_control_head_eq B T Q L"
proof (rule iffI)
  assume h: "ri_control_head_eq B T P L"
  have wf: "ri_proc_wf B T P" by (rule ri_sc_source, rule ri_control_head_eq_sc, fact h)
  have pq: "ri_control_head_eq B T P Q" by (rule ri_control_head_eq_restrict, fact eq, fact ext, fact wf)
  show "ri_control_head_eq B T Q L" by (rule ri_control_head_eq_trans, rule ri_control_head_eq_sym, fact pq, fact h)
next
  assume h: "ri_control_head_eq B T Q L"
  have wf: "ri_proc_wf B T Q" by (rule ri_sc_source, rule ri_control_head_eq_sc, fact h)
  have qp: "ri_control_head_eq B T Q P" by (rule ri_control_head_eq_restrict, rule ri_control_head_eq_sym, fact eq, fact ext, fact wf)
  show "ri_control_head_eq B T P L" by (rule ri_control_head_eq_trans, rule ri_control_head_eq_sym, fact qp, fact h)
qed

lemma ri_control_eq_rep:
  "ri_sc G T P Q \<Longrightarrow> ri_control_head_eq G T (RIPRep P) (RIPRep Q)"
  unfolding ri_control_head_eq_def by blast
lemma ri_control_eq_ng:
  "ri_ncond_eq G c d \<Longrightarrow> ri_sc G T P Q \<Longrightarrow> ri_control_head_eq G T (RIPNGuard c P) (RIPNGuard d Q)"
  unfolding ri_control_head_eq_def by blast
lemma ri_control_eq_vg:
  "ri_vcond_eq T c d \<Longrightarrow> ri_sc G T P Q \<Longrightarrow> ri_control_head_eq G T (RIPVGuard c P) (RIPVGuard d Q)"
  unfolding ri_control_head_eq_def by blast

lemma ri_control_ng_body:
  assumes wf: "ri_proc_wf G T (RIPNGuard c P)"
  shows "ri_proc_wf G T P \<and> ri_ncond_wf G c"
  using wf by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
lemma ri_control_vg_body:
  assumes wf: "ri_proc_wf G T (RIPVGuard c P)"
  shows "ri_proc_wf G T P \<and> ri_vcond_wf T c"
  using wf by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
lemma ri_control_rep_body:
  assumes wf: "ri_proc_wf G T (RIPRep P)"
  shows "ri_proc_wf G T P"
  using wf by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)

definition ri_control_view where
  "ri_control_view B T P i L \<longleftrightarrow> (\<exists>A. ri_free_leaf P i A \<and> ri_control_head_eq B T A L)"

lemma ri_control_view_position:
  "ri_control_view B T P i L \<Longrightarrow> i \<in> ri_all_positions P"
  unfolding ri_control_view_def by (blast intro: ri_free_leaf_position)

lemma ri_control_view_typed:
  assumes h: "ri_control_view B T P i L"
  shows "ri_proc_wf B T L"
  using h unfolding ri_control_view_def by (meson ri_control_head_eq_sc ri_sc_target)

lemma ri_control_view_left [simp]:
  "ri_control_view B T (RIPPar P Q) (RIBLeft # i) L \<longleftrightarrow> ri_control_view B T P i L"
  unfolding ri_control_view_def by simp
lemma ri_control_view_right [simp]:
  "ri_control_view B T (RIPPar P Q) (RIBRight # i) L \<longleftrightarrow> ri_control_view B T Q i L"
  unfolding ri_control_view_def by simp
lemma ri_control_view_new:
  assumes nf: "r \<notin> dom B"
  shows "ri_control_view B T (RIPNew r K P) (RIBBody # i) L \<longleftrightarrow> ri_control_view B T P i L"
proof (rule iffI)
  assume h: "ri_control_view B T (RIPNew r K P) (RIBBody # i) L"
  show "ri_control_view B T P i L" using h unfolding ri_control_view_def ri_free_leaf_new by blast
next
  assume h: "ri_control_view B T P i L"
  from h obtain A where leaf: "ri_free_leaf P i A" and eq: "ri_control_head_eq B T A L"
    unfolding ri_control_view_def by (elim exE conjE)
  have aw: "ri_proc_wf B T A" by (rule ri_sc_source, rule ri_control_head_eq_sc, fact eq)
  have names: "ri_proc_names A \<subseteq> dom B" by (rule ri_proc_wf_names, fact aw)
  have absent: "r \<notin> ri_proc_names A" using names nf by blast
  have outer: "ri_free_leaf (RIPNew r K P) (RIBBody # i) A"
    by (rule ri_free_leaf.FLNew, fact leaf, fact absent)
  show "ri_control_view B T (RIPNew r K P) (RIBBody # i) L" unfolding ri_control_view_def
    by (rule exI[where x=A], rule conjI, fact outer, fact eq)
qed

lemma ri_control_view_root:
  assumes root: "[] \<in> ri_all_positions P"
  shows "ri_control_view B T P i L \<longleftrightarrow> i = [] \<and> ri_control_head_eq B T P L"
  unfolding ri_control_view_def ri_free_leaf_root[OF root] by auto

lemma ri_control_head_eq_other:
  "\<not> ri_control_head_eq B T (RIPVOut a v :: 'd::fs ri_proc) L"
  "\<not> ri_control_head_eq B T (RIPNOut a b :: 'd::fs ri_proc) L"
  "\<not> ri_control_head_eq B T (RIPNIn a n K P) L"
  "\<not> ri_control_head_eq B T (RIPVIn e x P) L"
  unfolding ri_control_head_eq_def by (auto simp: ri_proc.eq_iff)
lemma ri_control_view_other:
  "\<not> ri_control_view B T (RIPVOut a v :: 'd::fs ri_proc) i L"
  "\<not> ri_control_view B T (RIPNOut a b :: 'd::fs ri_proc) i L"
  "\<not> ri_control_view B T (RIPNIn a n K P) i L"
  "\<not> ri_control_view B T (RIPVIn e x P) i L"
  by (simp_all add: ri_control_view_root ri_control_head_eq_other)

theorem ri_sc_control_view:
  assumes sc: "ri_all_sc_route G T P Q c M" and pair: "(i,j) \<in> M"
    and ext: "ri_ctx_extends B G"
  shows "ri_control_view B T P i L \<longleftrightarrow> ri_control_view B T Q j L"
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
  have e1: "ri_control_view B T P i L \<longleftrightarrow> ri_control_view B T Q b L"
    by (rule SCTrans.IH(1), fact l, fact SCTrans.prems(2))
  have e2: "ri_control_view B T Q b L \<longleftrightarrow> ri_control_view B T R j L"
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
  show ?case using SCNewComm.prems(1) by (auto simp: ri_control_view_new[OF af] ri_control_view_new[OF bf])
next
  case (SCExtr a G P T K Q)
  have af: "a \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCExtr.prems(2), fact SCExtr.hyps(1))
  show ?case using SCExtr.prems(1) by (auto simp: ri_control_view_new[OF af])
next
  case SCAlgOut
  show ?case by (simp add: ri_control_view_other)
next
  case (SCAlgNGuard G c d T P)
  have h: "ri_control_head_eq G T (RIPNGuard c P) (RIPNGuard d P)"
    by (rule ri_control_eq_ng, fact SCAlgNGuard.hyps(1), rule ri_sc.SCRef,
      rule ri_control_ng_body[THEN conjunct1], fact SCAlgNGuard.hyps(2))
  have eq: "ri_control_head_eq B T (RIPNGuard c P) L \<longleftrightarrow> ri_control_head_eq B T (RIPNGuard d P) L"
    by (rule ri_control_head_eq_local_iff, fact SCAlgNGuard.prems(2), fact h)
  have ij: "i = j" using SCAlgNGuard.prems(1) unfolding ri_route_id_def by auto
  show ?case using ij by (simp add: ri_control_view_root eq)
next
  case (SCAlgVGuard T c d G P)
  have h: "ri_control_head_eq G T (RIPVGuard c P) (RIPVGuard d P)"
    by (rule ri_control_eq_vg, fact SCAlgVGuard.hyps(1), rule ri_sc.SCRef,
      rule ri_control_vg_body[THEN conjunct1], fact SCAlgVGuard.hyps(2))
  have eq: "ri_control_head_eq B T (RIPVGuard c P) L \<longleftrightarrow> ri_control_head_eq B T (RIPVGuard d P) L"
    by (rule ri_control_head_eq_local_iff, fact SCAlgVGuard.prems(2), fact h)
  have ij: "i = j" using SCAlgVGuard.prems(1) unfolding ri_route_id_def by auto
  show ?case using ij by (simp add: ri_control_view_root eq)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case (SCRep G T P Q c1 m1)
  have h: "ri_control_head_eq G T (RIPRep P) (RIPRep Q)"
    by (rule ri_control_eq_rep, rule ri_all_sc_route_forget, fact SCRep.hyps)
  have eq: "ri_control_head_eq B T (RIPRep P) L \<longleftrightarrow> ri_control_head_eq B T (RIPRep Q) L"
    by (rule ri_control_head_eq_local_iff, fact SCRep.prems(2), fact h)
  have ij: "i = j" using SCRep.prems(1) unfolding ri_route_id_def by auto
  show ?case using ij by (simp add: ri_control_view_root eq)
next
  case (SCNew G T a K P Q c1 m1)
  have af: "a \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCNew.prems(2), fact SCNew.hyps(3))
  have eg: "ri_ctx_extends B (G(a := Some K))"
    using SCNew.prems(2) SCNew.hyps(3) unfolding ri_ctx_extends_def dom_def by (auto simp: fun_upd_apply)
  show ?case using SCNew.prems(1) SCNew.IH[OF _ eg] by (auto simp: ri_control_view_new[OF af])
next
  case SCNIn
  show ?case by (simp add: ri_control_view_other)
next
  case SCVIn
  show ?case by (simp add: ri_control_view_other)
next
  case (SCNGuard G T c P Q c1 m1)
  have h: "ri_control_head_eq G T (RIPNGuard c P) (RIPNGuard c Q)"
    by (rule ri_control_eq_ng, rule ri_ncond_eq_refl, fact SCNGuard.hyps(3), rule ri_all_sc_route_forget, fact SCNGuard.hyps(4))
  have eq: "ri_control_head_eq B T (RIPNGuard c P) L \<longleftrightarrow> ri_control_head_eq B T (RIPNGuard c Q) L"
    by (rule ri_control_head_eq_local_iff, fact SCNGuard.prems(2), fact h)
  have ij: "i = j" using SCNGuard.prems(1) unfolding ri_route_id_def by auto
  show ?case using ij by (simp add: ri_control_view_root eq)
next
  case (SCVGuard G T c P Q c1 m1)
  have h: "ri_control_head_eq G T (RIPVGuard c P) (RIPVGuard c Q)"
    by (rule ri_control_eq_vg, rule ri_vcond_eq_refl, fact SCVGuard.hyps(3), rule ri_all_sc_route_forget, fact SCVGuard.hyps(4))
  have eq: "ri_control_head_eq B T (RIPVGuard c P) L \<longleftrightarrow> ri_control_head_eq B T (RIPVGuard c Q) L"
    by (rule ri_control_head_eq_local_iff, fact SCVGuard.prems(2), fact h)
  have ij: "i = j" using SCVGuard.prems(1) unfolding ri_route_id_def by auto
  show ?case using ij by (simp add: ri_control_view_root eq)
qed

lemma ri_control_view_sc_singleton:
  assumes sc: "ri_sc G T P Q" and ext: "ri_ctx_extends B G"
    and view: "ri_control_view B T P i L" and one: "ri_all_positions P = {i}"
  shows "\<exists>j. ri_all_positions Q = {j} \<and> ri_control_view B T Q j L"
proof -
  from ri_sc_route_exists[OF sc] obtain c M where rr: "ri_sc_route G T P Q c M" by (elim exE)
  from ri_all_sc_route_lift[OF rr] obtain N where all_at: "ri_all_sc_route G T P Q c N" by (elim exE)
  have bij: "ri_route_bij (ri_all_positions P) (ri_all_positions Q) N" by (rule ri_all_sc_route_bij, fact all_at)
  have im: "i \<in> ri_all_positions P" unfolding one by simp
  have pair: "(i,ri_route_at N i) \<in> N" by (rule ri_route_at_pair, fact bij, fact im)
  have v: "ri_control_view B T Q (ri_route_at N i) L"
    by (rule ri_sc_control_view[OF all_at pair ext, THEN iffD1], fact view)
  have img: "ri_route_at N ` ri_all_positions P = ri_all_positions Q" by (rule ri_route_at_image, fact bij)
  have img0: "{ri_route_at N i} = ri_all_positions Q" using img unfolding one by simp
  have singleton: "ri_all_positions Q = {ri_route_at N i}" by (rule sym, fact img0)
  show ?thesis by (rule exI[where x="ri_route_at N i"], rule conjI, fact singleton, fact v)
qed


end
