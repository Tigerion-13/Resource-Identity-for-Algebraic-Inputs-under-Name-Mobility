theory RI_Control_Head_Reduction
  imports RI_Value_Prefix_Compatibility
begin

section \<open>Control Head Route\<close>

(* Source theory: RI_Control_Head_Route (v1.1.0). Original body follows. *)

text \<open>Control heads retain their actual continuations and the original
all-future guard equality. Tags alone do not justify firing a guard.\<close>
definition ri_control_head_eq :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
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
  "\<not> ri_control_head_eq B T (RIPVOut a v :: 'd::{fs,ab_group_add} ri_proc) L"
  "\<not> ri_control_head_eq B T (RIPNOut a b :: 'd::{fs,ab_group_add} ri_proc) L"
  "\<not> ri_control_head_eq B T (RIPNIn a n K P) L"
  "\<not> ri_control_head_eq B T (RIPVIn e x P) L"
  unfolding ri_control_head_eq_def by (auto simp: ri_proc.eq_iff)
lemma ri_control_view_other:
  "\<not> ri_control_view B T (RIPVOut a v :: 'd::{fs,ab_group_add} ri_proc) i L"
  "\<not> ri_control_view B T (RIPNOut a b :: 'd::{fs,ab_group_add} ri_proc) i L"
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



section \<open>Control Head Reduction\<close>

(* Source theory: RI_Control_Head_Reduction (v1.1.0). Original body follows. *)

lemma ri_control_prim_root:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes p: "ri_prim k G T L R"
    and one: "ri_all_positions L \<subseteq> {i}"
  shows "[] \<in> ri_all_positions L"
  using p one
proof (induction arbitrary: i rule: ri_prim.induct)
  case NCom
  show ?case using NCom.prems by (auto simp: ri_all_positions_par ri_path_prefix_def)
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
  have prov: "[RIBLeft] \<in> ri_all_positions (ri_provider_list e u rs :: 'd ri_proc)"
    using ne by (cases rs) (simp_all add: ri_all_positions_par ri_path_prefix_def)
  have left: "[RIBLeft, RIBLeft] \<in> ri_all_positions
      (RIPPar (ri_provider_list e u rs) (RIPVIn e x P))"
    using prov by (auto simp: ri_all_positions_par ri_path_prefix_def)
  have right: "[RIBRight] \<in> ri_all_positions
      (RIPPar (ri_provider_list e u rs) (RIPVIn e x P))"
    by (simp add: ri_all_positions_par ri_path_prefix_def)
  have li: "[RIBLeft, RIBLeft] = i"
    using subsetD[OF VSync.prems left] by simp
  have ri: "[RIBRight] = i"
    using subsetD[OF VSync.prems right] by simp
  have impossible: "[RIBLeft, RIBLeft] = [RIBRight]"
    by (rule trans[OF li ri[symmetric]])
  from impossible show ?case by simp
qed

text \<open>Every primitive source has an active position. For VSync the
  receiver already witnesses nonemptiness, independently of the size
  of the selected provider enumeration.\<close>
lemma ri_control_prim_positions_nonempty:
  assumes p: "ri_prim k G T L R"
  shows "ri_all_positions L \<noteq> {}"
  using p
proof (induction rule: ri_prim.induct)
  case NCom show ?case by (simp add: ri_all_positions_par ri_path_prefix_def)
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
  have at: "[RIBRight] \<in> ri_all_positions
      (RIPPar (ri_provider_list e u rs) (RIPVIn e x P))"
    by (simp add: ri_all_positions_par ri_path_prefix_def)
  show ?case using at by auto
qed

lemma ri_control_context_leaf:
  assumes root: "[] \<in> ri_all_positions L"
    and leaf: "ri_free_leaf (ri_act_plug C L) (ri_active_address C) A"
  shows "A = L"
  using leaf
proof (induction C)
  case Nil show ?case using Nil.prems by (simp add: ri_free_leaf_root[OF root])
next
  case (Cons f C)
  show ?case using Cons.prems Cons.IH by (cases f) (auto simp: ri_free_leaf_new)
qed

lemma ri_control_empty_frame:
  assumes ctx: "ri_act_wf G T C H U"
    and emp: "ri_all_positions (ri_act_plug C RIPZero) = {}"
    and w: "ri_proc_wf G T R"
  shows "ri_sc G T (ri_act_plug C R) R"
  using ctx emp w
proof (induction rule: ri_act_wf.induct)
  case AHole show ?case by (simp add: AHole.prems(2) ri_sc.SCRef)
next
  case (ALeft G T C H U S)
  have emp: "ri_all_positions (ri_act_plug C RIPZero) = {}" and se: "ri_all_positions S = {}"
    using ALeft.prems(1) by (auto simp: ri_all_positions_par ri_path_prefix_def)
  have a: "ri_sc G T (ri_act_plug C R) R" by (rule ALeft.IH, fact emp, fact ALeft.prems(2))
  have b: "ri_sc G T S RIPZero" by (rule ri_all_positions_empty_sc, fact ALeft.hyps(2), fact se)
  show ?case unfolding ri_act_plug.simps by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact a, fact b, rule ri_sc_par_unit, fact ALeft.prems(2))
next
  case (ARight G T S C H U)
  have emp: "ri_all_positions (ri_act_plug C RIPZero) = {}" and se: "ri_all_positions S = {}"
    using ARight.prems(1) by (auto simp: ri_all_positions_par ri_path_prefix_def)
  have a: "ri_sc G T (ri_act_plug C R) R" by (rule ARight.IH, fact emp, fact ARight.prems(2))
  have b: "ri_sc G T S RIPZero" by (rule ri_all_positions_empty_sc, fact ARight.hyps(1), fact se)
  show ?case unfolding ri_act_plug.simps by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact b, fact a,
    rule ri_sc.SCSym, rule ri_colour_left_unit, fact ARight.prems(2))
next
  case (ANew G T n K C H U)
  have emp: "ri_all_positions (ri_act_plug C RIPZero) = {}"
    using ANew.prems(1) by (auto simp: ri_all_positions_new ri_path_prefix_def)
  have wf: "ri_proc_wf (G(n := Some K)) T R" by (rule ri_owner_weaken_one, fact ANew.prems(2), fact ANew.hyps(3))
  have a: "ri_sc (G(n := Some K)) T (ri_act_plug C R) R" by (rule ANew.IH, fact emp, fact wf)
  show ?case unfolding ri_act_plug.simps by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact ANew.hyps(1), fact ANew.hyps(2),
    fact ANew.hyps(3), fact a, rule ri_sc_vacuous_new, fact ANew.prems(2), fact ANew.hyps(3))
qed

lemma ri_control_prim_transport:
  assumes h: "ri_control_head_eq G T L M" and p: "ri_prim k G T L R"
  shows "\<exists>S. ri_prim k G T M S \<and> ri_sc G T S R"
proof -
  have sc: "ri_sc G T L M" by (rule ri_control_head_eq_sc, fact h)
  have fg: "finite (dom G)" by (rule ri_sc_finite[THEN conjunct1], fact sc)
  from p h fg show ?thesis
  proof (induction rule: ri_prim.induct)
    case NCom then show ?case unfolding ri_control_head_eq_def by (simp add: ri_proc.eq_iff)
  next
    case VSync then show ?case unfolding ri_control_head_eq_def by (simp add: ri_proc.eq_iff)
  next
    case (Spawn G T P k)
    from Spawn.prems(1) obtain Q where m: "M = RIPRep Q" and s: "ri_sc G T P Q"
      unfolding ri_control_head_eq_def by (auto simp: ri_proc.eq_iff)
    have step: "ri_prim k G T M (RIPPar Q (RIPRep Q))" unfolding m by (rule ri_prim.Spawn, rule ri_sc_target, fact s)
    have tail: "ri_sc G T (RIPRep Q) (RIPRep P)" by (rule ri_sc.SCRep, rule ri_sc.SCSym, fact s)
    have out: "ri_sc G T (RIPPar Q (RIPRep Q)) (RIPPar P (RIPRep P))"
      by (rule ri_sc.SCPar, rule ri_sc.SCSym, fact s, fact tail)
    show ?case using step out by blast
  next
    case (NGTrue G c T P k)
    from NGTrue.prems(1) obtain d Q where m: "M = RIPNGuard d Q" and e: "ri_ncond_eq G c d" and s: "ri_sc G T P Q"
      unfolding ri_control_head_eq_def by (auto simp: ri_proc.eq_iff)
    have v: "ri_nverdict G d = RITrue" using ri_ncond_eq_verdict[OF e NGTrue.prems(2)] NGTrue.hyps(3) by simp
    have d: "ri_ncond_wf G d" using e unfolding ri_ncond_eq_def by blast
    have step: "ri_prim k G T M Q" unfolding m by (rule ri_prim.NGTrue, fact d, rule ri_sc_target, fact s, fact v)
    show ?case using step ri_sc.SCSym[OF s] by blast
  next
    case (NGFalse G c T P k)
    from NGFalse.prems(1) obtain d Q where m: "M = RIPNGuard d Q" and e: "ri_ncond_eq G c d" and s: "ri_sc G T P Q"
      unfolding ri_control_head_eq_def by (auto simp: ri_proc.eq_iff)
    have v: "ri_nverdict G d = RIFalse" using ri_ncond_eq_verdict[OF e NGFalse.prems(2)] NGFalse.hyps(3) by simp
    have d: "ri_ncond_wf G d" using e unfolding ri_ncond_eq_def by blast
    have step: "ri_prim k G T M RIPZero" unfolding m by (rule ri_prim.NGFalse, fact d, rule ri_sc_target, fact s, fact v)
    have zz: "ri_sc G T RIPZero RIPZero" by (rule ri_sc.SCRef, rule ri_colour_zero_wf, rule ri_sc_source, fact s)
    show ?case using step zz by blast
  next
    case (VGTrue T c G P k)
    from VGTrue.prems(1) obtain d Q where m: "M = RIPVGuard d Q" and e: "ri_vcond_eq T c d" and s: "ri_sc G T P Q"
      unfolding ri_control_head_eq_def by (auto simp: ri_proc.eq_iff)
    have v: "ri_vverdict T d = RITrue" using ri_vcond_eq_verdict[OF e] VGTrue.hyps(3) by simp
    have d: "ri_vcond_wf T d" using e unfolding ri_vcond_eq_def by blast
    have step: "ri_prim k G T M Q" unfolding m by (rule ri_prim.VGTrue, fact d, rule ri_sc_target, fact s, fact v)
    show ?case using step ri_sc.SCSym[OF s] by blast
  next
    case (VGFalse T c G P k)
    from VGFalse.prems(1) obtain d Q where m: "M = RIPVGuard d Q" and e: "ri_vcond_eq T c d" and s: "ri_sc G T P Q"
      unfolding ri_control_head_eq_def by (auto simp: ri_proc.eq_iff)
    have v: "ri_vverdict T d = RIFalse" using ri_vcond_eq_verdict[OF e] VGFalse.hyps(3) by simp
    have d: "ri_vcond_wf T d" using e unfolding ri_vcond_eq_def by blast
    have step: "ri_prim k G T M RIPZero" unfolding m by (rule ri_prim.VGFalse, fact d, rule ri_sc_target, fact s, fact v)
    have zz: "ri_sc G T RIPZero RIPZero" by (rule ri_sc.SCRef, rule ri_colour_zero_wf, rule ri_sc_source, fact s)
    show ?case using step zz by blast
  qed
qed

text \<open>The exact primitive of an isolated control process, including
arbitrary nested RedCong, is a control firing. In particular no selected
provider can come from the inactive continuation.\<close>
theorem ri_control_isolated_red:
  assumes h: "ri_control_head_eq G T P P" and r: "ri_red k G T P Q"
  shows "\<exists>S. ri_prim k G T P S \<and> ri_sc G T S Q"
proof -
  obtain C H U L R where ctx: "ri_act_wf G T C H U" and p: "ri_prim k H U L R"
    and pre: "ri_sc G T P (ri_act_plug C L)" and post: "ri_sc G T (ri_act_plug C R) Q"
    by (rule ri_red_single_primitive[OF r])
  have one: "ri_all_positions P = {[]}" using h unfolding ri_control_head_eq_def by auto
  have v: "ri_control_view G T P [] P" unfolding ri_control_view_def
    by (rule exI[where x=P], rule conjI, rule ri_free_leaf.FLRoot, simp add: one, fact h)
  have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  obtain j where j: "ri_all_positions (ri_act_plug C L) = {j}" and view: "ri_control_view G T (ri_act_plug C L) j P"
    using ri_control_view_sc_singleton[OF pre ext v one] by blast
  have image: "ri_path_prefix (ri_active_address C) (ri_all_positions L) \<subseteq> {j}"
    using j ri_all_plug_positions[where C=C and B=L] by blast
  have nonempty: "ri_all_positions L \<noteq> {}"
    by (rule ri_control_prim_positions_nonempty, fact p)
  from nonempty obtain i where i: "i \<in> ri_all_positions L" by blast
  have single: "ri_all_positions L \<subseteq> {i}" using image i unfolding ri_path_prefix_def by auto
  have root: "[] \<in> ri_all_positions L" by (rule ri_control_prim_root, fact p, fact single)
  have addr: "j = ri_active_address C" using image root unfolding ri_path_prefix_def by auto
  from view obtain A where leaf: "ri_free_leaf (ri_act_plug C L) j A" and he: "ri_control_head_eq G T A P"
    unfolding ri_control_view_def by blast
  have al: "A = L" by (rule ri_control_context_leaf, fact root, fact leaf[unfolded addr])
  have cmp: "ri_control_head_eq G T L P" by (fact he[unfolded al])
  have lw: "ri_proc_wf G T L" by (rule ri_sc_source, rule ri_control_head_eq_sc, fact cmp)
  have tu: "T = U" by (rule ri_act_same_values, fact ctx)
  have small: "ri_prim k G T L R"
    by (rule ri_prim_strengthen_names, fact p[folded tu], rule ri_act_name_extension, fact ctx, rule ri_proc_wf_names, fact lw)
  have rw: "ri_proc_wf G T R" by (rule ri_prim_typed[THEN conjunct2], fact small)
  have root_image: "ri_active_address C @ [] \<in>
      (\<lambda>i. ri_active_address C @ i) ` ri_all_positions L"
    by (rule imageI, fact root)
  have in_image: "j \<in> ri_path_prefix (ri_active_address C) (ri_all_positions L)"
    unfolding addr ri_path_prefix_def using root_image by simp
  have union_eq: "ri_all_positions (ri_act_plug C RIPZero) \<union>
      ri_path_prefix (ri_active_address C) (ri_all_positions L) = {j}"
    by (rule trans[OF ri_all_plug_positions[symmetric] j])
  have disjoint: "ri_all_positions (ri_act_plug C RIPZero) \<inter>
      ri_path_prefix (ri_active_address C) (ri_all_positions L) = {}"
    by (rule ri_all_plug_positions_disjoint)
  have emp: "ri_all_positions (ri_act_plug C RIPZero) = {}"
  proof (rule ccontr)
    assume ne: "ri_all_positions (ri_act_plug C RIPZero) \<noteq> {}"
    then obtain q where q: "q \<in> ri_all_positions (ri_act_plug C RIPZero)" by blast
    have qu: "q \<in> ri_all_positions (ri_act_plug C RIPZero) \<union>
        ri_path_prefix (ri_active_address C) (ri_all_positions L)"
      by (rule UnI1, fact q)
    have qj: "q = j" using qu unfolding union_eq by simp
    have jq: "j \<in> ri_all_positions (ri_act_plug C RIPZero)" by (fact q[unfolded qj])
    have bad: "j \<in> ri_all_positions (ri_act_plug C RIPZero) \<inter>
        ri_path_prefix (ri_active_address C) (ri_all_positions L)"
      by (rule IntI, fact jq, fact in_image)
    from bad show False unfolding disjoint by simp
  qed
  have erase: "ri_sc G T (ri_act_plug C R) R" by (rule ri_control_empty_frame, fact ctx, fact emp, fact rw)
  obtain S where ps: "ri_prim k G T P S" and sr: "ri_sc G T S R" using ri_control_prim_transport[OF cmp small] by blast
  have sq: "ri_sc G T S Q" by (rule ri_sc.SCTrans, fact sr, rule ri_sc.SCTrans, rule ri_sc.SCSym, fact erase, fact post)
  show ?thesis using ps sq by blast
qed

lemma ri_control_ng_red:
  assumes r: "ri_red k G T (RIPNGuard c P) Q"
  shows "(ri_nverdict G c = RITrue \<and> ri_sc G T P Q) \<or>
    (ri_nverdict G c = RIFalse \<and> ri_sc G T RIPZero Q)"
proof -
  note wf = ri_control_ng_body[OF ri_red_source[OF r]]
  have h: "ri_control_head_eq G T (RIPNGuard c P) (RIPNGuard c P)"
    by (rule ri_control_eq_ng, rule ri_ncond_eq_refl, fact wf[THEN conjunct2], rule ri_sc.SCRef, fact wf[THEN conjunct1])
  obtain S where p: "ri_prim k G T (RIPNGuard c P) S" and s: "ri_sc G T S Q" using ri_control_isolated_red[OF h r] by blast
  from p s show ?thesis by (cases rule: ri_prim.cases) (auto simp: ri_proc.eq_iff)
qed
lemma ri_control_vg_red:
  assumes r: "ri_red k G T (RIPVGuard c P) Q"
  shows "(ri_vverdict T c = RITrue \<and> ri_sc G T P Q) \<or>
    (ri_vverdict T c = RIFalse \<and> ri_sc G T RIPZero Q)"
proof -
  note wf = ri_control_vg_body[OF ri_red_source[OF r]]
  have h: "ri_control_head_eq G T (RIPVGuard c P) (RIPVGuard c P)"
    by (rule ri_control_eq_vg, rule ri_vcond_eq_refl, fact wf[THEN conjunct2], rule ri_sc.SCRef, fact wf[THEN conjunct1])
  obtain S where p: "ri_prim k G T (RIPVGuard c P) S" and s: "ri_sc G T S Q" using ri_control_isolated_red[OF h r] by blast
  from p s show ?thesis by (cases rule: ri_prim.cases) (auto simp: ri_proc.eq_iff)
qed
lemma ri_control_rep_red:
  assumes r: "ri_red k G T (RIPRep P) Q"
  shows "ri_sc G T (RIPPar P (RIPRep P)) Q"
proof -
  have h: "ri_control_head_eq G T (RIPRep P) (RIPRep P)"
    by (rule ri_control_eq_rep, rule ri_sc.SCRef, rule ri_control_rep_body, rule ri_red_source, fact r)
  obtain S where p: "ri_prim k G T (RIPRep P) S" and s: "ri_sc G T S Q" using ri_control_isolated_red[OF h r] by blast
  from p s show ?thesis by (cases rule: ri_prim.cases) (auto simp: ri_proc.eq_iff)
qed

end
