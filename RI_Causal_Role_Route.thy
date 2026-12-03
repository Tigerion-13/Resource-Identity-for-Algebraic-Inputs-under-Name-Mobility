theory RI_Causal_Role_Route
  imports RI_Causal_Role_Owners
begin

lemma ri_causal_role_route_prefix_mem [simp]:
  "(i,j) \<in> ri_route_prefix xs ys M \<longleftrightarrow>
    (\<exists>u v. (u,v) \<in> M \<and> i = xs @ u \<and> j = ys @ v)"
  unfolding ri_route_prefix_def by auto

lemma ri_causal_role_route_id_mem [simp]:
  "(i,j) \<in> ri_route_id A \<longleftrightarrow> i = j \<and> i \<in> A"
  unfolding ri_route_id_def by auto

text \<open>For each actual route pair every communication role keeps its
  public subject. The statement applies to all seven tags; the other
  five have no communication roles. In particular SCExtr cannot move
  a use of the extruded private name from the left branch to the right.\<close>
lemma ri_sc_role_public:
  assumes sc: "ri_sc_route G T P Q c M" and pair: "(i,j) \<in> ri_prefix_route t c"
  shows "ri_role_public P i u a \<longleftrightarrow> ri_role_public Q j u a"
  using sc pair
proof (induction arbitrary: i j t u a rule: ri_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems by (simp add: ri_prefix_route.simps)
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems obtain b where l: "(i,b) \<in> ri_prefix_route t c1" and rr: "(b,j) \<in> ri_prefix_route t c2"
    by (auto simp only: ri_prefix_route.simps(3) ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_role_public P i u a \<longleftrightarrow> ri_role_public Q b u a"
    by (rule SCTrans.IH(1), fact l)
  have e2: "ri_role_public Q b u a \<longleftrightarrow> ri_role_public R j u a"
    by (rule SCTrans.IH(2), fact rr)
  show ?case by (rule trans, fact e1, fact e2)
next
  case SCParUnit
  show ?case using SCParUnit.prems by auto
next
  case SCParComm
  show ?case using SCParComm.prems by auto
next
  case SCParAssoc
  show ?case using SCParAssoc.prems by auto
next
  case SCNewUnit
  show ?case using SCNewUnit.prems by simp
next
  case SCNewComm
  show ?case using SCNewComm.prems by (auto simp: ri_role_public_new)
next
  case SCExtr
  note no = ri_role_public_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems by (auto simp: ri_role_public_new no)
next
  case SCAlgOut
  show ?case using SCAlgOut.prems by auto
next
  case SCAlgNGuard
  show ?case using SCAlgNGuard.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCAlgVGuard
  show ?case using SCAlgVGuard.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case using SCRep.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCNew
  show ?case using SCNew.prems SCNew.IH by (auto simp: ri_role_public_new)
next
  case SCNIn
  show ?case using SCNIn.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCVIn
  show ?case using SCVIn.prems by auto
next
  case SCNGuard
  show ?case using SCNGuard.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCVGuard
  show ?case using SCVGuard.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
qed

text \<open>The SAME certificate preserves the private-owner sharing
  relation on two role uses, even if they have different tags or belong
  to different input roles at one address. This is a bilateral invariant;
  it is stronger than preserving the number of live owners. NewComm
  exchanges the two disjuncts for binding at the adjacent frames. Extr
  uses the original freshness premise to exclude cross-branch binding.
  No congruence or owner extraction is selected independently.\<close>
theorem ri_sc_role_shared:
  assumes sc: "ri_sc_route G T P Q c M"
    and first: "(i,j) \<in> ri_prefix_route t c"
    and second: "(l,m) \<in> ri_prefix_route z c"
  shows "ri_role_shared P i u l v \<longleftrightarrow> ri_role_shared Q j u m v"
  using sc first second
proof (induction arbitrary: i j l m t z u v rule: ri_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems by simp
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems(1) obtain b where l1: "(i,b) \<in> ri_prefix_route t c1" and r1: "(b,j) \<in> ri_prefix_route t c2"
    by (auto simp only: ri_prefix_route.simps(3) ri_route_comp_def mem_Collect_eq prod.inject)
  from SCTrans.prems(2) obtain h where l2: "(l,h) \<in> ri_prefix_route z c1" and r2: "(h,m) \<in> ri_prefix_route z c2"
    by (auto simp only: ri_prefix_route.simps(3) ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_role_shared P i u l v \<longleftrightarrow> ri_role_shared Q b u h v"
    by (rule SCTrans.IH(1), fact l1, fact l2)
  have e2: "ri_role_shared Q b u h v \<longleftrightarrow> ri_role_shared R j u m v"
    by (rule SCTrans.IH(2), fact r1, fact r2)
  show ?case by (rule trans, fact e1, fact e2)
next
  case SCParUnit
  show ?case using SCParUnit.prems by auto
next
  case SCParComm
  show ?case using SCParComm.prems by auto
next
  case SCParAssoc
  show ?case using SCParAssoc.prems by auto
next
  case SCNewUnit
  show ?case using SCNewUnit.prems by simp
next
  case SCNewComm
  show ?case using SCNewComm.prems
    by (auto simp: ri_role_shared_new ri_role_public_new)
next
  case SCExtr
  note no = ri_role_public_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems
    by (auto simp: ri_role_shared_new ri_role_public_new no)
next
  case SCAlgOut
  show ?case by simp
next
  case SCAlgNGuard
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCAlgVGuard
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCNew
  note pub = ri_sc_role_public[OF SCNew.hyps(4)]
  show ?case using SCNew.prems SCNew.IH pub
    by (auto simp: ri_role_shared_new)
next
  case SCNIn
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCVIn
  show ?case by simp
next
  case SCNGuard
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCVGuard
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
qed

text \<open>In particular two uses in opposite operands of a parallel
  source cannot become uses of one private restriction by SC alone.\<close>
lemma ri_causal_cross_owner_exclusion:
  assumes sc: "ri_sc_route G T (RIPPar F P) Q c M"
    and left_at: "(RIBLeft # i,j) \<in> ri_prefix_route t c"
    and right_at: "(RIBRight # l,m) \<in> ri_prefix_route z c"
  shows "\<not> ri_role_shared Q j u m v"
proof -
  have eq: "ri_role_shared (RIPPar F P) (RIBLeft # i) u (RIBRight # l) v \<longleftrightarrow>
      ri_role_shared Q j u m v"
    by (rule ri_sc_role_shared, fact sc, fact left_at, fact right_at)
  show ?thesis using eq by simp
qed

end
