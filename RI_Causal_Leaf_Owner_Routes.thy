theory RI_Causal_Leaf_Owner_Routes
  imports RI_Causal_Leaf_Owners
begin

lemma ri_sc_leaf_public:
  assumes sc: "ri_all_sc_route G T P Q c M" and pair: "(i,j) \<in> M"
  shows "ri_leaf_public P i a \<longleftrightarrow> ri_leaf_public Q j a"
  using sc pair
proof (induction arbitrary: i j a rule: ri_all_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems by (simp)
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems obtain b where l: "(i,b) \<in> m1" and rr: "(b,j) \<in> m2"
    by (auto simp only: ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_leaf_public P i a \<longleftrightarrow> ri_leaf_public Q b a"
    by (rule SCTrans.IH(1), fact l)
  have e2: "ri_leaf_public Q b a \<longleftrightarrow> ri_leaf_public R j a"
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
  show ?case using SCNewComm.prems by (auto simp: ri_leaf_public_new)
next
  case SCExtr
  note no = ri_leaf_public_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems by (auto simp: ri_leaf_public_new no)
next
  case SCAlgOut
  show ?case using SCAlgOut.prems
    by (simp add: ri_leaf_public_root ri_names_vout)
next
  case SCAlgNGuard
  show ?case using SCAlgNGuard.prems SCAlgNGuard.hyps(1)
    by (auto simp: ri_leaf_public_root ri_names_ng ri_ncond_eq_def)
next
  case SCAlgVGuard
  show ?case using SCAlgVGuard.prems
    by (simp add: ri_leaf_public_root ri_names_vg)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case (SCRep G T P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCRep.hyps)
  show ?case using SCRep.prems by (simp add: ri_leaf_public_root ri_names_rep names)
next
  case SCNew
  show ?case using SCNew.prems SCNew.IH by (auto simp: ri_leaf_public_new)
next
  case (SCNIn G T a n K P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCNIn.hyps(5))
  show ?case using SCNIn.prems by (simp add: ri_leaf_public_root ri_names_nin names)
next
  case (SCVIn G T e D x P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCVIn.hyps(5))
  show ?case using SCVIn.prems by (simp add: ri_leaf_public_root ri_names_vin names)
next
  case (SCNGuard G T c P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCNGuard.hyps(4))
  show ?case using SCNGuard.prems by (simp add: ri_leaf_public_root ri_names_ng names)
next
  case (SCVGuard G T c P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCVGuard.hyps(4))
  show ?case using SCVGuard.prems by (simp add: ri_leaf_public_root ri_names_vg names)
qed

text \<open>The SAME certificate preserves sharing of an active private owner between two leaves, including their continuations. This is a bilateral invariant;
  it is stronger than preserving the number of live owners. NewComm
  exchanges the two disjuncts for binding at the adjacent frames. Extr
  uses the original freshness premise to exclude cross-branch binding.
  No congruence or owner extraction is selected independently.\<close>
theorem ri_sc_leaf_shared:
  assumes sc: "ri_all_sc_route G T P Q c M"
    and first: "(i,j) \<in> M"
    and second: "(l,m) \<in> M"
  shows "ri_leaf_shared P i l \<longleftrightarrow> ri_leaf_shared Q j m"
  using sc first second
proof (induction arbitrary: i j l m rule: ri_all_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems by simp
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems(1) obtain b where l1: "(i,b) \<in> m1" and r1: "(b,j) \<in> m2"
    by (auto simp only: ri_route_comp_def mem_Collect_eq prod.inject)
  from SCTrans.prems(2) obtain h where l2: "(l,h) \<in> m1" and r2: "(h,m) \<in> m2"
    by (auto simp only: ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_leaf_shared P i l \<longleftrightarrow> ri_leaf_shared Q b h"
    by (rule SCTrans.IH(1), fact l1, fact l2)
  have e2: "ri_leaf_shared Q b h \<longleftrightarrow> ri_leaf_shared R j m"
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
    by (auto simp: ri_leaf_shared_new ri_leaf_public_new)
next
  case SCExtr
  note no = ri_leaf_public_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems
    by (auto simp: ri_leaf_shared_new ri_leaf_public_new no)
next
  case SCAlgOut
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCAlgNGuard
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCAlgVGuard
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCNew
  note pub = ri_sc_leaf_public[OF SCNew.hyps(4)]
  show ?case using SCNew.prems SCNew.IH pub
    by (auto simp: ri_leaf_shared_new)
next
  case SCNIn
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCVIn
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCNGuard
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCVGuard
  show ?case by (simp add: ri_leaf_shared_root)
qed


lemma ri_causal_leaf_cross_owner_exclusion:
  assumes sc: "ri_all_sc_route G T (RIPPar F P) Q c M"
    and left_at: "(RIBLeft # i,j) \<in> M"
    and right_at: "(RIBRight # l,m) \<in> M"
  shows "\<not> ri_leaf_shared Q j m"
proof -
  have eq: "ri_leaf_shared (RIPPar F P) (RIBLeft # i) (RIBRight # l) \<longleftrightarrow>
      ri_leaf_shared Q j m"
    by (rule ri_sc_leaf_shared, fact sc, fact left_at, fact right_at)
  show ?thesis using eq by simp
qed

end
