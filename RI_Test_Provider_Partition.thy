theory RI_Test_Provider_Partition
  imports RI_Integer_Test_Payload
begin

text \<open>Generic indexed parallel composition. Indices, not process equality,
  control multiplicity. In particular, equal output processes at two
  distinct indices remain two parallel components.\<close>
fun ri_test_list :: "('idx \<Rightarrow> 'd::fs ri_proc) \<Rightarrow> 'idx list \<Rightarrow> 'd ri_proc" where
  "ri_test_list F [] = RIPZero"
| "ri_test_list F (r # rs) = RIPPar (F r) (ri_test_list F rs)"

lemma ri_test_output_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "\<forall>r\<in>B. ri_proc_wf G T (F r)" and mem: "r \<in> B"
  shows "ri_proc_wf G T (F r)"
  by (rule bspec[OF pay mem])

lemma ri_test_list_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "\<forall>r\<in>B. ri_proc_wf G T (F r)" and sub: "set rs \<subseteq> B"
  shows "ri_proc_wf G T (ri_test_list F rs)"
  using sub
proof (induction rs)
  case Nil
  show ?case unfolding ri_test_list.simps by (rule ri_proc_wf.WFZero[OF fg ft])
next
  case (Cons r rs)
  have mem: "r \<in> B" using Cons.prems by simp
  have tail: "set rs \<subseteq> B" using Cons.prems by simp
  have w: "ri_proc_wf G T (F r)" by (rule bspec[OF pay mem])
  show ?case unfolding ri_test_list.simps
    by (rule ri_proc_wf.WFPar[OF fg ft w Cons.IH[OF tail]])
qed

lemma ri_test_list_pull:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "(\<forall>r\<in>B. ri_proc_wf G T (F r))"
    and sub: "set (xs @ r # ys) \<subseteq> B"
  shows "ri_sc G T (ri_test_list F (xs @ r # ys))
    (RIPPar (F r) (ri_test_list F (xs @ ys)))"
  using sub
proof (induction xs)
  case Nil
  have sub0: "set (r # ys) \<subseteq> B" using Nil.prems by simp
  have wf: "ri_proc_wf G T (ri_test_list F (r # ys))"
    by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay sub0])
  show ?case using ri_sc.SCRef[OF wf] by (simp only: append_Nil ri_test_list.simps)
next
  case (Cons a xs)
  have ar: "a \<in> B" using Cons.prems by simp
  have rr: "r \<in> B" using Cons.prems by simp
  have tail: "set (xs @ r # ys) \<subseteq> B" using Cons.prems by simp
  have rest: "set (xs @ ys) \<subseteq> B" using Cons.prems by auto
  let ?A = "F a"
  let ?R = "F r"
  let ?S = "ri_test_list F (xs @ ys)"
  have a: "ri_proc_wf G T ?A" by (rule ri_test_output_wf[where F=F and B=B, OF fg ft pay ar])
  have r: "ri_proc_wf G T ?R" by (rule ri_test_output_wf[where F=F and B=B, OF fg ft pay rr])
  have s: "ri_proc_wf G T ?S" by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay rest])
  have inner: "ri_sc G T (ri_test_list F (xs @ r # ys)) (RIPPar ?R ?S)"
    by (rule Cons.IH[OF tail])
  have l: "ri_sc G T (RIPPar ?A (ri_test_list F (xs @ r # ys))) (RIPPar ?A (RIPPar ?R ?S))"
    by (rule ri_sc_par_right[OF a inner])
  have m: "ri_sc G T (RIPPar ?A (RIPPar ?R ?S)) (RIPPar ?R (RIPPar ?A ?S))"
    by (rule ri_sc_par_swap_heads[OF a r s])
  have out: "ri_sc G T (RIPPar ?A (ri_test_list F (xs @ r # ys))) (RIPPar ?R (RIPPar ?A ?S))"
    by (rule ri_sc.SCTrans[OF l m])
  show ?case using out by (simp only: append_Cons ri_test_list.simps)
qed

text \<open>Induct on the first list, retaining arbitrary second list.
  Distinctness is essential for removing exactly one selected index.\<close>
lemma ri_test_list_order:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "(\<forall>r\<in>B. ri_proc_wf G T (F r))"
    and d: "distinct rs" and d': "distinct ss"
    and eq: "set rs = set ss" and sub: "set rs \<subseteq> B"
  shows "ri_sc G T (ri_test_list F rs) (ri_test_list F ss)"
  using d d' eq sub
proof (induction rs arbitrary: ss)
  case Nil
  have eq0: "ss = []" using Nil.prems(3) by simp
  have z: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero[OF fg ft])
  show ?case unfolding eq0 ri_test_list.simps by (rule ri_sc.SCRef[OF z])
next
  case (Cons r rs)
  have mem0: "r \<in> set (r # rs)" by simp
  have mem: "r \<in> set ss" by (rule mem0[unfolded Cons.prems(3)])
  obtain xs ys where shape: "ss = xs @ r # ys" using split_list[OF mem] by (elim exE)
  have nr: "r \<notin> set rs" and dr: "distinct rs" using Cons.prems(1) by simp_all
  have ds: "distinct (xs @ ys)" and ns: "r \<notin> set (xs @ ys)"
    using Cons.prems(2) unfolding shape by (auto simp: distinct_append)
  have sets: "set rs = set (xs @ ys)"
    using Cons.prems(3) nr ns unfolding shape by auto
  have subr: "set rs \<subseteq> B" using Cons.prems(4) by simp
  have rr: "r \<in> B" using Cons.prems(4) by simp
  have subs0: "set ss \<subseteq> B"
    by (rule Cons.prems(4)[unfolded Cons.prems(3)])
  have subs: "set (xs @ r # ys) \<subseteq> B"
    by (rule subs0[unfolded shape])
  have rec: "ri_sc G T (ri_test_list F rs) (ri_test_list F (xs @ ys))"
    by (rule Cons.IH[OF dr ds sets subr])
  let ?R = "F r"
  have r: "ri_proc_wf G T ?R" by (rule ri_test_output_wf[where F=F and B=B, OF fg ft pay rr])
  have l: "ri_sc G T (RIPPar ?R (ri_test_list F rs)) (RIPPar ?R (ri_test_list F (xs @ ys)))"
    by (rule ri_sc_par_right[OF r rec])
  have pull: "ri_sc G T (ri_test_list F (xs @ r # ys)) (RIPPar ?R (ri_test_list F (xs @ ys)))"
    by (rule ri_test_list_pull[where F=F and B=B, OF fg ft pay subs])
  have out: "ri_sc G T (RIPPar ?R (ri_test_list F rs)) (ri_test_list F (xs @ r # ys))"
    by (rule ri_sc.SCTrans[OF l ri_sc.SCSym[OF pull]])
  show ?case unfolding shape ri_test_list.simps by (rule out)
qed


lemma ri_test_list_append:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "\<forall>r\<in>B. ri_proc_wf G T (F r)"
    and sub: "set (xs @ ys) \<subseteq> B"
  shows "ri_sc G T (ri_test_list F (xs @ ys))
    (RIPPar (ri_test_list F xs) (ri_test_list F ys))"
  using sub
proof (induction xs)
  case Nil
  have sub: "set ys \<subseteq> B" using Nil.prems by simp
  have w: "ri_proc_wf G T (ri_test_list F ys)"
    by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay sub])
  have z: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero[OF fg ft])
  have unit: "ri_sc G T (ri_test_list F ys) (RIPPar (ri_test_list F ys) RIPZero)"
    by (rule ri_sc.SCSym, rule ri_sc_par_unit[OF w])
  have comm: "ri_sc G T (RIPPar (ri_test_list F ys) RIPZero) (RIPPar RIPZero (ri_test_list F ys))"
    by (rule ri_sc_par_comm_wf[OF w z])
  show ?case unfolding append_Nil ri_test_list.simps by (rule ri_sc.SCTrans[OF unit comm])
next
  case (Cons r xs)
  have mem: "r \<in> B" using Cons.prems by simp
  have tail: "set (xs @ ys) \<subseteq> B" using Cons.prems by simp
  have sx: "set xs \<subseteq> B" using tail by auto
  have sy: "set ys \<subseteq> B" using tail by auto
  have w: "ri_proc_wf G T (F r)" by (rule bspec[OF pay mem])
  have x: "ri_proc_wf G T (ri_test_list F xs)" by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay sx])
  have y: "ri_proc_wf G T (ri_test_list F ys)" by (rule ri_test_list_wf[where F=F and B=B, OF fg ft pay sy])
  have l: "ri_sc G T (RIPPar (F r) (ri_test_list F (xs @ ys)))
    (RIPPar (F r) (RIPPar (ri_test_list F xs) (ri_test_list F ys)))"
    by (rule ri_sc_par_right[OF w Cons.IH[OF tail]])
  have m: "ri_sc G T (RIPPar (F r) (RIPPar (ri_test_list F xs) (ri_test_list F ys)))
    (RIPPar (RIPPar (F r) (ri_test_list F xs)) (ri_test_list F ys))"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF w x y])
  show ?case unfolding append_Cons ri_test_list.simps by (rule ri_sc.SCTrans[OF l m])
qed

lemma ri_selected_provider_list:
  assumes inc: "\<forall>r\<in>set rs. subj (i r) = ri_rho e r"
  shows "ri_test_list (\<lambda>idx. RIPVOut (subj idx) (RI_C (of_int (z idx)))) (map i rs) =
    ri_provider_list e (\<lambda>r. RI_C (of_int (z (i r)))) rs"
  using inc by (induction rs) (simp_all add: ri_test_list.simps ri_provider_list.simps)

text \<open>The original enumeration is rearranged into selected indices and
  the exact complement. Distinctness is not inferred from output equality.\<close>
lemma ri_test_partition:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and pay: "\<forall>r\<in>B. ri_proc_wf G T (F r)"
    and en: "distinct os" "set os = B"
    and sel: "distinct xs" "set xs \<subseteq> B"
    and rem: "ys = filter (\<lambda>idx. idx \<notin> set xs) os"
  shows "ri_sc G T (ri_test_list F os) (RIPPar (ri_test_list F xs) (ri_test_list F ys))"
    and "distinct ys" and "set ys = B - set xs"
proof -
  have dy: "distinct ys" unfolding rem using en(1) by simp
  have sy0: "set ys = set os - set xs"
    unfolding rem by auto
  have sy: "set ys = B - set xs"
    using sy0 by (simp only: en(2))
  have d: "distinct (xs @ ys)" using sel(1) dy sy by (auto simp: distinct_append)
  have s: "set (xs @ ys) = B" using sel(2) sy by auto
  have sb: "set os \<subseteq> B" unfolding en(2) by (rule subset_refl)
  have sb': "set (xs @ ys) \<subseteq> B" unfolding s by (rule subset_refl)
  have eq: "set os = set (xs @ ys)" unfolding en(2) s by (rule refl)
  have l: "ri_sc G T (ri_test_list F os) (ri_test_list F (xs @ ys))"
    by (rule ri_test_list_order[where F=F and B=B, OF fg ft pay en(1) d eq sb])
  have r: "ri_sc G T (ri_test_list F (xs @ ys)) (RIPPar (ri_test_list F xs) (ri_test_list F ys))"
    by (rule ri_test_list_append[where F=F and B=B, OF fg ft pay sb'])
  show "ri_sc G T (ri_test_list F os) (RIPPar (ri_test_list F xs) (ri_test_list F ys))"
    by (rule ri_sc.SCTrans[OF l r])
  show "distinct ys" by (fact dy)
  show "set ys = B - set xs" by (fact sy)
qed

end
