theory RI_Boundary_List_Cuts
  imports RI_Boundary_Demand_Semantics
begin

text \<open>Mask by resource identity, not by equality of the output terms.
The list skeleton is retained until the residual SC has been obtained.\<close>
definition ri_boundary_mask :: "('i \<Rightarrow> 'd::fs ri_proc) \<Rightarrow> 'i set \<Rightarrow> 'i \<Rightarrow> 'd ri_proc" where
  "ri_boundary_mask F J r = (if r \<in> J then RIPZero else F r)"

lemma ri_boundary_list_agree:
  fixes F B :: "'i \<Rightarrow> 'd::fs ri_proc"
  assumes eq: "\<forall>r\<in>set rs. F r = B r"
  shows "ri_test_list F rs = ri_test_list B rs"
  using eq by (induction rs) auto

lemma ri_boundary_mask_empty:
  "ri_boundary_mask F {} = F"
  unfolding ri_boundary_mask_def by (rule ext) simp

lemma ri_boundary_mask_list_wf:
  fixes F :: "'i \<Rightarrow> 'd::fs ri_proc"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (F r)"
  shows "ri_proc_wf G T (ri_test_list (ri_boundary_mask F J) rs)"
proof (rule ri_test_list_wf[where B="set rs", OF fg ft])
  show "\<forall>r\<in>set rs. ri_proc_wf G T (ri_boundary_mask F J r)"
  proof (rule ballI)
    fix r assume r: "r \<in> set rs"
    show "ri_proc_wf G T (ri_boundary_mask F J r)"
    proof (cases "r \<in> J")
      case True
      show ?thesis unfolding ri_boundary_mask_def by (simp only: True if_True, rule ri_proc_wf.WFZero[OF fg ft])
    next
      case False
      show ?thesis unfolding ri_boundary_mask_def by (simp only: False if_False, rule bspec[OF wf r])
    qed
  qed
  show "set rs \<subseteq> set rs" by (rule subset_refl)
qed

lemma ri_boundary_mask_cut:
  fixes subj :: "'i \<Rightarrow> ri_name" and val :: "'i \<Rightarrow> ri_value_expression"
    and G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (RIPVOut (subj r) (val r))"
    and di: "distinct rs" and i: "i < length rs" and no: "rs ! i \<notin> J"
  shows "ri_boundary_cut G T
    (ri_test_list (ri_boundary_mask (\<lambda>r. RIPVOut (subj r) (val r)) J) rs)
    (ri_provider_address i)
    (ri_test_list (ri_boundary_mask (\<lambda>r. RIPVOut (subj r) (val r)) (insert (rs ! i) J)) rs)"
  using wf di i no
proof (induction rs arbitrary: i)
  case Nil
  show ?case using Nil.prems(3) by simp
next
  case (Cons r rs)
  let ?F = "(\<lambda>r. RIPVOut (subj r) (val r)) :: 'i \<Rightarrow> 'd ri_proc"
  have w: "ri_proc_wf G T (?F r)" using Cons.prems(1) by simp
  have wt: "\<forall>s\<in>set rs. ri_proc_wf G T (?F s)" using Cons.prems(1) by simp
  have dt: "distinct rs" and nr: "r \<notin> set rs" using Cons.prems(2) by simp_all
  show ?case
  proof (cases i)
    case 0
    have nj: "r \<notin> J" using Cons.prems(4) by (simp add: 0)
    have tail: "ri_proc_wf G T (ri_test_list (ri_boundary_mask ?F J) rs)" by (rule ri_boundary_mask_list_wf[OF fg ft wt])
    have cut: "ri_boundary_cut G T (RIPPar (?F r) (ri_test_list (ri_boundary_mask ?F J) rs)) [RIBLeft]
      (RIPPar RIPZero (ri_test_list (ri_boundary_mask ?F J) rs))"
      by (rule ri_boundary_cut_left[OF ri_boundary_cut_root[OF w] tail])
    have agree: "\<forall>s\<in>set rs. ri_boundary_mask ?F (insert r J) s = ri_boundary_mask ?F J s"
      using nr unfolding ri_boundary_mask_def by auto
    have tl: "ri_test_list (ri_boundary_mask ?F (insert r J)) rs = ri_test_list (ri_boundary_mask ?F J) rs"
      by (rule ri_boundary_list_agree[OF agree])
    have hd: "ri_boundary_mask ?F J r = ?F r" unfolding ri_boundary_mask_def using nj by simp
    have zero: "ri_boundary_mask ?F (insert r J) r = RIPZero" unfolding ri_boundary_mask_def by simp
    show ?thesis unfolding 0 by (simp only: nth_Cons_0 ri_test_list.simps ri_provider_address.simps hd zero tl, rule cut)
  next
    case (Suc k)
    have k: "k < length rs" using Cons.prems(3) by (simp add: Suc)
    have nk: "rs ! k \<notin> J" using Cons.prems(4) by (simp add: Suc)
    have neq: "rs ! k \<noteq> r" using nth_mem[OF k] nr by auto
    have head: "ri_proc_wf G T (ri_boundary_mask ?F J r)"
      unfolding ri_boundary_mask_def by (cases "r \<in> J") (simp_all add: w ri_proc_wf.WFZero[OF fg ft])
    have sub: "ri_boundary_cut G T (ri_test_list (ri_boundary_mask ?F J) rs) (ri_provider_address k)
      (ri_test_list (ri_boundary_mask ?F (insert (rs ! k) J)) rs)"
      by (rule Cons.IH[OF wt dt k nk])
    have hd: "ri_boundary_mask ?F (insert (rs ! k) J) r = ri_boundary_mask ?F J r"
      unfolding ri_boundary_mask_def using neq by auto
    show ?thesis unfolding Suc
      by (simp only: nth_Cons_Suc ri_test_list.simps ri_provider_address.simps hd, rule ri_boundary_cut_right[OF sub head])
  qed
qed

lemma ri_boundary_mask_cuts:
  fixes subj :: "'i \<Rightarrow> ri_name" and val :: "'i \<Rightarrow> ri_value_expression"
    and G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (RIPVOut (subj r) (val r))"
    and di: "distinct rs" and bound: "\<forall>i\<in>set js. i < length rs"
    and dis: "distinct (map ((!) rs) js)" and no: "set (map ((!) rs) js) \<inter> J = {}"
  shows "ri_boundary_cuts G T
    (ri_test_list (ri_boundary_mask (\<lambda>r. RIPVOut (subj r) (val r)) J) rs)
    (map ri_provider_address js)
    (ri_test_list (ri_boundary_mask (\<lambda>r. RIPVOut (subj r) (val r)) (J \<union> set (map ((!) rs) js))) rs)"
  using bound dis no
proof (induction js arbitrary: J)
  case Nil
  show ?case by (simp only: list.map list.set Un_empty_right, rule ri_boundary_cuts.BCNil, rule ri_boundary_mask_list_wf[OF fg ft wf])
next
  case (Cons i js)
  let ?F = "(\<lambda>r. RIPVOut (subj r) (val r)) :: 'i \<Rightarrow> 'd ri_proc"
  have i: "i < length rs" using Cons.prems(1) by simp
  have no: "rs ! i \<notin> J" using Cons.prems(3) by simp
  have b: "\<forall>j\<in>set js. j < length rs" using Cons.prems(1) by simp
  have d: "distinct (map ((!) rs) js)" using Cons.prems(2) by simp
  have n: "set (map ((!) rs) js) \<inter> insert (rs ! i) J = {}" using Cons.prems(2,3) by auto
  have cut: "ri_boundary_cut G T (ri_test_list (ri_boundary_mask ?F J) rs) (ri_provider_address i)
    (ri_test_list (ri_boundary_mask ?F (insert (rs ! i) J)) rs)" by (rule ri_boundary_mask_cut[OF fg ft wf di i no])
  have tail: "ri_boundary_cuts G T (ri_test_list (ri_boundary_mask ?F (insert (rs ! i) J)) rs)
    (map ri_provider_address js) (ri_test_list (ri_boundary_mask ?F (insert (rs ! i) J \<union> set (map ((!) rs) js))) rs)"
    by (rule Cons.IH[OF b d n])
  have eq: "insert (rs ! i) J \<union> set (map ((!) rs) js) = J \<union> set (map ((!) rs) (i # js))" by auto
  have all_cuts: "ri_boundary_cuts G T (ri_test_list (ri_boundary_mask ?F J) rs)
    (ri_provider_address i # map ri_provider_address js)
    (ri_test_list (ri_boundary_mask ?F (J \<union> set (map ((!) rs) (i # js)))) rs)"
    by (rule ri_boundary_cuts.BCCons[OF cut tail[unfolded eq]])
  show ?case using all_cuts by (simp only: list.map)
qed

lemma ri_boundary_mask_filter:
  fixes F :: "'i \<Rightarrow> 'd::fs ri_proc"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf: "\<forall>r\<in>set rs. ri_proc_wf G T (F r)"
  shows "ri_sc G T (ri_test_list (ri_boundary_mask F J) rs) (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs))"
  using wf
proof (induction rs)
  case Nil
  show ?case by (simp only: ri_test_list.simps filter.simps, rule ri_sc.SCRef, rule ri_proc_wf.WFZero[OF fg ft])
next
  case (Cons r rs)
  have w: "ri_proc_wf G T (F r)" using Cons.prems by simp
  have wt: "\<forall>s\<in>set rs. ri_proc_wf G T (F s)" using Cons.prems by simp
  note tail = Cons.IH[OF wt]
  show ?case
  proof (cases "r \<in> J")
    case True
    have z: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero[OF fg ft])
    have v: "ri_proc_wf G T (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs))" by (rule ri_sc_target[OF tail])
    have a: "ri_sc G T (RIPPar RIPZero (ri_test_list (ri_boundary_mask F J) rs)) (RIPPar RIPZero (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs)))"
      by (rule ri_sc_par_right[OF z tail])
    have b: "ri_sc G T (RIPPar RIPZero (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs))) (ri_test_list F (filter (\<lambda>r. r \<notin> J) rs))"
      by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf[OF z v], rule ri_sc_par_unit[OF v])
    have hd: "ri_boundary_mask F J r = RIPZero" unfolding ri_boundary_mask_def using True by simp
    have f: "filter (\<lambda>r. r \<notin> J) (r # rs) = filter (\<lambda>r. r \<notin> J) rs" using True by simp
    show ?thesis by (simp only: ri_test_list.simps f hd, rule ri_sc.SCTrans[OF a b])
  next
    case False
    have hd: "ri_boundary_mask F J r = F r" unfolding ri_boundary_mask_def using False by simp
    have f: "filter (\<lambda>r. r \<notin> J) (r # rs) = r # filter (\<lambda>r. r \<notin> J) rs" using False by simp
    show ?thesis by (simp only: ri_test_list.simps f hd, rule ri_sc_par_right[OF w tail])
  qed
qed

end
