theory RI_RW6_D5_Chain
  imports "RI_RW6_D5_Local.RI_RW6_D5_Local"
begin

text \<open>Conditional assembly only: local RW6 derivations are hypotheses.
  The index type is independent of the input and dimension types.\<close>

lemma rw5_index_chain_cong:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and P Q :: "'i \<Rightarrow> ri_input" and i :: 'i and idxs :: "'i list"
    and b :: bool
  assumes ty: "ri_input_dim G (rw4_chain b (P i) (map P idxs)) D"
    and eqs: "\<forall>z\<in>set (i#idxs). \<exists>A. rw6_eq G (P z) (Q z) A"
  shows "rw6_eq G (rw4_chain b (P i) (map P idxs))
      (rw4_chain b (Q i) (map Q idxs)) D"
  using ty eqs
proof (induction idxs arbitrary: i D)
  case Nil
  have mem: "i \<in> set [i]" by simp
  from bspec[OF Nil.prems(2) mem] obtain A where step: "rw6_eq G (P i) (Q i) A"
    by (elim exE) (rule that; assumption)
  have ta: "ri_input_dim G (P i) A" by (rule conjunct1[OF rw6_eq_typed[OF step]])
  have td: "ri_input_dim G (P i) D" by (fact Nil.prems(1)[unfolded list.map rw4_chain.simps])
  have dim: "A=D" by (rule ri_input_dim_unique[OF ta td])
  show ?case unfolding list.map rw4_chain.simps by (fact step[unfolded dim])
next
  case (Cons j js)
  let ?L = "rw4_chain b (P j) (map P js)"
  let ?R = "rw4_chain b (Q j) (map Q js)"
  have root: "ri_input_dim G (rw4_op b (P i) ?L) D"
    by (fact Cons.prems(1)[unfolded list.map rw4_chain.simps(2)])
  have children: "\<exists>A B. ri_input_dim G (P i) A \<and> ri_input_dim G ?L B"
    by (rule rw4_op_children[OF root])
  from children obtain A B where head_ty: "ri_input_dim G (P i) A"
    and tail_ty: "ri_input_dim G ?L B"
    by (elim exE conjE) (rule that; assumption)
  have mem: "i \<in> set (i#j#js)" by simp
  from bspec[OF Cons.prems(2) mem] obtain C where head_eq: "rw6_eq G (P i) (Q i) C"
    by (elim exE) (rule that; assumption)
  have tail_eqs: "\<forall>z\<in>set (j#js). \<exists>E. rw6_eq G (P z) (Q z) E"
  proof (rule ballI)
    fix z assume z: "z \<in> set (j#js)"
    have hit: "z \<in> set (i#j#js)" using z by simp
    show "\<exists>E. rw6_eq G (P z) (Q z) E" by (rule bspec[OF Cons.prems(2) hit])
  qed
  have tail_eq: "rw6_eq G ?L ?R B"
  proof (rule Cons.IH[where i=j and D=B])
    show "ri_input_dim G ?L B" by (fact tail_ty)
    show "\<forall>z\<in>set (j#js). \<exists>E. rw6_eq G (P z) (Q z) E" by (fact tail_eqs)
  qed
  have step: "rw6_eq G (rw4_op b (P i) ?L) (rw4_op b (Q i) ?R) D"
    by (rule rw4_op_cong[OF head_eq tail_eq root])
  show ?case unfolding list.map rw4_chain.simps(2) by (fact step)
qed

lemma rw5_index_list_cong:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and P Q :: "'i \<Rightarrow> ri_input" and xs :: "'i list" and b :: bool
  assumes ne: "xs \<noteq> []"
    and ty: "ri_input_dim G (rw4_list_input b (map P xs)) D"
    and eqs: "\<forall>z\<in>set xs. \<exists>A. rw6_eq G (P z) (Q z) A"
  shows "rw6_eq G (rw4_list_input b (map P xs)) (rw4_list_input b (map Q xs)) D"
proof -
  obtain i idxs where ord: "xs=i#idxs" using ne by (cases xs) auto
  have l: "rw4_list_input b (map P xs) = rw4_chain b (P i) (map P idxs)"
    unfolding ord by simp
  have r: "rw4_list_input b (map Q xs) = rw4_chain b (Q i) (map Q idxs)"
    unfolding ord by simp
  show ?thesis unfolding l r
  proof (rule rw5_index_chain_cong[where G=G and D=D and b=b and P=P and Q=Q and i=i and idxs=idxs])
    show "ri_input_dim G (rw4_chain b (P i) (map P idxs)) D" by (fact ty[unfolded l])
    show "\<forall>z\<in>set (i#idxs). \<exists>A. rw6_eq G (P z) (Q z) A" by (fact eqs[unfolded ord])
  qed
qed

text \<open>Only the distinct index list is turned into a set. Input values,
  including identical inputs at distinct paths, need not be distinct.\<close>

lemma rw5_index_sign_product:
  fixes xs :: "'i list" and eps :: "'i \<Rightarrow> int"
  assumes dist: "distinct xs"
    and unit: "\<forall>z\<in>set xs. eps z=1 \<or> eps z= -1"
    and even: "(\<Prod>z\<in>set xs. eps z)=1"
  shows "prod_list (map (\<lambda>z. if eps z= -1 then (-1::int) else 1) xs)=1"
proof -
  have mapped: "map (\<lambda>z. if eps z= -1 then (-1::int) else 1) xs = map eps xs"
  proof (rule map_cong[OF refl])
    fix z assume z: "z \<in> set xs"
    from bspec[OF unit z] show "(if eps z= -1 then (-1::int) else 1)=eps z"
      by (elim disjE) simp_all
  qed
  have prod: "prod_list (map eps xs) = (\<Prod>z\<in>set xs. eps z)"
    by (rule rw4_prod_list_set[where f=eps and xs=xs, OF dist])
  show ?thesis unfolding mapped prod by (fact even)
qed

lemma rw5_index_list_even_signs:
  fixes G :: "'g::ab_group_add ri_nctx" and D :: "'g ri_dim"
    and Q :: "'i \<Rightarrow> ri_input" and xs :: "'i list" and eps :: "'i \<Rightarrow> int"
  assumes ne: "xs \<noteq> []" and dist: "distinct xs"
    and unit: "\<forall>z\<in>set xs. eps z=1 \<or> eps z= -1"
    and even: "(\<Prod>z\<in>set xs. eps z)=1"
    and ty: "ri_input_dim G (rw4_list_input False (map Q xs)) D"
  shows "rw6_eq G (rw4_list_input False (map (\<lambda>z. rw4_sign (eps z= -1) (Q z)) xs))
       (rw4_list_input False (map Q xs)) D"
proof -
  obtain i idxs where ord: "xs=i#idxs" using ne by (cases xs) auto
  let ?c = "\<lambda>z. eps z= -1"
  let ?S = "\<lambda>z. rw4_sign (?c z) (Q z)"
  let ?pairs = "map (\<lambda>z. (?c z,Q z)) idxs"
  have snds: "map snd ?pairs = map Q idxs"
    by (simp only: map_map comp_def snd_conv)
  have fsts: "map fst ?pairs = map ?c idxs"
    by (simp only: map_map comp_def fst_conv)
  have signed: "map (\<lambda>(c,y). rw4_sign c y) ?pairs = map ?S idxs"
    by (simp only: map_map comp_def case_prod_conv)
  have left: "rw4_list_input False (map ?S xs) = rw4_chain False (?S i) (map ?S idxs)"
    unfolding ord by simp
  have right: "rw4_list_input False (map Q xs) = rw4_chain False (Q i) (map Q idxs)"
    unfolding ord by simp
  have t: "ri_input_dim G (rw4_chain False (Q i) (map snd ?pairs)) D"
    unfolding snds by (fact ty[unfolded right])
  have ep: "prod_list (map (\<lambda>z. if eps z= -1 then (-1::int) else 1) xs)=1"
    by (rule rw5_index_sign_product[where xs=xs and eps=eps, OF dist unit even])
  have list_eq: "map (\<lambda>c. if c then (-1::int) else 1) (?c i # map fst ?pairs) =
      map (\<lambda>z. if eps z= -1 then (-1::int) else 1) xs"
    unfolding ord fsts by (simp only: list.map map_map comp_def)
  have ep': "prod_list (map (\<lambda>c. if c then (-1::int) else 1) (?c i # map fst ?pairs))=1"
    unfolding list_eq by (fact ep)
  have step: "rw6_eq G (rw4_chain False (rw4_sign (?c i) (Q i)) (map (\<lambda>(c,y). rw4_sign c y) ?pairs))
       (rw4_chain False (Q i) (map snd ?pairs)) D"
  proof (rule rw4_chain_even_signs[where G=G and D=D and x="Q i" and a="?c i" and xs="?pairs"])
    show "ri_input_dim G (rw4_chain False (Q i) (map snd ?pairs)) D" by (fact t)
    show "prod_list (map (\<lambda>c. if c then (-1::int) else 1) (?c i # map fst ?pairs))=1" by (fact ep')
  qed
  show ?thesis unfolding left right by (fact step[unfolded signed snds])
qed

end
