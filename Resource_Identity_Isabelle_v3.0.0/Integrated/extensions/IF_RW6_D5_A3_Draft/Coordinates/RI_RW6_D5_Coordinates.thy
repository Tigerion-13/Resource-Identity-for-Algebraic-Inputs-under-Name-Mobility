theory RI_RW6_D5_Coordinates
  imports "RI_RW6_D5_Root.RI_RW6_D5_Root"
begin

text \<open>Use the distinct path-tagged source factors as indices. Both families
  are expressed in the target parent's role coordinates, not in name space.\<close>

abbreviation rw5_factor_poly :: "(bool list \<Rightarrow> 'a) \<Rightarrow> (bool list \<times> ri_input) \<Rightarrow> ('a,int) ri_expr" where
  "rw5_factor_poly g \<equiv> (\<lambda>(p,t). ri_reindex (g \<circ> (\<lambda>r. p@r)) (ri_occ_expr t))"

lemma rw5_factor_vars:
  "ri_expr_vars (rw5_factor_poly g z) = g ` rw5_block z"
  by (cases z) (simp add: ri_reindex_vars ri_occ_vars image_image comp_def)

lemma rw5_factor_block_subset:
  assumes z: "z \<in> set (rw4_flat b e)"
  shows "rw5_block z \<subseteq> ri_roles e"
proof -
  have hit: "rw5_block z \<in> rw5_block ` set (rw4_flat b e)" by (rule imageI[OF z])
  show ?thesis by (rule rw5_block_subset[OF hit[unfolded rw4_blocks_as_image[symmetric]]])
qed

lemma rw5_factor_linear:
  assumes z: "z \<in> set (rw4_flat b e)" and inj: "inj_on g (ri_roles e)"
  shows "rw3_linear (rw5_factor_poly g z)"
proof -
  obtain p t where pt: "z=(p,t)"
    by (rule that[of "fst z" "snd z"]) (cases z, simp)
  have mem: "(p,t) \<in> set (rw4_flat b e)" by (fact z[unfolded pt])
  have inj0: "inj_on (g \<circ> (\<lambda>r. p@r)) (ri_roles t)"
  proof (rule inj_onI)
    fix r s assume r: "r \<in> ri_roles t" and s: "s \<in> ri_roles t"
      and eq: "(g \<circ> (\<lambda>r. p@r)) r = (g \<circ> (\<lambda>r. p@r)) s"
    have pr: "p@r \<in> ri_roles e" by (rule conjunct1[OF rw4_flat_incidence[OF mem r]])
    have ps: "p@s \<in> ri_roles e" by (rule conjunct1[OF rw4_flat_incidence[OF mem s]])
    have same: "p@r=p@s" by (rule inj_onD[OF inj eq[unfolded comp_apply] pr ps])
    show "r=s" using same by simp
  qed
  show ?thesis unfolding pt case_prod_conv
  proof (rule rw3_linear_reindex)
    show "rw3_linear (ri_occ_expr t)" by (rule rw3_occ_linear)
    show "inj_on (g \<circ> (\<lambda>r. p@r)) (ri_expr_vars (ri_occ_expr t))"
      unfolding ri_occ_vars by (fact inj0)
  qed
qed

lemma rw5_factor_blocks_disjoint:
  assumes x: "x \<in> set (rw4_flat b e)" and y: "y \<in> set (rw4_flat b e)"
    and ne: "x\<noteq>y"
  shows "rw5_block x \<inter> rw5_block y = {}"
proof -
  obtain p t where pt: "x=(p,t)"
    by (rule that[of "fst x" "snd x"]) (cases x, simp)
  obtain q u where qu: "y=(q,u)"
    by (rule that[of "fst y" "snd y"]) (cases y, simp)
  have paths: "distinct (map fst (rw4_flat b e))" by (rule rw4_flat_distinct_paths)
  have inj: "inj_on fst (set (rw4_flat b e))" using paths by (simp add: distinct_map)
  have pq: "p\<noteq>q"
  proof
    assume eq: "p=q"
    have same: "fst x=fst y" unfolding pt qu eq by simp
    show False by (rule notE[OF ne inj_onD[OF inj same x y]])
  qed
  show ?thesis unfolding pt qu case_prod_conv
    by (rule rw4_flat_disjoint[OF x[unfolded pt] y[unfolded qu] pq])
qed

lemma rw5_factor_separate:
  assumes x: "x \<in> set (rw4_flat b e)" and y: "y \<in> set (rw4_flat b e)"
    and ne: "x\<noteq>y" and inj: "inj_on g (ri_roles e)"
  shows "ri_expr_vars (rw5_factor_poly g x) \<inter> ri_expr_vars (rw5_factor_poly g y) = {}"
  unfolding rw5_factor_vars
proof (rule equals0I)
  fix a assume hit: "a \<in> g ` rw5_block x \<inter> g ` rw5_block y"
  from IntD1[OF hit] obtain r where r: "r \<in> rw5_block x" and ar: "a=g r"
    by (elim imageE) (rule that; assumption)
  from IntD2[OF hit] obtain s where s: "s \<in> rw5_block y" and a_s: "a=g s"
    by (elim imageE) (rule that; assumption)
  have re: "r \<in> ri_roles e" by (rule subsetD[OF rw5_factor_block_subset[OF x] r])
  have se: "s \<in> ri_roles e" by (rule subsetD[OF rw5_factor_block_subset[OF y] s])
  have same: "r=s" by (rule inj_onD[OF inj trans[OF ar[symmetric] a_s] re se])
  have both: "r \<in> rw5_block x \<inter> rw5_block y" by (rule IntI[OF r s[folded same]])
  show False using both rw5_factor_blocks_disjoint[OF x y ne] by simp
qed

abbreviation rw5_poly_chain where
  "rw5_poly_chain b p ps \<equiv> (if b then rw4_schain p ps else rw4_pchain p ps)"

lemma rw5_chain_vars:
  "ri_expr_vars (rw5_poly_chain b (P i) (map P idxs)) = \<Union>((\<lambda>j. ri_expr_vars (P j)) ` set (i#idxs))"
  by (cases b) (simp_all add: rw4_schain_vars rw4_pchain_vars image_image)

lemma rw5_chain_linear:
  assumes dist: "distinct (i#idxs)"
    and lin: "\<forall>x\<in>set (i#idxs). rw3_linear (P x)"
    and sep: "\<forall>x\<in>set (i#idxs). \<forall>y\<in>set (i#idxs). x\<noteq>y \<longrightarrow> ri_expr_vars (P x) \<inter> ri_expr_vars (P y) = {}"
  shows "rw3_linear (rw5_poly_chain b (P i) (map P idxs))"
  using dist lin sep
proof (induction idxs arbitrary: i)
  case Nil
  then show ?case by (cases b) simp_all
next
  case (Cons j js)
  have d: "distinct (j#js)" and fresh: "i \<notin> set (j#js)" using Cons.prems(1) by simp_all
  have ii: "i \<in> set (i#j#js)" by simp
  have incl: "x \<in> set (i#j#js)" if "x \<in> set (j#js)" for x using that by simp
  have l: "rw3_linear (P i)" by (rule bspec[OF Cons.prems(2) ii])
  have lt: "\<forall>x\<in>set (j#js). rw3_linear (P x)"
  proof (rule ballI)
    fix x assume x: "x \<in> set (j#js)"
    show "rw3_linear (P x)" by (rule bspec[OF Cons.prems(2) incl[OF x]])
  qed
  have st: "\<forall>x\<in>set (j#js). \<forall>y\<in>set (j#js). x\<noteq>y \<longrightarrow> ri_expr_vars (P x) \<inter> ri_expr_vars (P y) = {}"
  proof (intro ballI)
    fix x y assume x: "x \<in> set (j#js)" and y: "y \<in> set (j#js)"
    show "x\<noteq>y \<longrightarrow> ri_expr_vars (P x) \<inter> ri_expr_vars (P y) = {}"
      by (rule bspec[OF bspec[OF Cons.prems(3) incl[OF x]] incl[OF y]])
  qed
  have tail: "rw3_linear (rw5_poly_chain b (P j) (map P js))" by (rule Cons.IH[OF d lt st])
  have dis: "ri_expr_vars (P i) \<inter> ri_expr_vars (rw5_poly_chain b (P j) (map P js)) = {}"
  proof (rule equals0I)
    fix r assume r: "r \<in> ri_expr_vars (P i) \<inter> ri_expr_vars (rw5_poly_chain b (P j) (map P js))"
    have cv: "ri_expr_vars (rw5_poly_chain b (P j) (map P js)) = \<Union>((\<lambda>x. ri_expr_vars (P x)) ` set (j#js))"
      by (rule rw5_chain_vars[where P=P and b=b and i=j and idxs=js])
    have rt: "r \<in> \<Union>((\<lambda>x. ri_expr_vars (P x)) ` set (j#js))"
      by (fact IntD2[OF r, unfolded cv])
    from rt obtain A where A: "A \<in> (\<lambda>x. ri_expr_vars (P x)) ` set (j#js)" and ra: "r \<in> A"
      by (elim UnionE) (rule that; assumption)
    from A obtain y where y: "y \<in> set (j#js)" and ay: "A=ri_expr_vars (P y)"
      by (elim imageE) (rule that; assumption)
    have neq: "i\<noteq>y"
    proof
      assume eq: "i=y"
      show False by (rule notE[OF fresh y[folded eq]])
    qed
    have yy: "y \<in> set (i#j#js)" by (rule incl[OF y])
    have h: "i\<noteq>y \<longrightarrow> ri_expr_vars (P i) \<inter> ri_expr_vars (P y) = {}"
      by (rule bspec[OF bspec[OF Cons.prems(3) ii] yy])
    have iy: "ri_expr_vars (P i) \<inter> ri_expr_vars (P y) = {}" by (rule mp[OF h neq])
    have both: "r \<in> ri_expr_vars (P i) \<inter> ri_expr_vars (P y)"
      by (rule IntI[OF IntD1[OF r] ra[unfolded ay]])
    show False using both iy by simp
  qed
  show ?case using l tail dis by (cases b) simp_all
qed

end
