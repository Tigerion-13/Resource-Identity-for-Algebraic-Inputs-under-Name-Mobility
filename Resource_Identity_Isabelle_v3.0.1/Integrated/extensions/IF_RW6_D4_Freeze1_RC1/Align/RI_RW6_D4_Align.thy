theory RI_RW6_D4_Align
  imports "RI_RW6_D4_Flatten.RI_RW6_D4_Flatten"
begin

abbreviation rw4_partition where
  "rw4_partition b p \<equiv> (if b then rw3_sum_partition p else rw3_prod_partition p)"

definition rw4_blocks where
  "rw4_blocks b e = {(\<lambda>r. p@r) ` ri_roles t |p t. (p,t) \<in> set (rw4_flat b e)}"

lemma rw4_partition_reindex:
  "rw4_partition b (ri_reindex g p) = image g ` rw4_partition b p"
  by (induction p) (auto simp: ri_reindex_vars)

(* Work with an image of the finite factor carrier, rather than asking the
   classical reasoner to synthesise a pair of witnesses in a nested Collect. *)
lemma rw4_blocks_as_image:
  "rw4_blocks b e =
    (\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t) ` set (rw4_flat b e)"
proof (rule set_eqI, rule iffI)
  fix B
  assume hit: "B \<in> rw4_blocks b e"
  from hit obtain p t where eq: "B = (\<lambda>r. p@r) ` ri_roles t"
    and pt: "(p,t) \<in> set (rw4_flat b e)"
    unfolding rw4_blocks_def by (elim CollectE exE conjE) (rule that; assumption)
  have img: "(\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t) (p,t) \<in>
      (\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t) ` set (rw4_flat b e)"
    by (rule imageI[OF pt])
  show "B \<in> (\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t) ` set (rw4_flat b e)"
    unfolding eq by (fact img[unfolded case_prod_conv])
next
  fix B
  assume hit: "B \<in> (\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t) ` set (rw4_flat b e)"
  from hit obtain z where z: "z \<in> set (rw4_flat b e)"
    and bz: "B = (\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t) z"
    by (elim imageE) (rule that; assumption)
  obtain p t where zpt: "z=(p,t)"
    by (rule that[of "fst z" "snd z"]) (cases z, simp)
  have pt: "(p,t) \<in> set (rw4_flat b e)" by (fact z[unfolded zpt])
  have eq: "B = (\<lambda>r. p@r) ` ri_roles t" by (fact bz[unfolded zpt case_prod_conv])
  show "B \<in> rw4_blocks b e" unfolding rw4_blocks_def
    by (rule CollectI, rule exI[where x=p], rule exI[where x=t], rule conjI[OF eq pt])
qed

lemma rw4_block_image_prefix:
  fixes X :: "(bool list \<times> ri_input) set"
  shows "(\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t) ` ((\<lambda>(p,t). (c#p,t)) ` X) =
    image (Cons c) ` ((\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t) ` X)"
proof -
  let ?F = "\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t"
  let ?P = "\<lambda>(p,t::ri_input). (c#p,t)"
  have comp: "?F \<circ> ?P = image (Cons c) \<circ> ?F"
  proof (rule ext)
    fix z :: "bool list \<times> ri_input"
    obtain p t where zpt: "z=(p,t)"
      by (rule that[of "fst z" "snd z"]) (cases z, simp)
    show "(?F \<circ> ?P) z = (image (Cons c) \<circ> ?F) z"
      unfolding zpt by (simp add: image_image comp_def)
  qed
  show ?thesis
    unfolding image_image
  proof (rule image_cong)
    show "X=X" by (rule refl)
    fix z :: "bool list \<times> ri_input"
    assume "z \<in> X"
    have same: "(?F \<circ> ?P) z = (image (Cons c) \<circ> ?F) z"
      by (rule fun_cong[OF comp])
    show "?F (?P z) = image (Cons c) (?F z)"
      by (fact same[unfolded comp_apply])
  qed
qed

lemma rw4_blocks_leaf: "rw4_blocks b (RILeaf a) = {ri_roles (RILeaf a)}"
  by (simp add: rw4_blocks_as_image)

lemma rw4_blocks_neg: "rw4_blocks b (RINeg e) = {ri_roles (RINeg e)}"
  by (simp add: rw4_blocks_as_image)

lemma rw4_blocks_add:
  "rw4_blocks b (RIAdd e f) = (if b then
     image (Cons False) ` rw4_blocks b e \<union> image (Cons True) ` rw4_blocks b f
     else {ri_roles (RIAdd e f)})"
proof (cases b)
  case True
  show ?thesis
    by (simp only: rw4_blocks_as_image rw4_flat_simps True if_True
        set_append set_map image_Un rw4_block_image_prefix)
next
  case False
  show ?thesis by (simp add: rw4_blocks_as_image False)
qed

lemma rw4_blocks_mul:
  "rw4_blocks b (RIMul e f) = (if b then {ri_roles (RIMul e f)} else
     image (Cons False) ` rw4_blocks b e \<union> image (Cons True) ` rw4_blocks b f)"
proof (cases b)
  case True
  show ?thesis by (simp add: rw4_blocks_as_image True)
next
  case False
  show ?thesis
    by (simp only: rw4_blocks_as_image rw4_flat_simps False if_False
        set_append set_map image_Un rw4_block_image_prefix)
qed

lemma rw4_flat_partition:
  assumes "rw3_nnf e"
  shows "rw4_partition b (ri_occ_expr e) = rw4_blocks b e"
proof -
  have sum_reindex: "rw3_sum_partition (ri_reindex g p) = image g ` rw3_sum_partition p"
    for g :: "bool list \<Rightarrow> bool list" and p :: "(bool list,int) ri_expr"
    using rw4_partition_reindex[where b=True and g=g and p=p] by simp
  have prod_reindex: "rw3_prod_partition (ri_reindex g p) = image g ` rw3_prod_partition p"
    for g :: "bool list \<Rightarrow> bool list" and p :: "(bool list,int) ri_expr"
    using rw4_partition_reindex[where b=False and g=g and p=p] by simp
  have sums: "rw3_sum_partition (ri_occ_expr e) = rw4_blocks True e"
    using assms
  proof (induction rule: rw3_nnf.induct)
    case (Leaf a)
    have roles: "ri_roles (RILeaf a) = {[]}"
      by (fact ri_occ_vars[of "RILeaf a", symmetric, unfolded ri_occ_Leaf ri_expr_vars.simps])
    show ?case by (simp only: rw4_blocks_leaf roles ri_occ_Leaf rw3_sum_partition.simps)
  next
    case (NegLeaf a)
    have roles: "ri_roles (RINeg (RILeaf a)) = {[]}"
      by (fact ri_occ_vars[of "RINeg (RILeaf a)", symmetric,
          unfolded ri_occ_Neg ri_occ_Leaf ri_expr_vars.simps])
    show ?case by (simp only: rw4_blocks_neg roles ri_occ_Neg ri_occ_Leaf rw3_sum_partition.simps)
  next
    case (Add e f)
    have l: "rw3_sum_partition (ri_reindex (Cons False) (ri_occ_expr e)) =
        image (Cons False) ` rw4_blocks True e"
      by (simp only: sum_reindex Add.IH(1))
    have r: "rw3_sum_partition (ri_reindex (Cons True) (ri_occ_expr f)) =
        image (Cons True) ` rw4_blocks True f"
      by (simp only: sum_reindex Add.IH(2))
    show ?case by (simp only: ri_occ_Add rw3_sum_partition.simps rw4_blocks_add if_True l r)
  next
    case (Mul e f)
    have roles: "ri_expr_vars (ri_occ_expr (RIMul e f)) = ri_roles (RIMul e f)"
      by (rule ri_occ_vars)
    show ?case using roles
      by (simp only: ri_occ_Mul rw3_sum_partition.simps rw4_blocks_mul if_True)
  qed
  have prods: "rw3_prod_partition (ri_occ_expr e) = rw4_blocks False e"
    using assms
  proof (induction rule: rw3_nnf.induct)
    case (Leaf a)
    have roles: "ri_roles (RILeaf a) = {[]}"
      by (fact ri_occ_vars[of "RILeaf a", symmetric, unfolded ri_occ_Leaf ri_expr_vars.simps])
    show ?case by (simp only: rw4_blocks_leaf roles ri_occ_Leaf rw3_prod_partition.simps)
  next
    case (NegLeaf a)
    have roles: "ri_roles (RINeg (RILeaf a)) = {[]}"
      by (fact ri_occ_vars[of "RINeg (RILeaf a)", symmetric,
          unfolded ri_occ_Neg ri_occ_Leaf ri_expr_vars.simps])
    show ?case by (simp only: rw4_blocks_neg roles ri_occ_Neg ri_occ_Leaf rw3_prod_partition.simps)
  next
    case (Add e f)
    have roles: "ri_expr_vars (ri_occ_expr (RIAdd e f)) = ri_roles (RIAdd e f)"
      by (rule ri_occ_vars)
    show ?case using roles
      by (simp only: ri_occ_Add rw3_prod_partition.simps rw4_blocks_add if_False)
  next
    case (Mul e f)
    have l: "rw3_prod_partition (ri_reindex (Cons False) (ri_occ_expr e)) =
        image (Cons False) ` rw4_blocks False e"
      by (simp only: prod_reindex Mul.IH(1))
    have r: "rw3_prod_partition (ri_reindex (Cons True) (ri_occ_expr f)) =
        image (Cons True) ` rw4_blocks False f"
      by (simp only: prod_reindex Mul.IH(2))
    show ?case by (simp only: ri_occ_Mul rw3_prod_partition.simps rw4_blocks_mul if_False l r)
  qed
  show ?thesis using sums prods by (cases b) simp_all
qed

lemma rw4_aligned_blocks:
  assumes e: "rw3_nnf e" and f: "rw3_nnf f"
    and inj: "inj_on h (ri_roles e)"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
  shows "image h ` rw4_blocks b e = rw4_blocks b f"
proof -
  have il: "inj_on h (ri_expr_vars (ri_occ_expr e))" unfolding ri_occ_vars by (fact inj)
  have lin: "rw3_linear (ri_reindex h (ri_occ_expr e))"
    by (rule rw3_linear_reindex[OF rw3_occ_linear il])
  note rigid = rw3_rigidity_partitions[OF lin rw3_occ_linear eq]
  have part: "rw4_partition b (ri_reindex h (ri_occ_expr e)) = rw4_partition b (ri_occ_expr f)"
    using conjunct1[OF rigid] conjunct2[OF rigid] by (cases b) simp_all
  have reidx: "rw4_partition b (ri_reindex h (ri_occ_expr e)) =
      image h ` rw4_partition b (ri_occ_expr e)"
    by (rule rw4_partition_reindex)
  have left0: "rw4_partition b (ri_occ_expr e) = rw4_blocks b e"
    by (rule rw4_flat_partition[OF e])
  have left: "rw4_partition b (ri_reindex h (ri_occ_expr e)) = image h ` rw4_blocks b e"
    by (fact reidx[unfolded left0])
  have right: "rw4_partition b (ri_occ_expr f) = rw4_blocks b f"
    by (rule rw4_flat_partition[OF f])
  show ?thesis by (rule trans[OF left[symmetric] trans[OF part right]])
qed

lemma rw4_matched_factor:
  assumes e: "rw3_nnf e" and f: "rw3_nnf f"
    and inj: "inj_on h (ri_roles e)"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
    and mem: "(p,t) \<in> set (rw4_flat b e)"
  obtains q u where "(q,u) \<in> set (rw4_flat b f)"
    "h ` ((\<lambda>r. p@r) ` ri_roles t) = (\<lambda>r. q@r) ` ri_roles u"
proof -
  let ?F = "\<lambda>(p,t). (\<lambda>r. p@r) ` ri_roles t"
  let ?B = "(\<lambda>r. p@r) ` ri_roles t"
  have block_image: "?F (p,t) \<in> ?F ` set (rw4_flat b e)"
    by (rule imageI[OF mem])
  have be: "rw4_blocks b e = ?F ` set (rw4_flat b e)"
    by (rule rw4_blocks_as_image)
  have block: "?B \<in> rw4_blocks b e"
    unfolding be by (fact block_image[unfolded case_prod_conv])
  have hit: "h ` ?B \<in> image h ` rw4_blocks b e" by (rule imageI[OF block])
  have aligned: "image h ` rw4_blocks b e = rw4_blocks b f"
    by (rule rw4_aligned_blocks[OF e f inj eq])
  have target: "h ` ?B \<in> rw4_blocks b f"
    by (fact hit[unfolded aligned])
  have bf: "rw4_blocks b f = ?F ` set (rw4_flat b f)"
    by (rule rw4_blocks_as_image)
  have target_image: "h ` ?B \<in> ?F ` set (rw4_flat b f)"
    by (fact target[unfolded bf])
  from target_image obtain z where z: "z \<in> set (rw4_flat b f)"
    and hz: "h ` ?B = ?F z"
    by (elim imageE) (rule that; assumption)
  obtain q u where zqu: "z=(q,u)"
    by (rule that[of "fst z" "snd z"]) (cases z, simp)
  have qu: "(q,u) \<in> set (rw4_flat b f)" by (fact z[unfolded zqu])
  have eqB: "h ` ?B = (\<lambda>r. q@r) ` ri_roles u"
    by (fact hz[unfolded zqu case_prod_conv])
  show thesis by (rule that[OF qu eqB])
qed

lemma rw4_prefix_bij:
  "bij_betw (\<lambda>r. p@r) A ((\<lambda>r. p@r) ` A)"
proof (unfold bij_betw_def, rule conjI)
  show "inj_on (\<lambda>r. p@r) A"
  proof (rule inj_onI)
    fix x y assume "x \<in> A" "y \<in> A" and eq: "p@x=p@y"
    show "x=y" using eq by simp
  qed
  show "(\<lambda>r. p@r) ` A = (\<lambda>r. p@r) ` A" by (rule refl)
qed

lemma rw4_drop_bij:
  "bij_betw (drop (length p)) ((\<lambda>r. p@r) ` A) A"
proof (rule rw3_bij_inverse[where g="\<lambda>r. p@r"])
  show "\<And>x. x \<in> (\<lambda>r. p@r) ` A \<Longrightarrow> drop (length p) x \<in> A"
  proof -
    fix x assume hit: "x \<in> (\<lambda>r. p@r) ` A"
    from hit obtain r where r: "r \<in> A" and eq: "x=p@r"
      by (elim imageE) (rule that; assumption)
    show "drop (length p) x \<in> A" unfolding eq using r by simp
  qed
  show "\<And>y. y \<in> A \<Longrightarrow> p@y \<in> (\<lambda>r. p@r) ` A" by (rule imageI)
  show "\<And>x. x \<in> (\<lambda>r. p@r) ` A \<Longrightarrow> p@drop (length p) x=x"
  proof -
    fix x assume hit: "x \<in> (\<lambda>r. p@r) ` A"
    from hit obtain r where r: "r \<in> A" and eq: "x=p@r"
      by (elim imageE) (rule that; assumption)
    show "p@drop (length p) x=x" unfolding eq by simp
  qed
  show "\<And>y. y \<in> A \<Longrightarrow> drop (length p) (p@y)=y" by simp
qed

lemma rw4_restricted_role_bij:
  assumes e: "(p,t) \<in> set (rw4_flat b e)" and f: "(q,u) \<in> set (rw4_flat b f)"
    and inj: "inj_on h (ri_roles e)"
    and inc: "\<forall>r\<in>ri_roles e. ri_incidence f (h r)=ri_incidence e r"
    and block: "h ` ((\<lambda>r. p@r) ` ri_roles t) = (\<lambda>r. q@r) ` ri_roles u"
  defines "k \<equiv> drop (length q) \<circ> h \<circ> (\<lambda>r. p@r)"
  shows "bij_betw k (ri_roles t) (ri_roles u)"
    and "\<forall>r\<in>ri_roles t. ri_incidence u (k r)=ri_incidence t r"
    and "\<forall>r\<in>ri_roles t. q @ k r = h (p@r)"
proof -
  let ?A = "(\<lambda>r. p@r) ` ri_roles t"
  let ?B = "(\<lambda>r. q@r) ` ri_roles u"
  have sub: "?A \<subseteq> ri_roles e"
  proof (rule subsetI)
    fix x assume hit: "x \<in> ?A"
    from hit obtain r where r: "r \<in> ri_roles t" and eq: "x=p@r"
      by (elim imageE) (rule that; assumption)
    show "x \<in> ri_roles e" unfolding eq
      by (rule conjunct1[OF rw4_flat_incidence[OF e r]])
  qed
  have ih: "inj_on h ?A"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> ?A" and y: "y \<in> ?A" and eq: "h x=h y"
    have xe: "x \<in> ri_roles e" by (rule subsetD[OF sub x])
    have ye: "y \<in> ri_roles e" by (rule subsetD[OF sub y])
    show "x=y" by (rule inj_onD[OF inj eq xe ye])
  qed
  have hb: "bij_betw h ?A ?B" unfolding bij_betw_def by (rule conjI[OF ih block])
  have pb: "bij_betw (\<lambda>r. p@r) (ri_roles t) ?A"
    by (rule rw4_prefix_bij)
  have a: "bij_betw (h \<circ> (\<lambda>r. p@r)) (ri_roles t) ?B"
    by (rule bij_betw_trans[OF pb hb])
  have db: "bij_betw (drop (length q)) ?B (ri_roles u)"
    by (rule rw4_drop_bij)
  have kc: "k = drop (length q) \<circ> (h \<circ> (\<lambda>r. p@r))"
    by (rule ext) (simp only: k_def comp_apply)
  show bij: "bij_betw k (ri_roles t) (ri_roles u)"
    unfolding kc by (rule bij_betw_trans[OF a db])
  have point: "q @ k r = h (p@r)" if r: "r \<in> ri_roles t" for r
  proof -
    have pr: "p@r \<in> ?A" by (rule imageI[OF r])
    have "h (p@r) \<in> h ` ?A" by (rule imageI[OF pr])
    hence "h (p@r) \<in> ?B" unfolding block .
    then obtain s where s: "s \<in> ri_roles u" and hs: "h (p@r)=q@s"
      by (elim imageE) (rule that; assumption)
    show ?thesis by (simp add: k_def hs)
  qed
  show "\<forall>r\<in>ri_roles t. ri_incidence u (k r)=ri_incidence t r"
  proof (rule ballI)
    fix r assume r: "r \<in> ri_roles t"
    have er: "p@r \<in> ri_roles e" by (rule conjunct1[OF rw4_flat_incidence[OF e r]])
    have ei: "ri_incidence e (p@r)=ri_incidence t r" by (rule conjunct2[OF rw4_flat_incidence[OF e r]])
    have ki: "k ` ri_roles t = ri_roles u" by (rule conjunct2[OF bij[unfolded bij_betw_def]])
    have "k r \<in> k ` ri_roles t" by (rule imageI[OF r])
    hence kr: "k r \<in> ri_roles u" unfolding ki .
    have ui: "ri_incidence f (q@k r)=ri_incidence u (k r)"
      by (rule conjunct2[OF rw4_flat_incidence[OF f kr]])
    have hi: "ri_incidence f (h (p@r))=ri_incidence e (p@r)" by (rule bspec[OF inc er])
    have uu: "ri_incidence u (k r)=ri_incidence f (h (p@r))"
      by (fact ui[symmetric, unfolded point[OF r]])
    show "ri_incidence u (k r)=ri_incidence t r" by (rule trans[OF uu trans[OF hi ei]])
  qed
  show "\<forall>r\<in>ri_roles t. q @ k r = h (p@r)" by (rule ballI, rule point, assumption)
qed

end
