theory RI_RW6_D5_Root
  imports "RI_RW6_D5_Ordering.RI_RW6_D5_Ordering"
begin

text \<open>On NNF inputs, a matching binary root has at least two maximal
  factors and a nonmatching root is a singleton. A1 preserves both factor
  carriers; hence root identification does not require another graph proof.\<close>

lemma rw5_root_flat_large: "1 < length (rw4_flat b (rw4_op b x y))"
proof -
  have lx: "0 < length (rw4_flat b x)" using rw4_flat_nonempty[of b x]
    by (cases "rw4_flat b x") simp_all
  have ly: "0 < length (rw4_flat b y)" using rw4_flat_nonempty[of b y]
    by (cases "rw4_flat b y") simp_all
  have len: "length (rw4_flat b (rw4_op b x y)) = length (rw4_flat b x) + length (rw4_flat b y)"
    by (cases b) simp_all
  show ?thesis unfolding len using lx ly by arith
qed

lemma rw5_nnf_large_flat_root:
  assumes nnf: "rw3_nnf e" and large: "1 < length (rw4_flat b e)"
  shows "\<exists>x y. e=rw4_op b x y"
  using nnf large
proof (induction rule: rw3_nnf.induct)
  case (Leaf a)
  then show ?case by simp
next
  case (NegLeaf a)
  then show ?case by simp
next
  case (Add e f)
  show ?case
  proof (cases b)
    case True
    show ?thesis by (rule exI[where x=e], rule exI[where x=f]) (simp only: True rw4_op.simps)
  next
    case False
    have False using Add.prems False by simp
    then show ?thesis by (rule FalseE)
  qed
next
  case (Mul e f)
  show ?case
  proof (cases b)
    case True
    have False using Mul.prems True by simp
    then show ?thesis by (rule FalseE)
  next
    case False
    show ?thesis by (rule exI[where x=e], rule exI[where x=f]) (simp only: False rw4_op.simps)
  qed
qed

lemma rw5_nnf_composite:
  assumes nnf: "rw3_nnf e" and large: "1 < card (ri_roles e)"
  shows "\<exists>b x y. e=rw4_op b x y"
  using nnf large
proof (induction rule: rw3_nnf.induct)
  case (Leaf a)
  then show ?case by (simp add: rw4_leaf_roles)
next
  case (NegLeaf a)
  then show ?case by (simp add: ri_roles_Neg rw4_leaf_roles)
next
  case (Add e f)
  show ?case by (rule exI[where x=True], rule exI[where x=e], rule exI[where x=f]) (simp only: rw4_op.simps)
next
  case (Mul e f)
  show ?case by (rule exI[where x=False], rule exI[where x=e], rule exI[where x=f]) (simp only: rw4_op.simps)
qed

lemma rw5_nnf_same_root:
  assumes e: "rw3_nnf e" and f: "rw3_nnf f"
    and inj: "inj_on h (ri_roles e)"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
    and root: "e=rw4_op b x y"
  shows "\<exists>u v. f=rw4_op b u v"
proof -
  obtain k where bij: "bij_betw k (set (rw4_flat b e)) (set (rw4_flat b f))"
    and align: "\<forall>z\<in>set (rw4_flat b e). h ` rw5_block z = rw5_block (k z)"
    and ms: "mset (map k (rw4_flat b e)) = mset (rw4_flat b f)"
    and len: "length (rw4_flat b e) = length (rw4_flat b f)"
    by (rule rw5_aligned_order[where b=b, OF e f inj eq]) (rule that; assumption)
  have large: "1 < length (rw4_flat b e)" unfolding root by (rule rw5_root_flat_large)
  have large': "1 < length (rw4_flat b f)" by (fact large[unfolded len])
  show ?thesis by (rule rw5_nnf_large_flat_root[OF f large'])
qed

end
