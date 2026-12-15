theory RI_RW6_D4_Induction
  imports "RI_RW6_D4_Signs.RI_RW6_D4_Signs"
begin

text \<open>Well-founded measure and signed-leaf base of the intended completeness
  proof. The composite induction step is not asserted here.\<close>

lemma rw4_expr_vars_finite: "finite (ri_expr_vars p)"
  by (induction p) auto

lemma rw4_roles_finite: "finite (ri_roles e)"
  by (fact rw4_expr_vars_finite[of "ri_occ_expr e", unfolded ri_occ_vars])

lemma rw4_roles_nonempty: "ri_roles e\<noteq>{}"
  by (fact rw3_linear_vars_nonempty[OF rw3_occ_linear[of e], unfolded ri_occ_vars])

lemma rw4_prefix_card: "card ((\<lambda>r. p@r) ` A) = card A"
  by (rule sym, rule bij_betw_same_card[OF rw4_prefix_bij])

lemma rw4_factor_smaller:
  assumes t: "(p,t)\<in>set (rw4_flat b e)" and u: "(q,u)\<in>set (rw4_flat b e)" and neq: "p\<noteq>q"
  shows "card (ri_roles t) < card (ri_roles e)"
proof -
  let ?A = "(\<lambda>r. p@r) ` ri_roles t"
  let ?B = "(\<lambda>r. q@r) ` ri_roles u"
  have a: "?A \<subseteq> ri_roles e" using rw4_flat_incidence[OF t] by blast
  have b: "?B \<subseteq> ri_roles e" using rw4_flat_incidence[OF u] by blast
  have dis: "?A \<inter> ?B = {}" by (rule rw4_flat_disjoint[OF t u neq])
  have ne: "?B\<noteq>{}" by (rule rw4_role_block_nonempty)
  have proper: "?A \<subset> ri_roles e" using a b dis ne by blast
  have lt: "card ?A < card (ri_roles e)" by (rule psubset_card_mono[OF rw4_roles_finite proper])
  show ?thesis by (fact lt[unfolded rw4_prefix_card])
qed

lemma rw4_iso_card:
  assumes "rw3_role_iso e f"
  shows "card (ri_roles e) = card (ri_roles f)"
proof -
  obtain h where "bij_betw h (ri_roles e) (ri_roles f)"
    using assms unfolding ri_pres_iso_def by blast
  then show ?thesis by (rule bij_betw_same_card)
qed

lemma rw4_leaf_roles: "ri_roles (RILeaf a) = {[]}"
  by (fact ri_occ_vars[of "RILeaf a", symmetric, unfolded ri_occ_Leaf ri_expr_vars.simps])

lemma rw4_signed_leaf_roles: "ri_roles (rw4_sign b (RILeaf a)) = {[]}"
  by (cases b) (simp_all only: rw4_sign.simps ri_roles_Neg rw4_leaf_roles)

lemma rw4_signed_leaf_incidence: "ri_incidence (rw4_sign b (RILeaf a)) [] = a"
  by (cases b) (simp_all add: ri_incidence_Neg ri_incidence_Leaf)

lemma rw4_signed_leaf_eval:
  "ri_eval (\<lambda>_. (1::int)) (ri_reindex h (ri_occ_expr (rw4_sign b (RILeaf a)))) = (if b then -1 else 1)"
  by (cases b) (simp_all add: ri_occ_Neg ri_occ_Leaf)

lemma rw4_signed_leaf_iso_eq:
  assumes iso: "rw3_role_iso (rw4_sign b (RILeaf a)) (rw4_sign c (RILeaf d))"
  shows "rw4_sign b (RILeaf a) = rw4_sign c (RILeaf d)"
proof -
  let ?e = "rw4_sign b (RILeaf a)"
  let ?f = "rw4_sign c (RILeaf d)"
  obtain h where bij: "bij_betw h (ri_roles ?e) (ri_roles ?f)"
    and inc: "\<forall>r\<in>ri_roles ?e. ri_incidence ?f (h r)=ri_incidence ?e r"
    and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr ?e)) (ri_occ_expr ?f)"
    using iso unfolding ri_pres_iso_def by (elim exE conjE)
  have h0: "h []=[]" using bij unfolding rw4_signed_leaf_roles bij_betw_def by simp
  have r: "[]\<in>ri_roles ?e" unfolding rw4_signed_leaf_roles by (rule singletonI)
  have names: "d=a" by (fact bspec[OF inc r, unfolded h0 rw4_signed_leaf_incidence])
  have ev: "ri_eval (\<lambda>_. (1::int)) (ri_reindex h (ri_occ_expr ?e)) = ri_eval (\<lambda>_. (1::int)) (ri_occ_expr ?f)"
    using eq unfolding rw6_int_poly_eval_iff by (rule spec)
  have ef: "ri_eval (\<lambda>_. (1::int)) (ri_occ_expr ?f) = (if c then -1 else 1)"
    by (cases c) (simp_all add: ri_occ_Neg ri_occ_Leaf)
  have signs: "(if b then (-1::int) else 1)=(if c then -1 else 1)"
    by (fact ev[unfolded rw4_signed_leaf_eval ef])
  have bc: "b=c" using signs by (cases b; cases c) simp_all
  show ?thesis unfolding bc names by (rule refl)
qed

lemma rw4_nnf_one_role:
  assumes nnf: "rw3_nnf e" and card: "card (ri_roles e)=1"
  shows "\<exists>b a. e=rw4_sign b (RILeaf a)"
  using nnf card
proof (induction rule: rw3_nnf.induct)
  case (Leaf a)
  show ?case by (rule exI[where x=False], rule exI[where x=a]) simp
next
  case (NegLeaf a)
  show ?case by (rule exI[where x=True], rule exI[where x=a]) simp
next
  case (Add e f)
  have pos: "0 < card (ri_roles z)" for z :: ri_input
  proof -
    have proper: "({}::bool list set) \<subset> ri_roles z"
    proof (rule psubsetI)
      show "({}::bool list set) \<subseteq> ri_roles z" by simp
      show "({}::bool list set) \<noteq> ri_roles z"
        using rw4_roles_nonempty[of z] by auto
    qed
    have lt: "card ({}::bool list set) < card (ri_roles z)"
      by (rule psubset_card_mono[OF rw4_roles_finite proper])
    show ?thesis using lt by simp
  qed
  have n: "card (ri_roles e)>0" by (rule pos)
  have m: "card (ri_roles f)>0" by (rule pos)
  have dis: "Cons False ` ri_roles e \<inter> Cons True ` ri_roles f = {}" by auto
  have c: "card (ri_roles (RIAdd e f))=card (ri_roles e)+card (ri_roles f)"
    unfolding ri_roles_Add
    by (subst card_Un_disjoint) (simp_all add: rw4_roles_finite dis card_image inj_on_def)
  have False using n m Add.prems c by arith
  then show ?case by (rule FalseE)
next
  case (Mul e f)
  have pos: "0 < card (ri_roles z)" for z :: ri_input
  proof -
    have proper: "({}::bool list set) \<subset> ri_roles z"
    proof (rule psubsetI)
      show "({}::bool list set) \<subseteq> ri_roles z" by simp
      show "({}::bool list set) \<noteq> ri_roles z"
        using rw4_roles_nonempty[of z] by auto
    qed
    have lt: "card ({}::bool list set) < card (ri_roles z)"
      by (rule psubset_card_mono[OF rw4_roles_finite proper])
    show ?thesis using lt by simp
  qed
  have n: "card (ri_roles e)>0" by (rule pos)
  have m: "card (ri_roles f)>0" by (rule pos)
  have dis: "Cons False ` ri_roles e \<inter> Cons True ` ri_roles f = {}" by auto
  have c: "card (ri_roles (RIMul e f))=card (ri_roles e)+card (ri_roles f)"
    unfolding ri_roles_Mul
    by (subst card_Un_disjoint) (simp_all add: rw4_roles_finite dis card_image inj_on_def)
  have False using n m Mul.prems c by arith
  then show ?case by (rule FalseE)
qed

lemma rw4_nnf_base:
  assumes e: "rw3_nnf e" and f: "rw3_nnf f" and card: "card (ri_roles e)=1"
    and iso: "rw3_role_iso e f" and d: "ri_input_dim G e D"
  shows "rw6_eq G e f D"
proof -
  have cf: "card (ri_roles f)=1" using rw4_iso_card[OF iso] card by simp
  obtain b a where ea: "e=rw4_sign b (RILeaf a)" using rw4_nnf_one_role[OF e card] by blast
  obtain c z where fa: "f=rw4_sign c (RILeaf z)" using rw4_nnf_one_role[OF f cf] by blast
  have eq: "rw4_sign b (RILeaf a)=rw4_sign c (RILeaf z)"
    by (rule rw4_signed_leaf_iso_eq, fact iso[unfolded ea fa])
  have ef: "e=f" unfolding ea fa by (fact eq)
  show ?thesis unfolding ef[symmetric] by (rule rw6_eq.Refl[OF d])
qed

(* Reduction only: the universal NNF completeness premise is intentionally
   visible. It is not a substitute for the missing composite induction. *)
lemma rw4_reduce_to_nnf:
  assumes de: "ri_input_dim G e D" and df: "ri_input_dim G f D" and iso: "rw3_role_iso e f"
    and nnf_complete: "\<And>p q. rw3_nnf p \<Longrightarrow> rw3_nnf q \<Longrightarrow>
      ri_input_dim G p D \<Longrightarrow> ri_input_dim G q D \<Longrightarrow>
      rw3_role_iso p q \<Longrightarrow> rw6_eq G p q D"
  shows "rw6_eq G e f D"
proof -
  obtain p where pn: "rw3_nnf p" and ep: "rw6_eq G e p D" using rw3_typed_nnf[OF de] by blast
  obtain q where qn: "rw3_nnf q" and fq: "rw6_eq G f q D" using rw3_typed_nnf[OF df] by blast
  have dp: "ri_input_dim G p D" by (rule conjunct2[OF rw6_eq_typed[OF ep]])
  have dq: "ri_input_dim G q D" by (rule conjunct2[OF rw6_eq_typed[OF fq]])
  have pe: "rw3_role_iso p e" by (rule rw3_eq_role_sound[OF rw6_eq.Sym[OF ep]])
  have fq': "rw3_role_iso f q" by (rule rw3_eq_role_sound[OF fq])
  have pq: "rw3_role_iso p q" by (rule rw3_pres_trans[OF pe rw3_pres_trans[OF iso fq']])
  have eq: "rw6_eq G p q D" by (rule nnf_complete[OF pn qn dp dq pq])
  show ?thesis by (rule rw6_eq.Trans[OF ep rw6_eq.Trans[OF eq rw6_eq.Sym[OF fq]]])
qed

end
