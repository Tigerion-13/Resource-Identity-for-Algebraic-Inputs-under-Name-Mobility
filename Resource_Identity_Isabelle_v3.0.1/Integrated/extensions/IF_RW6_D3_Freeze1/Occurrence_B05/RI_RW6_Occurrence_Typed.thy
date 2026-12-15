theory RI_RW6_Occurrence_Typed
  imports "RI_RW6_D3_B02.RI_RW6_Occurrence_Equations" "RI_RW6_D3_B04.RI_RW6_Occurrence_Signs"
begin

text \<open>Typed sign transport uses the existing abstract dimension group.
  In particular, arithmetic negation preserves the grade; it does not invert it.\<close>

lemma rw3_typed_negneg:
  assumes d: "ri_input_dim G x D"
  shows "rw6_eq G (RINeg (RINeg x)) x D"
proof (rule rw6_eq.Ax)
  show "rw6_schema (RINeg (RINeg x)) x" by (rule rw6_schema.NegNeg)
  show "ri_input_dim G (RINeg (RINeg x)) D" by (rule ri_input_dim.Neg, rule ri_input_dim.Neg, rule d)
  show "ri_input_dim G x D" by (rule d)
qed
lemma rw3_typed_negadd:
  assumes x: "ri_input_dim G x D" and y: "ri_input_dim G y D"
  shows "rw6_eq G (RINeg (RIAdd x y)) (RIAdd (RINeg x) (RINeg y)) D"
proof (rule rw6_eq.Ax)
  show "rw6_schema (RINeg (RIAdd x y)) (RIAdd (RINeg x) (RINeg y))" by (rule rw6_schema.NegAdd)
  show "ri_input_dim G (RINeg (RIAdd x y)) D" by (rule ri_input_dim.Neg, rule ri_input_dim.Add[OF x y])
  show "ri_input_dim G (RIAdd (RINeg x) (RINeg y)) D" by (rule ri_input_dim.Add, rule ri_input_dim.Neg[OF x], rule ri_input_dim.Neg[OF y])
qed
lemma rw3_typed_negmul:
  assumes x: "ri_input_dim G x D" and y: "ri_input_dim G y E"
  shows "rw6_eq G (RINeg (RIMul x y)) (RIMul (RINeg x) y) (ri_dim_mul D E)"
proof (rule rw6_eq.Ax)
  show "rw6_schema (RINeg (RIMul x y)) (RIMul (RINeg x) y)" by (rule rw6_schema.NegMul)
  show "ri_input_dim G (RINeg (RIMul x y)) (ri_dim_mul D E)" by (rule ri_input_dim.Neg, rule ri_input_dim.Mul[OF x y])
  show "ri_input_dim G (RIMul (RINeg x) y) (ri_dim_mul D E)" by (rule ri_input_dim.Mul, rule ri_input_dim.Neg[OF x], rule y)
qed
lemma rw3_typed_mulcomm:
  assumes x: "ri_input_dim G x D" and y: "ri_input_dim G y E"
  shows "rw6_eq G (RIMul x y) (RIMul y x) (ri_dim_mul D E)"
proof (rule rw6_eq.Ax)
  show "rw6_schema (RIMul x y) (RIMul y x)" by (rule rw6_schema.MulComm)
  show "ri_input_dim G (RIMul x y) (ri_dim_mul D E)" by (rule ri_input_dim.Mul[OF x y])
  have "ri_input_dim G (RIMul y x) (ri_dim_mul E D)" by (rule ri_input_dim.Mul[OF y x])
  then show "ri_input_dim G (RIMul y x) (ri_dim_mul D E)" by (simp only: ri_dim_mul_comm[of E D])
qed
lemma rw3_typed_mulassoc:
  assumes x: "ri_input_dim G x D" and y: "ri_input_dim G y E" and z: "ri_input_dim G z F"
  shows "rw6_eq G (RIMul (RIMul x y) z) (RIMul x (RIMul y z)) (ri_dim_mul (ri_dim_mul D E) F)"
proof (rule rw6_eq.Ax)
  show "rw6_schema (RIMul (RIMul x y) z) (RIMul x (RIMul y z))" by (rule rw6_schema.MulAssoc)
  show "ri_input_dim G (RIMul (RIMul x y) z) (ri_dim_mul (ri_dim_mul D E) F)" by (rule ri_input_dim.Mul, rule ri_input_dim.Mul[OF x y], rule z)
  have "ri_input_dim G (RIMul x (RIMul y z)) (ri_dim_mul D (ri_dim_mul E F))" by (rule ri_input_dim.Mul, rule x, rule ri_input_dim.Mul[OF y z])
  then show "ri_input_dim G (RIMul x (RIMul y z)) (ri_dim_mul (ri_dim_mul D E) F)" by (simp only: ri_dim_mul_assoc)
qed
lemma rw3_typed_negmul_right:
  assumes x: "ri_input_dim G x D" and y: "ri_input_dim G y E"
  shows "rw6_eq G (RIMul x (RINeg y)) (RINeg (RIMul x y)) (ri_dim_mul D E)"
proof -
  have ny: "ri_input_dim G (RINeg y) E" by (rule ri_input_dim.Neg[OF y])
  have a: "rw6_eq G (RIMul x (RINeg y)) (RIMul (RINeg y) x) (ri_dim_mul D E)" by (rule rw3_typed_mulcomm[OF x ny])
  have b': "rw6_eq G (RIMul (RINeg y) x) (RINeg (RIMul y x)) (ri_dim_mul E D)" by (rule rw6_eq.Sym, rule rw3_typed_negmul[OF y x])
  have b: "rw6_eq G (RIMul (RINeg y) x) (RINeg (RIMul y x)) (ri_dim_mul D E)" using b' by (simp only: ri_dim_mul_comm[of E D])
  have c: "rw6_eq G (RINeg (RIMul y x)) (RINeg (RIMul x y)) (ri_dim_mul D E)" by (rule rw6_eq.Neg, rule rw6_eq.Sym, rule rw3_typed_mulcomm[OF x y])
  show ?thesis by (rule rw6_eq.Trans[OF a rw6_eq.Trans[OF b c]])
qed
lemma rw3_typed_pair_signs:
  assumes x: "ri_input_dim G x D" and y: "ri_input_dim G y E"
  shows "rw6_eq G (RIMul (RINeg x) (RINeg y)) (RIMul x y) (ri_dim_mul D E)"
proof -
  have ny: "ri_input_dim G (RINeg y) E" by (rule ri_input_dim.Neg[OF y])
  have a: "rw6_eq G (RIMul (RINeg x) (RINeg y)) (RINeg (RIMul x (RINeg y))) (ri_dim_mul D E)" by (rule rw6_eq.Sym, rule rw3_typed_negmul[OF x ny])
  have b: "rw6_eq G (RINeg (RIMul x (RINeg y))) (RINeg (RINeg (RIMul x y))) (ri_dim_mul D E)" by (rule rw6_eq.Neg, rule rw3_typed_negmul_right[OF x y])
  have c: "rw6_eq G (RINeg (RINeg (RIMul x y))) (RIMul x y) (ri_dim_mul D E)" by (rule rw3_typed_negneg, rule ri_input_dim.Mul[OF x y])
  show ?thesis by (rule rw6_eq.Trans[OF a rw6_eq.Trans[OF b c]])
qed

inductive rw3_nnf :: "ri_input \<Rightarrow> bool" where
  Leaf: "rw3_nnf (RILeaf a)"
| NegLeaf: "rw3_nnf (RINeg (RILeaf a))"
| Add: "rw3_nnf e \<Longrightarrow> rw3_nnf f \<Longrightarrow> rw3_nnf (RIAdd e f)"
| Mul: "rw3_nnf e \<Longrightarrow> rw3_nnf f \<Longrightarrow> rw3_nnf (RIMul e f)"

(* Simultaneous positive/negative normalization; recursion is on typed input,
   not on the rewrite relation. No termination claim for the seven equations. *)
lemma rw3_typed_nnf:
  assumes "ri_input_dim G e D"
  shows "(\<exists>p. rw3_nnf p \<and> rw6_eq G e p D) \<and> (\<exists>q. rw3_nnf q \<and> rw6_eq G (RINeg e) q D)"
  using assms
proof (induction rule: ri_input_dim.induct)
  case (Leaf G a D)
  have d: "ri_input_dim G (RILeaf a) D" by (rule ri_input_dim.Leaf) (rule Leaf.hyps)
  have n: "ri_input_dim G (RINeg (RILeaf a)) D" by (rule ri_input_dim.Neg[OF d])
  show ?case by (rule conjI, rule exI[where x="RILeaf a"], rule conjI, rule rw3_nnf.Leaf, rule rw6_eq.Refl[OF d], rule exI[where x="RINeg (RILeaf a)"], rule conjI, rule rw3_nnf.NegLeaf, rule rw6_eq.Refl[OF n])
next
  case (Add G e D f)
  obtain p pn q qn where p: "rw3_nnf p" "rw6_eq G e p D" and pn: "rw3_nnf pn" "rw6_eq G (RINeg e) pn D"
    and q: "rw3_nnf q" "rw6_eq G f q D" and qn: "rw3_nnf qn" "rw6_eq G (RINeg f) qn D" using Add.IH by (elim conjE exE)
  have pos: "rw6_eq G (RIAdd e f) (RIAdd p q) D" by (rule rw6_eq.Add[OF p(2) q(2)])
  have neg: "rw6_eq G (RINeg (RIAdd e f)) (RIAdd pn qn) D"
    by (rule rw6_eq.Trans, rule rw3_typed_negadd[OF Add.hyps(1) Add.hyps(2)], rule rw6_eq.Add[OF pn(2) qn(2)])
  show ?case by (rule conjI, rule exI[where x="RIAdd p q"], rule conjI, rule rw3_nnf.Add[OF p(1) q(1)], rule pos, rule exI[where x="RIAdd pn qn"], rule conjI, rule rw3_nnf.Add[OF pn(1) qn(1)], rule neg)
next
  case (Mul G e D f E)
  obtain p pn q qn where p: "rw3_nnf p" "rw6_eq G e p D" and pn: "rw3_nnf pn" "rw6_eq G (RINeg e) pn D"
    and q: "rw3_nnf q" "rw6_eq G f q E" and qn: "rw3_nnf qn" "rw6_eq G (RINeg f) qn E" using Mul.IH by (elim conjE exE)
  have pos: "rw6_eq G (RIMul e f) (RIMul p q) (ri_dim_mul D E)" by (rule rw6_eq.Mul[OF p(2) q(2)])
  have neg: "rw6_eq G (RINeg (RIMul e f)) (RIMul pn q) (ri_dim_mul D E)"
    by (rule rw6_eq.Trans, rule rw3_typed_negmul[OF Mul.hyps(1) Mul.hyps(2)], rule rw6_eq.Mul[OF pn(2) q(2)])
  show ?case by (rule conjI, rule exI[where x="RIMul p q"], rule conjI, rule rw3_nnf.Mul[OF p(1) q(1)], rule pos, rule exI[where x="RIMul pn q"], rule conjI, rule rw3_nnf.Mul[OF pn(1) q(1)], rule neg)
next
  case (Neg G e D)
  obtain p q where p: "rw3_nnf p" "rw6_eq G e p D" and q: "rw3_nnf q" "rw6_eq G (RINeg e) q D" using Neg.IH by (elim conjE exE)
  have neg: "rw6_eq G (RINeg (RINeg e)) p D" by (rule rw6_eq.Trans[OF rw3_typed_negneg[OF Neg.hyps] p(2)])
  show ?case by (rule conjI, rule exI[where x=q], rule conjI[OF q], rule exI[where x=p], rule conjI[OF p(1) neg])
qed

(* The exact operational bridge, with a visible completeness premise.  This is
   deliberately not a proof of the remaining leaf-count induction. *)
lemma rw3_t2_bridge_if_complete:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and de: "ri_input_dim G e D" and df: "ri_input_dim G f D"
    and completeness: "ri_input_iso Occurrence e Occurrence f \<Longrightarrow> rw6_eq G e f D"
  shows "ri_input_ewbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
    and "ri_input_sbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
    and "ri_input_wbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D"
proof -
  note t1 = ri_paper_finite_input_full_abstraction(1)[OF fg de df, where k=Occurrence]
  note t2 = ri_paper_finite_input_full_abstraction(2)[OF fg de df, where k=Occurrence]
  note t3 = ri_paper_finite_input_full_abstraction(3)[OF fg de df, where k=Occurrence]
  have iso: "ri_input_iso Occurrence e Occurrence f \<longleftrightarrow> rw6_eq G e f D"
    by (rule iffI, rule completeness, assumption, rule rw3_equations_sound, assumption)
  show "ri_input_ewbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D" by (rule trans[OF t1 iso])
  show "ri_input_sbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D" by (rule trans[OF t2[symmetric] iso])
  show "ri_input_wbc Occurrence G e f D \<longleftrightarrow> rw6_eq G e f D" by (rule trans[OF t3[symmetric] trans[OF t2[symmetric] iso]])
qed


(* Homogeneous grade via a supported monomial, not division by the number of
   leaves or cancellation of grades. This works for torsion groups as well. *)
definition rw3_name_grade :: "'d::ab_group_add ri_nctx \<Rightarrow> ri_name \<Rightarrow> 'd" where
  "rw3_name_grade G a = (case G a of Some (RIValueKind D) \<Rightarrow> ri_grade D | _ \<Rightarrow> 0)"

definition rw3_monomial_grade where
  "rw3_monomial_grade G e M = (\<Sum>r\<in>M. rw3_name_grade G (ri_incidence e r))"

lemma rw3_monomial_grade_prefix:
  assumes m: "M \<subseteq> ri_roles e" and inc: "\<And>p. p \<in> ri_roles e \<Longrightarrow> ri_incidence f (b#p)=ri_incidence e p"
  shows "rw3_monomial_grade G f (Cons b ` M)=rw3_monomial_grade G e M"
proof -
  have i: "inj_on (Cons b) M" by (rule inj_onI) simp
  show ?thesis unfolding rw3_monomial_grade_def sum.reindex[OF i]
  proof (rule sum.cong)
    show "M=M" by (rule refl)
    fix p
    assume pm: "p \<in> M"
    have pr: "p \<in> ri_roles e" by (rule subsetD[OF m pm])
    have same: "ri_incidence f (b#p)=ri_incidence e p"
      by (rule inc[OF pr])
    show "((\<lambda>r. rw3_name_grade G (ri_incidence f r)) \<circ> Cons b) p =
      rw3_name_grade G (ri_incidence e p)"
      by (simp only: comp_def same)
  qed
qed

lemma rw3_occ_support_Add:
  "rw3_support (ri_occ_expr (RIAdd e f)) = image (Cons False) ` rw3_support (ri_occ_expr e) \<union> image (Cons True) ` rw3_support (ri_occ_expr f)"
proof -
  have lin: "rw3_linear (RI_Plus (ri_reindex (Cons False) (ri_occ_expr e)) (ri_reindex (Cons True) (ri_occ_expr f)))" using rw3_occ_linear[of "RIAdd e f"] by (simp only: ri_occ_Add)
  have il: "inj_on (Cons False) (ri_expr_vars (ri_occ_expr e))" by (rule inj_onI) simp
  have ir: "inj_on (Cons True) (ri_expr_vars (ri_occ_expr f))" by (rule inj_onI) simp
  show ?thesis by (simp only: ri_occ_Add rw3_support_plus[OF lin] rw3_support_reindex[OF rw3_occ_linear il] rw3_support_reindex[OF rw3_occ_linear ir])
qed

lemma rw3_occ_support_Mul:
  "rw3_support (ri_occ_expr (RIMul e f)) = rw3_join_support (image (Cons False) ` rw3_support (ri_occ_expr e)) (image (Cons True) ` rw3_support (ri_occ_expr f))"
proof -
  have lin: "rw3_linear (RI_Times (ri_reindex (Cons False) (ri_occ_expr e)) (ri_reindex (Cons True) (ri_occ_expr f)))" using rw3_occ_linear[of "RIMul e f"] by (simp only: ri_occ_Mul)
  have il: "inj_on (Cons False) (ri_expr_vars (ri_occ_expr e))" by (rule inj_onI) simp
  have ir: "inj_on (Cons True) (ri_expr_vars (ri_occ_expr f))" by (rule inj_onI) simp
  show ?thesis by (simp only: ri_occ_Mul rw3_support_times[OF lin] rw3_support_reindex[OF rw3_occ_linear il] rw3_support_reindex[OF rw3_occ_linear ir])
qed

lemma rw3_typed_monomial_grade:
  assumes d: "ri_input_dim G e D" and m: "M \<in> rw3_support (ri_occ_expr e)"
  shows "rw3_monomial_grade G e M=ri_grade D"
  using d m
proof (induction arbitrary: M rule: ri_input_dim.induct)
  case (Leaf G a D)
  have "M={[]}" using Leaf.prems by (simp add: rw3_support_leaf)
  then show ?case by (simp add: rw3_monomial_grade_def rw3_name_grade_def Leaf.hyps)
next
  case (Add G e D f)
  have "M \<in> image (Cons False) ` rw3_support (ri_occ_expr e) \<union> image (Cons True) ` rw3_support (ri_occ_expr f)" using Add.prems by (simp only: rw3_occ_support_Add)
  then show ?case
  proof
    assume "M \<in> image (Cons False) ` rw3_support (ri_occ_expr e)"
    then obtain N where n: "N \<in> rw3_support (ri_occ_expr e)" and eq: "M=Cons False ` N" by auto
    have sub: "N \<subseteq> ri_roles e" using rw3_support_member[OF rw3_occ_linear n] by (simp add: ri_occ_vars)
    have prefix: "rw3_monomial_grade G (RIAdd e f) (Cons False ` N)=rw3_monomial_grade G e N"
      by (rule rw3_monomial_grade_prefix, fact sub, rule ri_incidence_Add_left, assumption)
    show ?thesis unfolding eq by (rule trans[OF prefix Add.IH(1)[OF n]])
  next
    assume "M \<in> image (Cons True) ` rw3_support (ri_occ_expr f)"
    then obtain N where n: "N \<in> rw3_support (ri_occ_expr f)" and eq: "M=Cons True ` N" by auto
    have sub: "N \<subseteq> ri_roles f" using rw3_support_member[OF rw3_occ_linear n] by (simp add: ri_occ_vars)
    have prefix: "rw3_monomial_grade G (RIAdd e f) (Cons True ` N)=rw3_monomial_grade G f N"
      by (rule rw3_monomial_grade_prefix, fact sub, rule ri_incidence_Add_right, assumption)
    show ?thesis unfolding eq by (rule trans[OF prefix Add.IH(2)[OF n]])
  qed
next
  case (Mul G e D f E)
  obtain A B where a: "A \<in> rw3_support (ri_occ_expr e)" and b: "B \<in> rw3_support (ri_occ_expr f)" and eq: "M=Cons False ` A \<union> Cons True ` B"
    using Mul.prems unfolding rw3_occ_support_Mul rw3_join_support_def by auto
  have fa: "finite A" and sa: "A \<subseteq> ri_roles e" using rw3_support_member[OF rw3_occ_linear a] by (simp_all add: ri_occ_vars)
  have fb: "finite B" and sb: "B \<subseteq> ri_roles f" using rw3_support_member[OF rw3_occ_linear b] by (simp_all add: ri_occ_vars)
  have dis: "Cons False ` A \<inter> Cons True ` B={}" by auto
  have union: "rw3_monomial_grade G (RIMul e f) M = rw3_monomial_grade G (RIMul e f) (Cons False ` A) + rw3_monomial_grade G (RIMul e f) (Cons True ` B)"
    unfolding rw3_monomial_grade_def eq
    by (rule sum.union_disjoint, rule finite_imageI[OF fa], rule finite_imageI[OF fb], fact dis)
  have l: "rw3_monomial_grade G (RIMul e f) (Cons False ` A)=rw3_monomial_grade G e A" by (rule rw3_monomial_grade_prefix[OF sa ri_incidence_Mul_left])
  have r: "rw3_monomial_grade G (RIMul e f) (Cons True ` B)=rw3_monomial_grade G f B" by (rule rw3_monomial_grade_prefix[OF sb ri_incidence_Mul_right])
  show ?case using union l r Mul.IH(1)[OF a] Mul.IH(2)[OF b] by (simp add: ri_dim_mul_def)
next
  case (Neg G e D)
  have m: "M \<in> rw3_support (ri_occ_expr e)" using Neg.prems by (simp only: ri_occ_Neg rw3_support_neg)
  show ?case using Neg.IH[OF m] by (simp only: rw3_monomial_grade_def ri_incidence_Neg)
qed

lemma rw3_iso_preserves_grade:
  assumes de: "ri_input_dim G e D" and df: "ri_input_dim G f E"
    and iso: "rw3_role_iso e f"
  shows "D=E"
proof -
  obtain h where b: "bij_betw h (ri_roles e) (ri_roles f)" and inc: "\<forall>r\<in>ri_roles e. ri_incidence f (h r)=ri_incidence e r" and eq: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
    using iso unfolding ri_pres_iso_def by (elim exE conjE)
  have inj: "inj_on h (ri_roles e)" using b unfolding bij_betw_def by (rule conjunct1)
  obtain M where m: "M \<in> rw3_support (ri_occ_expr e)" using rw3_support_nonempty[OF rw3_occ_linear] by auto
  have sub: "M \<subseteq> ri_roles e" using rw3_support_member[OF rw3_occ_linear m] by (simp add: ri_occ_vars)
  have i: "inj_on h M" using inj sub unfolding inj_on_def by auto
  have ri: "inj_on h (ri_expr_vars (ri_occ_expr e))" by (simp only: ri_occ_vars inj)
  have sup: "rw3_support (ri_reindex h (ri_occ_expr e)) = image h ` rw3_support (ri_occ_expr e)" by (rule rw3_support_reindex[OF rw3_occ_linear ri])
  have m': "h ` M \<in> rw3_support (ri_occ_expr f)" using rw3_equal_poly_same_graph[OF eq] sup m by auto
  have grade: "rw3_monomial_grade G f (h ` M)=rw3_monomial_grade G e M"
    unfolding rw3_monomial_grade_def sum.reindex[OF i]
  proof (rule sum.cong)
    show "M=M" by (rule refl)
    fix r
    assume rm: "r \<in> M"
    have rr: "r \<in> ri_roles e" by (rule subsetD[OF sub rm])
    have same: "ri_incidence f (h r)=ri_incidence e r"
      by (rule bspec[OF inc rr])
    show "((\<lambda>s. rw3_name_grade G (ri_incidence f s)) \<circ> h) r =
      rw3_name_grade G (ri_incidence e r)"
      by (simp only: comp_def same)
  qed
  have "ri_grade D=ri_grade E" using rw3_typed_monomial_grade[OF de m] rw3_typed_monomial_grade[OF df m'] grade by simp
  then show ?thesis by (rule ri_dim_eqI)
qed

end
