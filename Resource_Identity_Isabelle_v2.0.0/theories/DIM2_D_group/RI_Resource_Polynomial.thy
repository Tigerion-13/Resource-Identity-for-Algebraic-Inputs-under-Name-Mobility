theory RI_Resource_Polynomial
  imports RI_Canonical_Resources
    RI_Poly_Expr
    "HOL.Real"
begin

text \<open>FV157 (A.10)--(A.18). The expression is a representative of a
  formal polynomial, interpreted by ri_coeff. The carrier is independent
  of the coefficient support. No quotient is inferred from cancellation.\<close>

type_synonym ri_occ_expression = "(ri_role,int) ri_expr"
type_synonym ri_res_expression = "(ri_role set,int) ri_expr"
type_synonym ri_value_expression = "(ri_vvar,real) ri_expr"

inductive ri_occ_rel :: "ri_input \<Rightarrow> ri_occ_expression \<Rightarrow> bool" where
  Leaf: "ri_occ_rel (RILeaf a) (RI_X [])"
| Add: "ri_occ_rel e p \<Longrightarrow> ri_occ_rel f q \<Longrightarrow>
    ri_occ_rel (RIAdd e f) (RI_Plus (ri_reindex (Cons False) p) (ri_reindex (Cons True) q))"
| Mul: "ri_occ_rel e p \<Longrightarrow> ri_occ_rel f q \<Longrightarrow>
    ri_occ_rel (RIMul e f) (RI_Times (ri_reindex (Cons False) p) (ri_reindex (Cons True) q))"
| Neg: "ri_occ_rel e p \<Longrightarrow> ri_occ_rel (RINeg e) (RI_Minus p)"

lemma ri_occ_exists: "\<exists>p. ri_occ_rel e p"
proof (nominal_induct e rule: ri_input.strong_induct)
  case (RILeaf a)
  show ?case by (rule exI, rule ri_occ_rel.Leaf)
next
  case (RIAdd e f)
  then obtain p q where "ri_occ_rel e p" "ri_occ_rel f q" by blast
  then show ?case by (meson ri_occ_rel.Add)
next
  case (RIMul e f)
  then obtain p q where "ri_occ_rel e p" "ri_occ_rel f q" by blast
  then show ?case by (meson ri_occ_rel.Mul)
next
  case (RINeg e)
  then obtain p where "ri_occ_rel e p" by blast
  then show ?case by (meson ri_occ_rel.Neg)
qed

inductive_cases ri_occ_LeafE: "ri_occ_rel (RILeaf a) p"
inductive_cases ri_occ_AddE: "ri_occ_rel (RIAdd e f) p"
inductive_cases ri_occ_MulE: "ri_occ_rel (RIMul e f) p"
inductive_cases ri_occ_NegE: "ri_occ_rel (RINeg e) p"

lemma ri_occ_unique:
  assumes "ri_occ_rel e p" "ri_occ_rel e r"
  shows "p = r"
  using assms
proof (induction arbitrary: r rule: ri_occ_rel.induct)
  case (Leaf a)
  from Leaf.prems show ?case by (elim ri_occ_LeafE) simp
next
  case (Add e p f q)
  from Add.prems obtain v w where v: "ri_occ_rel e v" and w: "ri_occ_rel f w"
    and r: "r = RI_Plus (ri_reindex (Cons False) v) (ri_reindex (Cons True) w)"
    by (elim ri_occ_AddE) blast
  have pv: "p = v" by (rule Add.IH(1)[OF v])
  have qw: "q = w" by (rule Add.IH(2)[OF w])
  show ?case unfolding r pv qw by (rule refl)
next
  case (Mul e p f q)
  from Mul.prems obtain v w where v: "ri_occ_rel e v" and w: "ri_occ_rel f w"
    and r: "r = RI_Times (ri_reindex (Cons False) v) (ri_reindex (Cons True) w)"
    by (elim ri_occ_MulE) blast
  have pv: "p = v" by (rule Mul.IH(1)[OF v])
  have qw: "q = w" by (rule Mul.IH(2)[OF w])
  show ?case unfolding r pv qw by (rule refl)
next
  case (Neg e p)
  from Neg.prems obtain v where v: "ri_occ_rel e v" and r: "r = RI_Minus v"
    by (elim ri_occ_NegE) blast
  have pv: "p = v" by (rule Neg.IH[OF v])
  show ?case unfolding r pv by (rule refl)
qed

definition ri_occ_expr :: "ri_input \<Rightarrow> ri_occ_expression" where
  "ri_occ_expr e = (THE p. ri_occ_rel e p)"
lemma ri_occ_expr_eq:
  assumes "ri_occ_rel e p"
  shows "ri_occ_expr e = p"
  unfolding ri_occ_expr_def
proof (rule the_equality)
  show "ri_occ_rel e p" by (rule assms)
next
  fix r assume "ri_occ_rel e r"
  then show "r = p" using assms by (rule ri_occ_unique)
qed
lemma ri_occ_graph: "ri_occ_rel e (ri_occ_expr e)"
proof -
  obtain p where p: "ri_occ_rel e p" using ri_occ_exists[of e] by blast
  show ?thesis using p ri_occ_expr_eq[OF p] by simp
qed
lemma ri_occ_Leaf [simp]: "ri_occ_expr (RILeaf a) = RI_X []"
  by (rule ri_occ_expr_eq, rule ri_occ_rel.Leaf)
lemma ri_occ_Add [simp]:
  "ri_occ_expr (RIAdd e f) = RI_Plus (ri_reindex (Cons False) (ri_occ_expr e))
       (ri_reindex (Cons True) (ri_occ_expr f))"
  by (rule ri_occ_expr_eq, rule ri_occ_rel.Add; rule ri_occ_graph)
lemma ri_occ_Mul [simp]:
  "ri_occ_expr (RIMul e f) = RI_Times (ri_reindex (Cons False) (ri_occ_expr e))
       (ri_reindex (Cons True) (ri_occ_expr f))"
  by (rule ri_occ_expr_eq, rule ri_occ_rel.Mul; rule ri_occ_graph)
lemma ri_occ_Neg [simp]: "ri_occ_expr (RINeg e) = RI_Minus (ri_occ_expr e)"
  by (rule ri_occ_expr_eq, rule ri_occ_rel.Neg, rule ri_occ_graph)

lemma ri_occ_vars: "ri_expr_vars (ri_occ_expr e) = ri_roles e"
  by (nominal_induct e rule: ri_input.strong_induct)
     (simp_all add: ri_reindex_vars ri_roles_Add ri_roles_Mul ri_roles_Neg ri_roles_Leaf)
lemma ri_occ_rename: "ri_occ_expr (ri_rename g e) = ri_occ_expr e"
  by (nominal_induct e rule: ri_input.strong_induct) simp_all

definition ri_res_expr :: "ri_discipline \<Rightarrow> ri_input \<Rightarrow> ri_res_expression" where
  "ri_res_expr k e = ri_reindex (ri_mu k e) (ri_occ_expr e)"
lemma ri_res_vars: "ri_expr_vars (ri_res_expr k e) = ri_resources k e"
  by (simp add: ri_res_expr_def ri_reindex_vars ri_occ_vars ri_mu_image)

lemma ri_res_expr_mobility:
  "ri_reindex (ri_move k g e) (ri_res_expr k e) = ri_res_expr k (ri_rename g e)"
proof -
  have eq: "ri_reindex (ri_move k g e \<circ> ri_mu k e) (ri_occ_expr e) =
      ri_reindex (ri_mu k (ri_rename g e)) (ri_occ_expr e)"
  proof (rule ri_reindex_cong)
    fix p assume "p \<in> ri_expr_vars (ri_occ_expr e)"
    then have p: "p \<in> ri_roles e" by (simp only: ri_occ_vars)
    show "(ri_move k g e \<circ> ri_mu k e) p = ri_mu k (ri_rename g e) p"
      unfolding comp_apply by (rule ri_move_mu[OF p])
  qed
  show ?thesis unfolding ri_res_expr_def ri_reindex_comp ri_occ_rename by (rule eq)
qed

text \<open>These functions are expression representatives of (A.16)--(A.18).
  The identity is stronger than coefficient equality for the chosen
  representative. A separate nominal value syntax and its typing are later.\<close>
definition ri_aggregate_occ :: "ri_input \<Rightarrow> (ri_role \<Rightarrow> ri_value_expression) \<Rightarrow> ri_value_expression" where
  "ri_aggregate_occ e u = ri_subst_expr u (of_int :: int \<Rightarrow> real) (ri_occ_expr e)"
definition ri_aggregate :: "ri_discipline \<Rightarrow> ri_input \<Rightarrow> (ri_role set \<Rightarrow> ri_value_expression) \<Rightarrow> ri_value_expression" where
  "ri_aggregate k e u = ri_aggregate_occ e (u \<circ> ri_mu k e)"

lemma ri_aggregate_Leaf [simp]: "ri_aggregate_occ (RILeaf a) u = u []"
  by (simp add: ri_aggregate_occ_def)
lemma ri_aggregate_Add:
  "ri_aggregate_occ (RIAdd e f) u = RI_Plus (ri_aggregate_occ e (u \<circ> Cons False))
      (ri_aggregate_occ f (u \<circ> Cons True))"
  by (simp add: ri_aggregate_occ_def ri_subst_reindex)
lemma ri_aggregate_Mul:
  "ri_aggregate_occ (RIMul e f) u = RI_Times (ri_aggregate_occ e (u \<circ> Cons False))
      (ri_aggregate_occ f (u \<circ> Cons True))"
  by (simp add: ri_aggregate_occ_def ri_subst_reindex)
lemma ri_aggregate_Neg:
  "ri_aggregate_occ (RINeg e) u = RI_Minus (ri_aggregate_occ e u)"
  by (simp add: ri_aggregate_occ_def)
lemma ri_aggregate_polynomial:
  "ri_aggregate k e u = ri_subst_expr u (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"
  by (simp add: ri_aggregate_def ri_aggregate_occ_def ri_res_expr_def ri_subst_reindex)

lemma ri_aggregate_mobility:
  "ri_aggregate k (ri_rename g e) u = ri_aggregate k e (u \<circ> ri_move k g e)"
proof -
  have "ri_subst_expr u (of_int :: int \<Rightarrow> real) (ri_res_expr k (ri_rename g e)) =
    ri_subst_expr u (of_int :: int \<Rightarrow> real) (ri_reindex (ri_move k g e) (ri_res_expr k e))"
    by (simp only: ri_res_expr_mobility)
  also have "... = ri_subst_expr (u \<circ> ri_move k g e) (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"
    by (rule ri_subst_reindex)
  finally show ?thesis by (simp only: ri_aggregate_polynomial)
qed

end
