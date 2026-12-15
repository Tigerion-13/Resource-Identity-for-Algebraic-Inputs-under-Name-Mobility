theory RI_Static_Typing
  imports RI_Dimensions
    RI_Resource_Polynomial
    RI_Poly_Evaluation
begin

text \<open>FV157 static judgements. Dimension conversion is equality of
  semantic dimensions and needs no separate inference rule. Real literals
  are admissible at every dimension, not just the unit dimension.
  The finite-domain requirement is recorded separately from the syntax rules.\<close>

inductive ri_input_dim :: "'d::ab_group_add ri_nctx \<Rightarrow> ri_input \<Rightarrow> 'd::ab_group_add ri_dim \<Rightarrow> bool" where
  Leaf: "G a = Some (RIValueKind D) \<Longrightarrow> ri_input_dim G (RILeaf a) D"
| Add: "ri_input_dim G e D \<Longrightarrow> ri_input_dim G f D \<Longrightarrow> ri_input_dim G (RIAdd e f) D"
| Mul: "ri_input_dim G e D \<Longrightarrow> ri_input_dim G f E \<Longrightarrow> ri_input_dim G (RIMul e f) (ri_dim_mul D E)"
| Neg: "ri_input_dim G e D \<Longrightarrow> ri_input_dim G (RINeg e) D"

inductive ri_value_adm :: "'d::ab_group_add ri_vctx \<Rightarrow> ri_value_expression \<Rightarrow> 'd::ab_group_add ri_dim \<Rightarrow> bool" where
  Var: "T x = Some D \<Longrightarrow> ri_value_adm T (RI_X x) D"
| Lit: "ri_value_adm T (RI_C r) D"
| Add: "ri_value_adm T v D \<Longrightarrow> ri_value_adm T w D \<Longrightarrow> ri_value_adm T (RI_Plus v w) D"
| Mul: "ri_value_adm T v D \<Longrightarrow> ri_value_adm T w E \<Longrightarrow> ri_value_adm T (RI_Times v w) (ri_dim_mul D E)"
| Neg: "ri_value_adm T v D \<Longrightarrow> ri_value_adm T (RI_Minus v) D"

lemma ri_input_dim_rename:
  assumes dim: "ri_input_dim G e D" and typed: "ri_typed_map G H g"
  shows "ri_input_dim H (ri_rename g e) D"
  using dim typed
proof (induction rule: ri_input_dim.induct)
  case (Leaf G a D)
  have "H (g a) = Some (RIValueKind D)"
    by (rule ri_typed_map_kind[OF Leaf.prems Leaf.hyps])
  then show ?case unfolding ri_rename_Leaf by (rule ri_input_dim.Leaf)
next
  case Add
  show ?case unfolding ri_rename_Add
    by (rule ri_input_dim.Add[OF Add.IH(1)[OF Add.prems] Add.IH(2)[OF Add.prems]])
next
  case Mul
  show ?case unfolding ri_rename_Mul
    by (rule ri_input_dim.Mul[OF Mul.IH(1)[OF Mul.prems] Mul.IH(2)[OF Mul.prems]])
next
  case Neg
  show ?case unfolding ri_rename_Neg
    by (rule ri_input_dim.Neg[OF Neg.IH[OF Neg.prems]])
qed

inductive_cases ri_input_dim_LeafE: "ri_input_dim G (RILeaf a) D"
inductive_cases ri_input_dim_AddE: "ri_input_dim G (RIAdd e f) D"
inductive_cases ri_input_dim_MulE: "ri_input_dim G (RIMul e f) D"
inductive_cases ri_input_dim_NegE: "ri_input_dim G (RINeg e) D"

lemma ri_input_dim_unique:
  assumes d: "ri_input_dim G e D" and e: "ri_input_dim G e E"
  shows "D = E"
  using d e
proof (induction arbitrary: E rule: ri_input_dim.induct)
  case (Leaf G a D)
  from Leaf.prems have "G a = Some (RIValueKind E)" by (elim ri_input_dim_LeafE) assumption
  with Leaf.hyps show ?case by simp
next
  case (Add G e D f)
  from Add.prems have "ri_input_dim G e E" by (elim ri_input_dim_AddE) assumption
  then show ?case by (rule Add.IH(1))
next
  case (Mul G e D f F)
  from Mul.prems obtain D' F' where d: "ri_input_dim G e D'" and f: "ri_input_dim G f F'"
    and E: "E = ri_dim_mul D' F'" by (elim ri_input_dim_MulE) blast
  have dd: "D = D'" by (rule Mul.IH(1)[OF d])
  have ff: "F = F'" by (rule Mul.IH(2)[OF f])
  show ?case by (simp only: E dd ff)
next
  case (Neg G e D)
  from Neg.prems have "ri_input_dim G e E" by (elim ri_input_dim_NegE) assumption
  then show ?case by (rule Neg.IH)
qed

lemma ri_input_role_kind:
  assumes d: "ri_input_dim G e D" and p: "p \<in> ri_roles e"
  shows "\<exists>E. G (ri_incidence e p) = Some (RIValueKind E)"
  using d p
proof (induction arbitrary: p rule: ri_input_dim.induct)
  case (Leaf G a D)
  have p: "p = []" using Leaf.prems by simp
  show ?case unfolding p ri_incidence_Leaf using Leaf.hyps by blast
next
  case (Add G e D f)
  from Add.prems have split: "p \<in> Cons False ` ri_roles e \<union> Cons True ` ri_roles f" by simp
  then show ?case
  proof (rule UnE)
    assume "p \<in> Cons False ` ri_roles e"
    then obtain q where q: "q \<in> ri_roles e" and p: "p = False # q" by blast
    show ?thesis unfolding p ri_incidence_Add_left[OF q] by (rule Add.IH(1)[OF q])
  next
    assume "p \<in> Cons True ` ri_roles f"
    then obtain q where q: "q \<in> ri_roles f" and p: "p = True # q" by blast
    show ?thesis unfolding p ri_incidence_Add_right[OF q] by (rule Add.IH(2)[OF q])
  qed
next
  case (Mul G e D f E)
  from Mul.prems have split: "p \<in> Cons False ` ri_roles e \<union> Cons True ` ri_roles f" by simp
  then show ?case
  proof (rule UnE)
    assume "p \<in> Cons False ` ri_roles e"
    then obtain q where q: "q \<in> ri_roles e" and p: "p = False # q" by blast
    show ?thesis unfolding p ri_incidence_Mul_left[OF q] by (rule Mul.IH(1)[OF q])
  next
    assume "p \<in> Cons True ` ri_roles f"
    then obtain q where q: "q \<in> ri_roles f" and p: "p = True # q" by blast
    show ?thesis unfolding p ri_incidence_Mul_right[OF q] by (rule Mul.IH(2)[OF q])
  qed
next
  case (Neg G e D)
  have p: "p \<in> ri_roles e" using Neg.prems by simp
  show ?case unfolding ri_incidence_Neg by (rule Neg.IH[OF p])
qed

lemma ri_value_vars_declared:
  assumes adm: "ri_value_adm T v D"
  shows "ri_expr_vars v \<subseteq> dom T"
  using adm by (induction rule: ri_value_adm.induct) auto

definition ri_typed_vsubst :: "'d::ab_group_add ri_vctx \<Rightarrow> 'd::ab_group_add ri_vctx \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> bool" where
  "ri_typed_vsubst T U s \<longleftrightarrow> finite (dom T) \<and> finite (dom U) \<and>
    (\<forall>x D. T x = Some D \<longrightarrow> ri_value_adm U (s x) D)"
lemma ri_typed_vsubst_at:
  "ri_typed_vsubst T U s \<Longrightarrow> T x = Some D \<Longrightarrow> ri_value_adm U (s x) D"
  unfolding ri_typed_vsubst_def by blast
lemma ri_value_adm_subst:
  assumes adm: "ri_value_adm T v D" and subst: "ri_typed_vsubst T U s"
  shows "ri_value_adm U (ri_subst_expr s id v) D"
  using adm subst
proof (induction rule: ri_value_adm.induct)
  case (Var T x D)
  have "ri_value_adm U (s x) D" by (rule ri_typed_vsubst_at[OF Var.prems Var.hyps])
  then show ?case by simp
next
  case Lit
  show ?case unfolding ri_subst_expr.simps id_apply by (rule ri_value_adm.Lit)
next
  case Add
  show ?case unfolding ri_subst_expr.simps
    by (rule ri_value_adm.Add[OF Add.IH(1)[OF Add.prems] Add.IH(2)[OF Add.prems]])
next
  case Mul
  show ?case unfolding ri_subst_expr.simps
    by (rule ri_value_adm.Mul[OF Mul.IH(1)[OF Mul.prems] Mul.IH(2)[OF Mul.prems]])
next
  case Neg
  show ?case unfolding ri_subst_expr.simps
    by (rule ri_value_adm.Neg[OF Neg.IH[OF Neg.prems]])
qed
lemma ri_typed_vsubst_comp:
  assumes s: "ri_typed_vsubst T U s" and t: "ri_typed_vsubst U W t"
  shows "ri_typed_vsubst T W (\<lambda>x. ri_subst_expr t id (s x))"
  using s t ri_value_adm_subst[OF _ t] unfolding ri_typed_vsubst_def by blast
lemma ri_closing_closed:
  assumes "ri_value_adm T v D" and "ri_typed_vsubst T Map.empty s"
  shows "ri_expr_vars (ri_subst_expr s id v) = {}"
proof -
  have adm: "ri_value_adm Map.empty (ri_subst_expr s id v) D"
    by (rule ri_value_adm_subst[OF assms])
  from ri_value_vars_declared[OF adm] show ?thesis by simp
qed

end
