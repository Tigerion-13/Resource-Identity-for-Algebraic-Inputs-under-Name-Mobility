theory RI_Nominal_Static
  imports RI_Value_Equality
begin

text \<open>FV157 static nominal layer. Coefficients and semantic dimensions
  are data, not atoms. The action on expressions moves only variable labels.
  In particular this is the existing expression type, not a new syntax or
  an identification of syntax with polynomial equality.\<close>

instantiation ri_dim :: (type) pt
begin
  definition "p \<bullet> (D :: 'a ri_dim) = D"
  instance by standard (simp_all add: permute_ri_dim_def)
end
instance ri_dim :: (type) pure
  by standard (rule permute_ri_dim_def)

instantiation ri_kind :: (type) pt
begin
  definition "p \<bullet> (K :: 'a ri_kind) = K"
  instance by standard (simp_all add: permute_ri_kind_def)
end
instance ri_kind :: (type) pure
  by standard (rule permute_ri_kind_def)

instantiation ri_expr :: (pt,type) pt
begin
  definition "p \<bullet> (v :: ('a,'b) ri_expr) = ri_reindex (\<lambda>x. p \<bullet> x) v"
  instance
  proof
    fix v :: "('a,'b) ri_expr"
    show "0 \<bullet> v = v" by (induction v) (simp_all add: permute_ri_expr_def)
  next
    fix p q :: perm and v :: "('a,'b) ri_expr"
    show "(p + q) \<bullet> v = p \<bullet> (q \<bullet> v)"
      by (induction v) (simp_all add: permute_ri_expr_def)
  qed
end

lemma ri_expr_perm [simp]:
  "p \<bullet> RI_X x = RI_X (p \<bullet> x)"
  "p \<bullet> RI_C c = RI_C c"
  "p \<bullet> RI_Plus v w = RI_Plus (p \<bullet> v) (p \<bullet> w)"
  "p \<bullet> RI_Times v w = RI_Times (p \<bullet> v) (p \<bullet> w)"
  "p \<bullet> RI_Minus v = RI_Minus (p \<bullet> v)"
  by (simp_all add: permute_ri_expr_def)

lemma ri_expr_supp_simps [simp]:
  "supp (RI_X x :: ('a::pt,'b) ri_expr) = supp x"
  "supp (RI_C c :: ('a,'b) ri_expr) = {}"
  "supp (RI_Plus v w :: ('a,'b) ri_expr) = supp v \<union> supp w"
  "supp (RI_Times v w :: ('a,'b) ri_expr) = supp v \<union> supp w"
  "supp (RI_Minus v :: ('a,'b) ri_expr) = supp v"
  by (simp_all add: supp_def Collect_imp_eq Collect_neg_eq)

instance ri_expr :: (fs,type) fs
proof
  fix v :: "('a,'b) ri_expr"
  show "finite (supp v)" by (induction v) (simp_all add: finite_supp)
qed

lemma ri_value_support:
  fixes v :: ri_value_expression
  shows "supp v = atom ` ri_expr_vars v"
  by (induction v) (simp_all add: supp_at_base image_Un)

lemma ri_value_fresh:
  fixes v :: ri_value_expression
  shows "a \<sharp> v \<longleftrightarrow> a \<notin> atom ` ri_expr_vars v"
  by (simp only: fresh_def ri_value_support)

lemma ri_value_perm_reindex:
  fixes v :: ri_value_expression
  shows "p \<bullet> v = ri_reindex (\<lambda>x. p \<bullet> x) v"
  by (rule permute_ri_expr_def)

lemma ri_value_poly_perm:
  fixes v w :: ri_value_expression
  assumes "ri_poly_eq v w"
  shows "ri_poly_eq (p \<bullet> v) (p \<bullet> w)"
  unfolding ri_value_perm_reindex by (rule ri_poly_eq_reindex[OF assms])

text \<open>Context action is the existing Nominal2 function action. A
  permutation transports the domain and leaves the kind/dimension intact.
  The finite-domain condition is still a premise, not a property of all HOL
  functions.\<close>

lemma ri_ctx_perm_at:
  fixes C :: "'a::pt \<Rightarrow> 'b::pure option"
  shows "(p \<bullet> C) (p \<bullet> x) = C x"
  using permute_fun_app_eq[of p C x] by (simp add: permute_pure)

lemma ri_ctx_perm_dom:
  fixes C :: "'a::pt \<Rightarrow> 'b::pure option"
  shows "dom (p \<bullet> C) = (\<lambda>x. p \<bullet> x) ` dom C"
proof (rule set_eqI)
  fix x :: 'a
  have at: "(p \<bullet> C) x = C ((-p) \<bullet> x)"
    by (simp add: permute_fun_def permute_pure)
  show "(x \<in> dom (p \<bullet> C)) = (x \<in> (\<lambda>x. p \<bullet> x) ` dom C)"
  proof
    assume hx: "x \<in> dom (p \<bullet> C)"
    have mem: "(-p) \<bullet> x \<in> dom C" using hx by (simp add: dom_def at)
    have "p \<bullet> ((-p) \<bullet> x) \<in> (\<lambda>x. p \<bullet> x) ` dom C"
      by (rule imageI[OF mem])
    then show "x \<in> (\<lambda>x. p \<bullet> x) ` dom C" by simp
  next
    assume "x \<in> (\<lambda>x. p \<bullet> x) ` dom C"
    then obtain y where y: "y \<in> dom C" and x: "x = p \<bullet> y" by (elim imageE) auto
    show "x \<in> dom (p \<bullet> C)" unfolding x using y by (simp add: dom_def ri_ctx_perm_at)
  qed
qed

lemma ri_ctx_perm_finite:
  fixes C :: "'a::pt \<Rightarrow> 'b::pure option"
  assumes "finite (dom C)"
  shows "finite (dom (p \<bullet> C))"
  unfolding ri_ctx_perm_dom by (rule finite_imageI[OF assms])

lemma ri_ctx_support_bound:
  fixes C :: "'a::at_base \<Rightarrow> 'b::pure option"
  assumes fin: "finite (dom C)"
  shows "supp C \<subseteq> atom ` dom C"
proof (rule supp_is_subset)
  show "atom ` dom C supports C"
    unfolding supports_def
  proof (intro allI impI)
    fix a b :: atom
    assume h: "a \<notin> atom ` dom C \<and> b \<notin> atom ` dom C"
    let ?p = "(a \<rightleftharpoons> b)"
    show "?p \<bullet> C = C"
    proof (rule ext)
      fix x :: 'a
      have at: "(?p \<bullet> C) x = C (?p \<bullet> x)"
        by (simp add: permute_fun_def permute_pure)
      show "(?p \<bullet> C) x = C x"
      proof (cases "x \<in> dom C")
        case True
        have fr: "a \<sharp> x" "b \<sharp> x"
          using h True by (auto simp: fresh_def supp_at_base)
        show ?thesis unfolding at by (simp only: swap_fresh_fresh[OF fr])
      next
        case False
        have moved: "?p \<bullet> x \<notin> dom C"
        proof
          assume mem: "?p \<bullet> x \<in> dom C"
          have fr: "a \<sharp> (?p \<bullet> x)" "b \<sharp> (?p \<bullet> x)"
            using h mem by (auto simp: fresh_def supp_at_base)
          have "?p \<bullet> (?p \<bullet> x) = ?p \<bullet> x" by (rule swap_fresh_fresh[OF fr])
          then have "x = ?p \<bullet> x" by simp
          with mem False show False by simp
        qed
        show ?thesis unfolding at using False moved by (simp add: dom_def)
      qed
    qed
  qed
  show "finite (atom ` dom C)" by (rule finite_imageI[OF fin])
qed

lemma ri_ctx_supp_finite:
  fixes C :: "'a::at_base \<Rightarrow> 'b::pure option"
  assumes "finite (dom C)"
  shows "finite (supp C)"
  by (rule finite_subset[OF ri_ctx_support_bound[OF assms] finite_imageI[OF assms]])

end
