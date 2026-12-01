theory RI_Poly_Evaluation
  imports RI_Poly_Linear
begin

text \<open>Evaluation of a monomial is a commutative multiset product.
  No ordering or injectivity of the variable assignment is required.\<close>

definition ri_monomial_eval :: "('v \<Rightarrow> 'c::comm_ring_1) \<Rightarrow> 'v multiset \<Rightarrow> 'c" where
  "ri_monomial_eval u m = prod_mset (image_mset u m)"
lemma ri_monomial_empty [simp]: "ri_monomial_eval u {#} = 1"
  by (simp add: ri_monomial_eval_def)
lemma ri_monomial_single [simp]: "ri_monomial_eval u {#x#} = u x"
  by (simp add: ri_monomial_eval_def)
lemma ri_monomial_add [simp]:
  "ri_monomial_eval u (m + n) = ri_monomial_eval u m * ri_monomial_eval u n"
  by (simp add: ri_monomial_eval_def)
lemma ri_weight_minus:
  "ri_weight w (map (\<lambda>x. (fst x, - snd x)) xs) = - ri_weight w xs"
  by (induction xs) (simp_all add: algebra_simps)
lemma ri_weight_monomial_product:
  "ri_weight (ri_monomial_eval u) (ri_term_product xs ys) =
   ri_weight (ri_monomial_eval u) xs * ri_weight (ri_monomial_eval u) ys"
proof -
  have eq: "ri_weight (\<lambda>n. ri_monomial_eval u (m + n)) ys =
       ri_monomial_eval u m * ri_weight (ri_monomial_eval u) ys" for m
    by (simp only: ri_monomial_add ri_weight_scale)
  have "ri_weight (ri_monomial_eval u) (ri_term_product xs ys) =
    ri_weight (\<lambda>m. ri_monomial_eval u m * ri_weight (ri_monomial_eval u) ys) xs"
    by (simp only: ri_weight_product eq)
  also have "... = ri_weight (\<lambda>m. ri_weight (ri_monomial_eval u) ys * ri_monomial_eval u m) xs"
    by (rule ri_weight_cong_fun, rule mult.commute)
  also have "... = ri_weight (ri_monomial_eval u) ys * ri_weight (ri_monomial_eval u) xs"
    by (rule ri_weight_scale)
  also have "... = ri_weight (ri_monomial_eval u) xs * ri_weight (ri_monomial_eval u) ys"
    by (rule mult.commute)
  finally show ?thesis .
qed
lemma ri_eval_weight:
  "ri_eval u p = ri_weight (ri_monomial_eval u) (ri_terms p)"
  by (induction p) (simp_all add: ri_weight_monomial_product ri_weight_minus)
lemma ri_poly_eq_eval:
  assumes "ri_poly_eq p q"
  shows "ri_eval u p = ri_eval u q"
  unfolding ri_eval_weight by (rule ri_poly_eq_weight[OF assms])

lemma ri_eval_subst_eq:
  assumes "ri_poly_eq p q"
  shows "ri_eval u (ri_subst_expr s id p) = ri_eval u (ri_subst_expr s id q)"
  unfolding ri_eval_subst by (rule ri_poly_eq_eval[OF assms])

end
