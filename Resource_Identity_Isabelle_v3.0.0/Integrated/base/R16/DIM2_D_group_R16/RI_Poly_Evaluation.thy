theory RI_Poly_Evaluation
  imports RI_Poly_Expr
begin

section \<open>Poly Linear\<close>

(* Source theory: RI_Poly_Linear (v1.1.0). Original body follows. *)

text \<open>Finite coefficient maps: any weighted sum factors through the
  coefficient map, even when several monomials are subsequently identified.
  This is a bridge from signed expansion lists to mathematical polynomials.\<close>

definition ri_lcoeff :: "('m \<times> 'c::comm_ring_1) list \<Rightarrow> 'm \<Rightarrow> 'c" where
  "ri_lcoeff xs m = sum_list (map (\<lambda>x. if fst x = m then snd x else 0) xs)"

definition ri_weight :: "('m \<Rightarrow> 'c::comm_ring_1) \<Rightarrow> ('m \<times> 'c) list \<Rightarrow> 'c" where
  "ri_weight w xs = sum_list (map (\<lambda>x. snd x * w (fst x)) xs)"

lemma ri_lcoeff_terms: "ri_lcoeff (ri_terms p) m = ri_coeff p m"
  by (simp only: ri_lcoeff_def ri_coeff_def)
lemma ri_lcoeff_outside:
  assumes "m \<notin> fst ` set xs"
  shows "ri_lcoeff xs m = 0"
  using assms by (induction xs) (auto simp: ri_lcoeff_def)
lemma ri_lcoeff_Nil [simp]: "ri_lcoeff [] m = 0"
  by (simp add: ri_lcoeff_def)
lemma ri_lcoeff_Cons [simp]:
  "ri_lcoeff (x # xs) m = (if fst x = m then snd x else 0) + ri_lcoeff xs m"
  by (simp add: ri_lcoeff_def)
lemma ri_weight_Nil [simp]: "ri_weight w [] = 0"
  by (simp add: ri_weight_def)
lemma ri_weight_Cons [simp]:
  "ri_weight w (x # xs) = snd x * w (fst x) + ri_weight w xs"
  by (simp add: ri_weight_def)
lemma ri_weight_append [simp]:
  "ri_weight w (xs @ ys) = ri_weight w xs + ri_weight w ys"
  by (simp add: ri_weight_def)

lemma ri_weight_group:
  fixes xs :: "('m \<times> 'c::comm_ring_1) list"
  assumes fin: "finite S" and cover: "fst ` set xs \<subseteq> S"
  shows "ri_weight w xs = (\<Sum>m\<in>S. ri_lcoeff xs m * w m)"
  using cover
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have xS: "fst x \<in> S" using Cons.prems by simp
  have sub: "fst ` set xs \<subseteq> S" using Cons.prems by simp
  have step: "ri_weight w xs = (\<Sum>m\<in>S. ri_lcoeff xs m * w m)"
    by (rule Cons.IH[OF sub])
  have delta: "(\<Sum>m\<in>S. (if fst x = m then snd x else 0) * w m) = snd x * w (fst x)"
  proof -
    have "(\<Sum>m\<in>S. (if fst x = m then snd x else 0) * w m) =
          (\<Sum>m\<in>S. if m = fst x then snd x * w (fst x) else 0)"
      by (rule sum.cong[OF refl]) auto
    also have "... = snd x * w (fst x)" using fin xS by simp
    finally show ?thesis .
  qed
  have "(\<Sum>m\<in>S. ri_lcoeff (x # xs) m * w m) =
       (\<Sum>m\<in>S. ((if fst x = m then snd x else 0) * w m + ri_lcoeff xs m * w m))"
    by (rule sum.cong[OF refl]) (simp add: algebra_simps)
  also have "... = snd x * w (fst x) + ri_weight w xs"
    by (simp only: sum.distrib delta step[symmetric])
  finally show ?case by simp
qed

lemma ri_weight_cong_coeff:
  assumes eq: "\<And>m. ri_lcoeff xs m = ri_lcoeff ys m"
  shows "ri_weight w xs = ri_weight w ys"
proof -
  let ?S = "fst ` set xs \<union> fst ` set ys"
  have fin: "finite ?S" by simp
  have lx: "fst ` set xs \<subseteq> ?S" by simp
  have ly: "fst ` set ys \<subseteq> ?S" by simp
  have "ri_weight w xs = (\<Sum>m\<in>?S. ri_lcoeff xs m * w m)"
    by (rule ri_weight_group[OF fin lx])
  also have "... = (\<Sum>m\<in>?S. ri_lcoeff ys m * w m)"
    by (simp only: eq)
  also have "... = ri_weight w ys" by (rule ri_weight_group[OF fin ly, symmetric])
  finally show ?thesis .
qed
lemma ri_poly_eq_weight:
  assumes "ri_poly_eq p q"
  shows "ri_weight w (ri_terms p) = ri_weight w (ri_terms q)"
proof (rule ri_weight_cong_coeff)
  fix m
  show "ri_lcoeff (ri_terms p) m = ri_lcoeff (ri_terms q) m"
    using assms unfolding ri_poly_eq_def by (simp add: ri_lcoeff_terms)
qed

text \<open>Reindex monomials by multiset image, not by an injective
  renaming. Coefficients on a fibre are added, including cancellations.\<close>

definition ri_map_terms where
  "ri_map_terms g xs = map (\<lambda>x. (image_mset g (fst x), snd x)) xs"
lemma ri_map_terms_append [simp]:
  "ri_map_terms g (xs @ ys) = ri_map_terms g xs @ ri_map_terms g ys"
  by (simp add: ri_map_terms_def)
lemma ri_map_terms_product:
  "ri_map_terms g (ri_term_product xs ys) =
   ri_term_product (ri_map_terms g xs) (ri_map_terms g ys)"
  by (induction xs) (simp_all add: ri_map_terms_def map_map comp_def)
lemma ri_terms_reindex:
  "ri_terms (ri_reindex g p) = ri_map_terms g (ri_terms p)"
proof (induction p)
  case (RI_Times p q)
  show ?case by (simp only: ri_reindex.simps ri_terms.simps RI_Times.IH ri_map_terms_product)
qed (simp_all add: ri_map_terms_def map_map comp_def)
lemma ri_lcoeff_map_terms:
  "ri_lcoeff (ri_map_terms g xs) m =
   ri_weight (\<lambda>n. if image_mset g n = m then 1 else 0) xs"
  by (induction xs) (simp_all add: ri_map_terms_def)
lemma ri_coeff_reindex_weight:
  "ri_coeff (ri_reindex g p) m =
   ri_weight (\<lambda>n. if image_mset g n = m then 1 else 0) (ri_terms p)"
  by (simp only: ri_lcoeff_terms[symmetric] ri_terms_reindex ri_lcoeff_map_terms)
lemma ri_poly_eq_reindex:
  assumes eq: "ri_poly_eq p q"
  shows "ri_poly_eq (ri_reindex g p) (ri_reindex g q)"
  unfolding ri_poly_eq_def ri_coeff_reindex_weight
  by (intro allI, rule ri_poly_eq_weight[OF eq])

text \<open>Multiplication respects coefficient equality. The proof uses
  weighted sums twice, without imposing a linear order on monomials.\<close>
lemma ri_weight_scale:
  "ri_weight (\<lambda>m. c * w m) xs = c * ri_weight w xs"
  by (induction xs) (simp_all add: algebra_simps)
lemma ri_weight_product:
  "ri_weight w (ri_term_product xs ys) =
   ri_weight (\<lambda>m. ri_weight (\<lambda>n. w (m + n)) ys) xs"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have one: "ri_weight w (map (\<lambda>y. (fst x + fst y, snd x * snd y)) ys) =
      snd x * ri_weight (\<lambda>n. w (fst x + n)) ys"
    by (induction ys) (simp_all add: algebra_simps)
  show ?case by (simp only: ri_term_product.simps ri_weight_append one Cons.IH ri_weight_Cons)
qed
lemma ri_weight_cong_fun:
  assumes "\<And>m. w m = v m"
  shows "ri_weight w xs = ri_weight v xs"
proof -
  have "w = v" by (rule ext, rule assms)
  then show ?thesis by simp
qed
lemma ri_lcoeff_indicator:
  "ri_lcoeff xs m = ri_weight (\<lambda>n. if n = m then 1 else 0) xs"
  by (induction xs) simp_all
lemma ri_poly_eq_times:
  fixes p p' q q' :: "('v,'c::comm_ring_1) ri_expr"
  assumes p: "ri_poly_eq p p'" and q: "ri_poly_eq q q'"
  shows "ri_poly_eq (RI_Times p q) (RI_Times p' q')"
proof (unfold ri_poly_eq_def, intro allI)
  fix m :: "'v multiset"
  let ?w = "\<lambda>n :: 'v multiset. if n = m then (1 :: 'c) else 0"
  have "ri_coeff (RI_Times p q) m =
      ri_weight (\<lambda>n. ri_weight (\<lambda>k. ?w (n + k)) (ri_terms q)) (ri_terms p)"
    by (simp only: ri_lcoeff_terms[symmetric] ri_terms.simps ri_lcoeff_indicator ri_weight_product)
  also have "... = ri_weight (\<lambda>n. ri_weight (\<lambda>k. ?w (n + k)) (ri_terms q)) (ri_terms p')"
    by (rule ri_poly_eq_weight[OF p])
  also have "... = ri_weight (\<lambda>n. ri_weight (\<lambda>k. ?w (n + k)) (ri_terms q')) (ri_terms p')"
    by (rule ri_weight_cong_fun, rule ri_poly_eq_weight[OF q])
  also have "... = ri_coeff (RI_Times p' q') m"
    by (simp only: ri_lcoeff_terms[symmetric] ri_terms.simps ri_lcoeff_indicator ri_weight_product)
  finally show "ri_coeff (RI_Times p q) m = ri_coeff (RI_Times p' q') m" .
qed
lemma ri_poly_eq_plus:
  "ri_poly_eq p p' \<Longrightarrow> ri_poly_eq q q' \<Longrightarrow>
   ri_poly_eq (RI_Plus p q) (RI_Plus p' q')"
  by (simp add: ri_poly_eq_def)
lemma ri_poly_eq_minus:
  "ri_poly_eq p q \<Longrightarrow> ri_poly_eq (RI_Minus p) (RI_Minus q)"
  by (simp add: ri_poly_eq_def)


section \<open>Poly Evaluation\<close>

(* Source theory: RI_Poly_Evaluation (v1.1.0). Original body follows. *)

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
