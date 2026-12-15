theory RI_Poly_Expr
  imports RI_Atoms
    "HOL-Library.Multiset"
begin

text \<open>Binder-free polynomial expressions, with arbitrary variable and
  coefficient types. The formal polynomial is the finite coefficient map
  on commutative monomials. Expression equality is NOT polynomial equality.
  The nominal action on future value-bearing processes is not defined here.\<close>

datatype ('v,'c) ri_expr =
    RI_X 'v
  | RI_C 'c
  | RI_Plus "('v,'c) ri_expr" "('v,'c) ri_expr"
  | RI_Times "('v,'c) ri_expr" "('v,'c) ri_expr"
  | RI_Minus "('v,'c) ri_expr"

fun ri_expr_vars :: "('v,'c) ri_expr \<Rightarrow> 'v set" where
  "ri_expr_vars (RI_X x) = {x}"
| "ri_expr_vars (RI_C c) = {}"
| "ri_expr_vars (RI_Plus p q) = ri_expr_vars p \<union> ri_expr_vars q"
| "ri_expr_vars (RI_Times p q) = ri_expr_vars p \<union> ri_expr_vars q"
| "ri_expr_vars (RI_Minus p) = ri_expr_vars p"

lemma ri_expr_vars_finite [simp]: "finite (ri_expr_vars p)"
  by (induction p) simp_all

fun ri_reindex :: "('v \<Rightarrow> 'w) \<Rightarrow> ('v,'c) ri_expr \<Rightarrow> ('w,'c) ri_expr" where
  "ri_reindex g (RI_X x) = RI_X (g x)"
| "ri_reindex g (RI_C c) = RI_C c"
| "ri_reindex g (RI_Plus p q) = RI_Plus (ri_reindex g p) (ri_reindex g q)"
| "ri_reindex g (RI_Times p q) = RI_Times (ri_reindex g p) (ri_reindex g q)"
| "ri_reindex g (RI_Minus p) = RI_Minus (ri_reindex g p)"

lemma ri_reindex_id [simp]: "ri_reindex id p = p"
  by (induction p) simp_all
lemma ri_reindex_comp: "ri_reindex h (ri_reindex g p) = ri_reindex (h \<circ> g) p"
  by (induction p) simp_all
lemma ri_reindex_vars: "ri_expr_vars (ri_reindex g p) = g ` ri_expr_vars p"
  by (induction p) (simp_all add: image_Un)
lemma ri_reindex_cong:
  assumes "\<And>x. x \<in> ri_expr_vars p \<Longrightarrow> g x = h x"
  shows "ri_reindex g p = ri_reindex h p"
  using assms by (induction p) auto

fun ri_subst_expr :: "('v \<Rightarrow> ('w,'d) ri_expr) \<Rightarrow> ('c \<Rightarrow> 'd) \<Rightarrow> ('v,'c) ri_expr \<Rightarrow> ('w,'d) ri_expr" where
  "ri_subst_expr s c (RI_X x) = s x"
| "ri_subst_expr s c (RI_C a) = RI_C (c a)"
| "ri_subst_expr s c (RI_Plus p q) = RI_Plus (ri_subst_expr s c p) (ri_subst_expr s c q)"
| "ri_subst_expr s c (RI_Times p q) = RI_Times (ri_subst_expr s c p) (ri_subst_expr s c q)"
| "ri_subst_expr s c (RI_Minus p) = RI_Minus (ri_subst_expr s c p)"

lemma ri_subst_reindex:
  "ri_subst_expr s c (ri_reindex g p) = ri_subst_expr (s \<circ> g) c p"
  by (induction p) simp_all
lemma ri_subst_comp:
  "ri_subst_expr t d (ri_subst_expr s c p) =
   ri_subst_expr (\<lambda>x. ri_subst_expr t d (s x)) (d \<circ> c) p"
  by (induction p) simp_all

fun ri_eval :: "('v \<Rightarrow> 'c::comm_ring_1) \<Rightarrow> ('v,'c) ri_expr \<Rightarrow> 'c" where
  "ri_eval u (RI_X x) = u x"
| "ri_eval u (RI_C c) = c"
| "ri_eval u (RI_Plus p q) = ri_eval u p + ri_eval u q"
| "ri_eval u (RI_Times p q) = ri_eval u p * ri_eval u q"
| "ri_eval u (RI_Minus p) = - ri_eval u p"

lemma ri_eval_reindex: "ri_eval u (ri_reindex g p) = ri_eval (u \<circ> g) p"
  by (induction p) simp_all
lemma ri_eval_subst: "ri_eval u (ri_subst_expr s id p) = ri_eval (\<lambda>x. ri_eval u (s x)) p"
  by (induction p) simp_all
lemma ri_eval_cong:
  assumes "\<And>x. x \<in> ri_expr_vars p \<Longrightarrow> u x = v x"
  shows "ri_eval u p = ri_eval v p"
  using assms by (induction p) auto

text \<open>Expansion retains signed terms; their monomials are multisets,
  so that multiplication is commutative at coefficient level.\<close>

fun ri_term_product :: "('v multiset \<times> 'c::comm_ring_1) list \<Rightarrow>
    ('v multiset \<times> 'c) list \<Rightarrow> ('v multiset \<times> 'c) list" where
  "ri_term_product [] ys = []"
| "ri_term_product (x # xs) ys =
    map (\<lambda>y. (fst x + fst y, snd x * snd y)) ys @ ri_term_product xs ys"

fun ri_terms :: "('v,'c::comm_ring_1) ri_expr \<Rightarrow> ('v multiset \<times> 'c) list" where
  "ri_terms (RI_X x) = [({#x#},1)]"
| "ri_terms (RI_C c) = [({#},c)]"
| "ri_terms (RI_Plus p q) = ri_terms p @ ri_terms q"
| "ri_terms (RI_Times p q) = ri_term_product (ri_terms p) (ri_terms q)"
| "ri_terms (RI_Minus p) = map (\<lambda>x. (fst x, - snd x)) (ri_terms p)"

definition ri_coeff :: "('v,'c::comm_ring_1) ri_expr \<Rightarrow> 'v multiset \<Rightarrow> 'c" where
  "ri_coeff p m = sum_list (map (\<lambda>x. if fst x = m then snd x else 0) (ri_terms p))"

definition ri_poly_eq :: "('v,'c::comm_ring_1) ri_expr \<Rightarrow> ('v,'c) ri_expr \<Rightarrow> bool" where
  "ri_poly_eq p q \<longleftrightarrow> (\<forall>m. ri_coeff p m = ri_coeff q m)"

text \<open>Explicitly share the monomial and coefficient type variables
  between the list and the queried monomial. The list lemmas do not
  introduce locally unrelated polymorphic types.\<close>
lemma ri_coeff_list_outside:
  fixes xs :: "('v multiset \<times> 'c::comm_ring_1) list"
    and m :: "'v multiset"
  assumes "m \<notin> fst ` set xs"
  shows "sum_list (map (\<lambda>x. if fst x = m then snd x else 0) xs) = 0"
  using assms
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  have ne: "fst x \<noteq> m" using Cons.prems by auto
  have rest: "m \<notin> fst ` set xs" using Cons.prems by simp
  have zero: "sum_list (map (\<lambda>x. if fst x = m then snd x else 0) xs) = 0"
    by (rule Cons.IH[OF rest])
  show ?case by (simp add: ne zero)
qed

lemma ri_coeff_outside:
  assumes "m \<notin> fst ` set (ri_terms p)"
  shows "ri_coeff p m = 0"
  unfolding ri_coeff_def by (rule ri_coeff_list_outside[OF assms])
lemma ri_coeff_finite: "finite {m. ri_coeff p m \<noteq> 0}"
proof -
  have sub: "{m. ri_coeff p m \<noteq> 0} \<subseteq> fst ` set (ri_terms p)"
    using ri_coeff_outside by blast
  show ?thesis by (rule finite_subset[OF sub]) simp
qed
lemma ri_coeff_plus [simp]: "ri_coeff (RI_Plus p q) m = ri_coeff p m + ri_coeff q m"
  by (simp add: ri_coeff_def)
lemma ri_coeff_list_minus:
  fixes xs :: "('v multiset \<times> 'c::comm_ring_1) list"
    and m :: "'v multiset"
  shows "sum_list (map (\<lambda>x. if fst x = m then snd x else 0)
          (map (\<lambda>x. (fst x, - snd x)) xs)) =
       - sum_list (map (\<lambda>x. if fst x = m then snd x else 0) xs)"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "fst x = m")
    case True
    show ?thesis using True Cons.IH by (simp add: algebra_simps)
  next
    case False
    show ?thesis using False Cons.IH by simp
  qed
qed

lemma ri_coeff_minus [simp]: "ri_coeff (RI_Minus p) m = - ri_coeff p m"
  by (simp only: ri_coeff_def ri_terms.simps ri_coeff_list_minus)
lemma ri_coeff_var [simp]:
  "ri_coeff (RI_X x) m = (if m = {#x#} then 1 else 0)"
  by (auto simp: ri_coeff_def)
lemma ri_poly_eq_refl [simp]: "ri_poly_eq p p" by (simp add: ri_poly_eq_def)
lemma ri_poly_eq_sym: "ri_poly_eq p q \<Longrightarrow> ri_poly_eq q p" by (simp add: ri_poly_eq_def)
lemma ri_poly_eq_trans: "ri_poly_eq p q \<Longrightarrow> ri_poly_eq q r \<Longrightarrow> ri_poly_eq p r"
  unfolding ri_poly_eq_def by simp
lemma ri_coeff_zero [simp]: "ri_coeff (RI_C 0) m = 0"
  by (simp add: ri_coeff_def)
lemma ri_poly_cancel: "ri_poly_eq (RI_Plus p (RI_Minus p)) (RI_C 0)"
  unfolding ri_poly_eq_def by simp

end
