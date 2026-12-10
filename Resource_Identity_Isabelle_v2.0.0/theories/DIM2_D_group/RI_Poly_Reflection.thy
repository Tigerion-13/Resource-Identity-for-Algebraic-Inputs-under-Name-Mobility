theory RI_Poly_Reflection
  imports RI_Integer_Grid
    "HOL.Real"
begin

text \<open>Reflection from integer evaluations, and the substitution theorem
  for formal coefficient equality. These conclusions are over integral
  domains of characteristic zero; in particular they cover FV157's integer
  resource polynomials and real value polynomials.\<close>

lemma ri_poly_eq_grid_iff:
  fixes p q :: "('v,'c::{idom,ring_char_0}) ri_expr"
  shows "ri_poly_eq p q \<longleftrightarrow>
     (\<forall>u :: 'v \<Rightarrow> int. ri_eval (\<lambda>a. of_int (u a)) p = ri_eval (\<lambda>a. of_int (u a)) q)"
proof
  assume eq: "ri_poly_eq p q"
  show "\<forall>u :: 'v \<Rightarrow> int. ri_eval (\<lambda>a. of_int (u a)) p = ri_eval (\<lambda>a. of_int (u a)) q"
    by (intro allI, rule ri_poly_eq_eval[OF eq])
next
  assume grid: "\<forall>u :: 'v \<Rightarrow> int. ri_eval (\<lambda>a. of_int (u a)) p = ri_eval (\<lambda>a. of_int (u a)) q"
  show "ri_poly_eq p q"
  proof (rule ccontr)
    assume neq: "\<not> ri_poly_eq p q"
    have nz: "\<not> ri_poly_eq (RI_Plus p (RI_Minus q)) (RI_C 0)"
      using neq by (simp add: ri_poly_eq_def)
    from ri_integer_grid_nonzero[OF nz] obtain u :: "'v \<Rightarrow> int" where
      diff: "ri_eval (\<lambda>a. of_int (u a)) (RI_Plus p (RI_Minus q)) \<noteq> 0" by blast
    have "ri_eval (\<lambda>a. of_int (u a)) p = ri_eval (\<lambda>a. of_int (u a)) q" using grid by blast
    with diff show False by simp
  qed
qed

lemma ri_poly_eq_eval_iff:
  fixes p q :: "('v,'c::{idom,ring_char_0}) ri_expr"
  shows "ri_poly_eq p q \<longleftrightarrow> (\<forall>u. ri_eval u p = ri_eval u q)"
proof
  assume eq: "ri_poly_eq p q"
  show "\<forall>u. ri_eval u p = ri_eval u q" by (intro allI, rule ri_poly_eq_eval[OF eq])
next
  assume eq: "\<forall>u. ri_eval u p = ri_eval u q"
  show "ri_poly_eq p q" unfolding ri_poly_eq_grid_iff using eq by blast
qed

lemma ri_poly_eq_subst:
  fixes p q :: "('v,'c::{idom,ring_char_0}) ri_expr"
  assumes eq: "ri_poly_eq p q"
  shows "ri_poly_eq (ri_subst_expr s id p) (ri_subst_expr s id q)"
  unfolding ri_poly_eq_eval_iff
  by (intro allI, rule ri_eval_subst_eq[OF eq])

text \<open>Changing coefficient ring from int to real is also justified at
  coefficient level. This is needed for the resource-to-value aggregation
  equation, not just for substitution within the real value language.\<close>

definition ri_realify :: "('v,int) ri_expr \<Rightarrow> ('v,real) ri_expr" where
  "ri_realify p = ri_subst_expr RI_X of_int p"

lemma ri_realify_grid:
  fixes p :: "('v,int) ri_expr" and u :: "'v \<Rightarrow> int"
  shows "ri_eval (\<lambda>a. of_int (u a)) (ri_realify p) = of_int (ri_eval u p)"
  unfolding ri_realify_def
  by (induction p)
     (simp_all only: ri_subst_expr.simps ri_eval.simps
       of_int_add of_int_mult of_int_minus)

lemma ri_realify_eq:
  fixes p q :: "('v,int) ri_expr"
  assumes eq: "ri_poly_eq p q"
  shows "ri_poly_eq (ri_realify p) (ri_realify q)"
proof -
  have grid: "\<forall>u :: 'v \<Rightarrow> int.
    ri_eval (\<lambda>a. of_int (u a)) (ri_realify p) =
    ri_eval (\<lambda>a. of_int (u a)) (ri_realify q)"
  proof (rule allI)
    fix u :: "'v \<Rightarrow> int"
    have int_eq: "ri_eval u p = ri_eval u q"
      by (rule ri_poly_eq_eval[OF eq])
    have real_eq: "(of_int (ri_eval u p) :: real) = of_int (ri_eval u q)"
      by (rule arg_cong[OF int_eq])
    have left: "ri_eval (\<lambda>a. of_int (u a)) (ri_realify p) =
        of_int (ri_eval u p)"
      by (rule ri_realify_grid)
    have right: "ri_eval (\<lambda>a. of_int (u a)) (ri_realify q) =
        of_int (ri_eval u q)"
      by (rule ri_realify_grid)
    show "ri_eval (\<lambda>a. of_int (u a)) (ri_realify p) =
        ri_eval (\<lambda>a. of_int (u a)) (ri_realify q)"
      by (rule trans[OF left trans[OF real_eq right[symmetric]]])
  qed
  have reflect: "ri_poly_eq (ri_realify p) (ri_realify q) \<longleftrightarrow>
    (\<forall>u :: 'v \<Rightarrow> int.
      ri_eval (\<lambda>a. of_int (u a)) (ri_realify p) =
      ri_eval (\<lambda>a. of_int (u a)) (ri_realify q))"
    by (rule ri_poly_eq_grid_iff)
  show ?thesis by (rule iffD2[OF reflect grid])
qed

lemma ri_realify_subst:
  fixes p :: "('v,int) ri_expr" and s :: "'v \<Rightarrow> ('w,real) ri_expr"
  shows "ri_subst_expr s id (ri_realify p) = ri_subst_expr s of_int p"
proof -
  have variable_map: "(\<lambda>x. ri_subst_expr s id (RI_X x :: ('v,real) ri_expr)) = s"
  proof (rule ext)
    fix x :: 'v
    show "ri_subst_expr s id (RI_X x :: ('v,real) ri_expr) = s x"
      by (rule ri_subst_expr.simps(1))
  qed
  have coefficient_map: "(id :: real \<Rightarrow> real) \<circ> (of_int :: int \<Rightarrow> real) = of_int"
    by (rule ext) (simp only: comp_apply id_apply)
  have composed:
    "ri_subst_expr s id (ri_subst_expr RI_X (of_int :: int \<Rightarrow> real) p) =
      ri_subst_expr (\<lambda>x. ri_subst_expr s id (RI_X x :: ('v,real) ri_expr))
        ((id :: real \<Rightarrow> real) \<circ> (of_int :: int \<Rightarrow> real)) p"
    by (rule ri_subst_comp)
  show ?thesis unfolding ri_realify_def
    by (rule composed[unfolded variable_map coefficient_map])
qed

lemma ri_poly_eq_int_real_subst:
  fixes p q :: "('v,int) ri_expr" and s :: "'v \<Rightarrow> ('w,real) ri_expr"
  assumes eq: "ri_poly_eq p q"
  shows "ri_poly_eq (ri_subst_expr s of_int p) (ri_subst_expr s of_int q)"
proof -
  have cast: "ri_poly_eq (ri_realify p) (ri_realify q)"
    by (rule ri_realify_eq[OF eq])
  have step: "ri_poly_eq (ri_subst_expr s id (ri_realify p)) (ri_subst_expr s id (ri_realify q))"
    by (rule ri_poly_eq_subst[OF cast, where s = s])
  have left: "ri_subst_expr s id (ri_realify p) = ri_subst_expr s of_int p"
    by (rule ri_realify_subst)
  have right: "ri_subst_expr s id (ri_realify q) = ri_subst_expr s of_int q"
    by (rule ri_realify_subst)
  show ?thesis by (rule step[unfolded left right])
qed

lemma ri_expr_family_grid:
  fixes P :: "('v,'c::{idom,ring_char_0}) ri_expr set"
  assumes fin: "finite P"
      and nz: "\<And>p. p \<in> P \<Longrightarrow> \<not> ri_poly_eq p (RI_C 0)"
  shows "\<exists>u :: 'v \<Rightarrow> int. \<forall>p\<in>P. ri_eval (\<lambda>a. of_int (u a)) p \<noteq> 0"
proof -
  have fin': "finite (ri_terms ` P)" using fin by simp
  have nz': "\<exists>m. ri_lcoeff xs m \<noteq> 0" if "xs \<in> ri_terms ` P" for xs
  proof -
    from that obtain p where p: "p \<in> P" and xs: "xs = ri_terms p" by blast
    show ?thesis using nz[OF p] unfolding xs ri_lcoeff_terms ri_poly_eq_def by simp
  qed
  from ri_grid_family[OF fin' nz'] obtain u :: "'v \<Rightarrow> int" where
    u: "\<forall>xs\<in>ri_terms ` P. ri_weight (ri_monomial_eval (\<lambda>a. of_int (u a))) xs \<noteq> 0" by blast
  show ?thesis
  proof (rule exI[of _ u], intro ballI)
    fix p assume p: "p \<in> P"
    have mem: "ri_terms p \<in> ri_terms ` P" by (rule imageI[OF p])
    show "ri_eval (\<lambda>a. of_int (u a)) p \<noteq> 0" unfolding ri_eval_weight using u mem by blast
  qed
qed

lemma ri_nonzero_times:
  fixes p q :: "('v,'c::{idom,ring_char_0}) ri_expr"
  assumes p: "\<not> ri_poly_eq p (RI_C 0)" and q: "\<not> ri_poly_eq q (RI_C 0)"
  shows "\<not> ri_poly_eq (RI_Times p q) (RI_C 0)"
proof
  assume zero: "ri_poly_eq (RI_Times p q) (RI_C 0)"
  have fin: "finite {p,q}" by simp
  have nz: "\<not> ri_poly_eq r (RI_C 0)" if "r \<in> {p,q}" for r using that p q by auto
  from ri_expr_family_grid[OF fin nz] obtain u :: "'v \<Rightarrow> int" where
    u: "\<forall>r\<in>{p,q}. ri_eval (\<lambda>a. of_int (u a)) r \<noteq> 0" by blast
  have prod: "ri_eval (\<lambda>a. of_int (u a)) (RI_Times p q) \<noteq> 0" using u by simp
  have "ri_eval (\<lambda>a. of_int (u a)) (RI_Times p q) =
        ri_eval (\<lambda>a. of_int (u a)) (RI_C 0)" by (rule ri_poly_eq_eval[OF zero])
  with prod show False by simp
qed

fun ri_expr_product :: "('v,'c::one) ri_expr list \<Rightarrow> ('v,'c) ri_expr" where
  "ri_expr_product [] = RI_C 1"
| "ri_expr_product (p # ps) = RI_Times p (ri_expr_product ps)"

lemma ri_nonzero_product:
  fixes ps :: "('v,'c::{idom,ring_char_0}) ri_expr list"
  assumes nz: "\<And>p. p \<in> set ps \<Longrightarrow> \<not> ri_poly_eq p (RI_C 0)"
  shows "\<not> ri_poly_eq (ri_expr_product ps) (RI_C 0)"
  using nz
proof (induction ps)
  case Nil
  show ?case
  proof
    assume eq: "ri_poly_eq (ri_expr_product ([] :: ('v,'c) ri_expr list)) (RI_C 0)"
    have ev: "ri_eval (\<lambda>_ :: 'v. 0 :: 'c) (ri_expr_product []) =
          ri_eval (\<lambda>_ :: 'v. 0 :: 'c) (RI_C 0)"
      by (rule ri_poly_eq_eval[OF eq])
    then show False by simp
  qed
next
  case (Cons p ps)
  have p: "\<not> ri_poly_eq p (RI_C 0)" by (rule Cons.prems) simp
  have rest: "\<not> ri_poly_eq (ri_expr_product ps) (RI_C 0)"
  proof (rule Cons.IH)
    fix r assume "r \<in> set ps"
    then have "r \<in> set (p # ps)" by simp
    then show "\<not> ri_poly_eq r (RI_C 0)" by (rule Cons.prems)
  qed
  show ?case unfolding ri_expr_product.simps by (rule ri_nonzero_times[OF p rest])
qed

text \<open>The arithmetic step for FV157 Theorem 1: separate one polynomial
  from every member of a finite family of distinct polynomials at a single
  integer assignment. The family need not be enumerated or nonempty.\<close>
lemma ri_grid_separate_family:
  fixes p :: "('v,'c::{idom,ring_char_0}) ri_expr" and Q :: "('v,'c) ri_expr set"
  assumes fin: "finite Q" and neq: "\<And>q. q \<in> Q \<Longrightarrow> \<not> ri_poly_eq p q"
  shows "\<exists>u :: 'v \<Rightarrow> int. \<forall>q\<in>Q.
    ri_eval (\<lambda>a. of_int (u a)) p \<noteq> ri_eval (\<lambda>a. of_int (u a)) q"
proof -
  let ?D = "(\<lambda>q. RI_Plus p (RI_Minus q)) ` Q"
  have fD: "finite ?D" by (rule finite_imageI[OF fin])
  have nz: "\<not> ri_poly_eq d (RI_C 0)" if "d \<in> ?D" for d
  proof -
    from that obtain q where q: "q \<in> Q" and d: "d = RI_Plus p (RI_Minus q)" by blast
    show ?thesis using neq[OF q] unfolding d ri_poly_eq_def by simp
  qed
  have exists_u: "\<exists>u :: 'v \<Rightarrow> int. \<forall>d\<in>?D.
      ri_eval (\<lambda>a. of_int (u a)) d \<noteq> 0"
    by (rule ri_expr_family_grid[OF fD nz])
  from exists_u obtain u :: "'v \<Rightarrow> int" where
    u: "\<forall>d\<in>?D. ri_eval (\<lambda>a. of_int (u a)) d \<noteq> 0"
    by (rule exE) assumption
  let ?v = "\<lambda>a :: 'v. (of_int (u a) :: 'c)"
  have sep: "\<forall>q\<in>Q. ri_eval ?v p \<noteq> ri_eval ?v q"
  proof (rule ballI)
    fix q assume q: "q \<in> Q"
    have mem: "RI_Plus p (RI_Minus q) \<in> ?D"
      by (rule imageI, rule q)
    have nonzero: "ri_eval ?v (RI_Plus p (RI_Minus q)) \<noteq> 0"
      by (rule bspec[OF u mem])
    have ev: "ri_eval ?v (RI_Plus p (RI_Minus q)) =
        ri_eval ?v p + (- ri_eval ?v q)"
      by (simp only: ri_eval.simps)
    show "ri_eval ?v p \<noteq> ri_eval ?v q"
    proof (rule notI)
      assume same: "ri_eval ?v p = ri_eval ?v q"
      have cancel: "ri_eval ?v p + (- ri_eval ?v q) = 0"
        unfolding same by simp
      have zero: "ri_eval ?v (RI_Plus p (RI_Minus q)) = 0"
        by (rule trans[OF ev cancel])
      show False by (rule notE[OF nonzero zero])
    qed
  qed
  show ?thesis by (rule exI[of _ u], rule sep)
qed

end
