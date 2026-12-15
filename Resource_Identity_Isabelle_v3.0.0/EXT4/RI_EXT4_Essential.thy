theory RI_EXT4_Essential
  imports "RI_EXT3_Resources.RI_EXT3_Resource_Transport" "DIM2_D_group.RI_Value_Equality"
begin

text \<open>Coefficient support, not syntactic resource support. The carrier
may contain essentiality-free resources, including when all coefficients
cancel. Work with the actual RI signed-expansion polynomial semantics.\<close>
definition ext_essential :: "('v,'c::comm_ring_1) ri_expr \<Rightarrow> 'v set" where
  "ext_essential p = {x. \<exists>M. ri_coeff p M \<noteq> 0 \<and> x \<in> set_mset M}"

lemma ext_term_product_members:
  fixes xs ys :: "('v multiset \<times> 'c::comm_ring_1) list"
  assumes z: "z \<in> set (ri_term_product xs ys)"
  shows "\<exists>a\<in>set xs. \<exists>b\<in>set ys. z = (fst a + fst b, snd a * snd b)"
  using z
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons a xs)
  have mem: "z \<in> (\<lambda>b. (fst a + fst b, snd a * snd b)) ` set ys \<union> set (ri_term_product xs ys)"
    using Cons.prems by (simp only: ri_term_product.simps set_append set_map)
  show ?case
  proof (cases "z \<in> (\<lambda>b. (fst a + fst b, snd a * snd b)) ` set ys")
    case True
    from True obtain b where b: "b \<in> set ys" and eq: "z = (fst a + fst b, snd a * snd b)"
      by (elim imageE) simp
    show ?thesis
      by (rule bexI[where x=a], rule bexI[where x=b], fact eq, fact b, simp)
  next
    case False
    have tail: "z \<in> set (ri_term_product xs ys)"
    proof (rule UnE[OF mem])
      assume h: "z \<in> (\<lambda>b. (fst a + fst b, snd a * snd b)) ` set ys"
      show ?thesis by (rule notE, fact False, fact h)
    next
      assume h: "z \<in> set (ri_term_product xs ys)"
      show ?thesis by (fact h)
    qed
    have ex: "\<exists>c\<in>set xs. \<exists>b\<in>set ys. z = (fst c + fst b, snd c * snd b)"
      by (rule Cons.IH, fact tail)
    from ex obtain c b where c: "c \<in> set xs" and b: "b \<in> set ys"
      and eq: "z = (fst c + fst b, snd c * snd b)" by (elim bexE)
    have cm: "c \<in> set (a # xs)" using c by simp
    show ?thesis by (rule bexI[where x=c], rule bexI[where x=b], fact eq, fact b, fact cm)
  qed
qed

lemma ext_term_product_vars:
  fixes xs ys :: "('v multiset \<times> 'c::comm_ring_1) list"
  assumes x: "\<And>z. z \<in> set xs \<Longrightarrow> set_mset (fst z) \<subseteq> A"
    and y: "\<And>z. z \<in> set ys \<Longrightarrow> set_mset (fst z) \<subseteq> B"
    and z: "z \<in> set (ri_term_product xs ys)"
  shows "set_mset (fst z) \<subseteq> A \<union> B"
proof -
  have ex: "\<exists>a\<in>set xs. \<exists>b\<in>set ys. z = (fst a + fst b, snd a * snd b)"
    by (rule ext_term_product_members, fact z)
  from ex obtain a b where a: "a \<in> set xs" and b: "b \<in> set ys"
    and eq: "z = (fst a + fst b, snd a * snd b)" by (elim bexE)
  have ha: "set_mset (fst a) \<subseteq> A" by (rule x, fact a)
  have hb: "set_mset (fst b) \<subseteq> B" by (rule y, fact b)
  have sub: "set_mset (fst a) \<union> set_mset (fst b) \<subseteq> A \<union> B"
    by (rule Un_mono, fact ha, fact hb)
  have mon: "set_mset (fst z) = set_mset (fst a) \<union> set_mset (fst b)"
    unfolding eq fst_conv by simp
  show ?thesis unfolding mon by (fact sub)
qed

lemma ext_terms_vars:
  assumes "z \<in> set (ri_terms p)"
  shows "set_mset (fst z) \<subseteq> ri_expr_vars p"
  using assms
proof (induction p arbitrary: z)
  case (RI_X x)
  then show ?case by simp
next
  case (RI_C c)
  then show ?case by simp
next
  case (RI_Plus p q)
  have mem: "z \<in> set (ri_terms p) \<union> set (ri_terms q)"
    using RI_Plus.prems by (simp only: ri_terms.simps set_append)
  from mem show ?case
  proof (rule UnE)
    assume h: "z \<in> set (ri_terms p)"
    have sub: "set_mset (fst z) \<subseteq> ri_expr_vars p" by (rule RI_Plus.IH(1), fact h)
    have "set_mset (fst z) \<subseteq> ri_expr_vars p \<union> ri_expr_vars q"
      by (rule subset_trans, fact sub, rule Un_upper1)
    then show ?case by (simp only: ri_expr_vars.simps)
  next
    assume h: "z \<in> set (ri_terms q)"
    have sub: "set_mset (fst z) \<subseteq> ri_expr_vars q" by (rule RI_Plus.IH(2), fact h)
    have "set_mset (fst z) \<subseteq> ri_expr_vars p \<union> ri_expr_vars q"
      by (rule subset_trans, fact sub, rule Un_upper2)
    then show ?case by (simp only: ri_expr_vars.simps)
  qed
next
  case (RI_Times p q)
  have mem: "z \<in> set (ri_term_product (ri_terms p) (ri_terms q))"
    using RI_Times.prems by (simp only: ri_terms.simps)
  have "set_mset (fst z) \<subseteq> ri_expr_vars p \<union> ri_expr_vars q"
    by (rule ext_term_product_vars[where xs="ri_terms p" and ys="ri_terms q"],
        rule RI_Times.IH(1), assumption, rule RI_Times.IH(2), assumption, fact mem)
  then show ?case by (simp only: ri_expr_vars.simps)
next
  case (RI_Minus p)
  have mem: "z \<in> (\<lambda>x. (fst x, - snd x)) ` set (ri_terms p)"
    using RI_Minus.prems by (simp only: ri_terms.simps set_map)
  from mem obtain b where b: "b \<in> set (ri_terms p)" and ze: "z = (fst b, - snd b)"
    by (elim imageE) simp
  have sub: "set_mset (fst b) \<subseteq> ri_expr_vars p" by (rule RI_Minus.IH, fact b)
  show ?case using sub by (simp only: ze fst_conv ri_expr_vars.simps)
qed

lemma ext_coeff_vars:
  assumes "ri_coeff p M \<noteq> 0"
  shows "set_mset M \<subseteq> ri_expr_vars p"
proof -
  have "M \<in> fst ` set (ri_terms p)" using assms ri_coeff_outside by blast
  then obtain z where z: "z \<in> set (ri_terms p)" and M: "M = fst z" by blast
  show ?thesis unfolding M by (rule ext_terms_vars[OF z])
qed

lemma ext_essential_subset: "ext_essential p \<subseteq> ri_expr_vars p"
  unfolding ext_essential_def using ext_coeff_vars by blast
lemma ext_essential_finite: "finite (ext_essential p)"
  by (rule finite_subset[OF ext_essential_subset]) simp
lemma ext_essential_poly_eq:
  "ri_poly_eq p q \<Longrightarrow> ext_essential p = ext_essential q"
  unfolding ri_poly_eq_def ext_essential_def by simp
lemma ext_essential_zero [simp]: "ext_essential (RI_C (0::'c::comm_ring_1)) = {}"
  unfolding ext_essential_def by simp

lemma ext_monomial_eval_cong:
  assumes "\<And>x. x \<in> set_mset M \<Longrightarrow> u x = v x"
  shows "ri_monomial_eval u M = ri_monomial_eval v M"
  using assms by (induction M) (auto simp: ri_monomial_eval_def)

lemma ext_eval_essential_cong:
  assumes agree: "\<And>x. x \<in> ext_essential p \<Longrightarrow> u x = v x"
  shows "ri_eval u p = ri_eval v p"
proof -
  let ?A = "fst ` set (ri_terms p)"
  have fin: "finite ?A" by simp
  have cover: "fst ` set (ri_terms p) \<subseteq> ?A" by simp
  have left: "ri_eval u p = (\<Sum>M\<in>?A. ri_coeff p M * ri_monomial_eval u M)"
    unfolding ri_eval_weight using ri_weight_group[OF fin cover, of "ri_monomial_eval u"] by (simp only: ri_lcoeff_terms)
  have right: "ri_eval v p = (\<Sum>M\<in>?A. ri_coeff p M * ri_monomial_eval v M)"
    unfolding ri_eval_weight using ri_weight_group[OF fin cover, of "ri_monomial_eval v"] by (simp only: ri_lcoeff_terms)
  have eq: "ri_coeff p M * ri_monomial_eval u M = ri_coeff p M * ri_monomial_eval v M" for M
  proof (cases "ri_coeff p M = 0")
    case True
    then show ?thesis by simp
  next
    case False
    have mono: "ri_monomial_eval u M = ri_monomial_eval v M"
    proof (rule ext_monomial_eval_cong)
      fix x assume "x \<in> set_mset M"
      then have "x \<in> ext_essential p" using False unfolding ext_essential_def by blast
      then show "u x = v x" by (rule agree)
    qed
    show ?thesis by (simp only: mono)
  qed
  show ?thesis unfolding left right by (rule sum.cong[OF refl]) (rule eq)
qed

lemma ext_reindex_fixes_essential:
  fixes p :: "('v,'c::{idom,ring_char_0}) ri_expr"
  assumes fixed: "\<And>x. x \<in> ext_essential p \<Longrightarrow> d x = x"
  shows "ri_poly_eq p (ri_reindex d p)"
  unfolding ri_poly_eq_eval_iff
proof (intro allI)
  fix u
  have "ri_eval u p = ri_eval (u \<circ> d) p"
  proof (rule ext_eval_essential_cong)
    fix x assume x: "x \<in> ext_essential p"
    have dx: "d x = x" by (rule fixed, fact x)
    show "u x = (u \<circ> d) x" by (simp only: comp_apply dx)
  qed
  then show "ri_eval u p = ri_eval u (ri_reindex d p)" by (simp only: ri_eval_reindex)
qed

lemma ext_fixed_section_iff:
  fixes p :: "('r,'c::{idom,ring_char_0}) ri_expr"
  assumes vars: "ri_expr_vars p \<subseteq> R" and onto: "m ` R = S"
    and j: "j \<in> ext_sections R S m"
  shows "ri_poly_eq p (ri_reindex (j \<circ> m) p) \<longleftrightarrow> ext_essential p \<subseteq> j ` S"
proof
  assume eq: "ri_poly_eq p (ri_reindex (j \<circ> m) p)"
  have sub: "ri_expr_vars (ri_reindex (j \<circ> m) p) \<subseteq> j ` S"
    using vars onto by (auto simp: ri_reindex_vars image_comp)
  show "ext_essential p \<subseteq> j ` S"
    using ext_essential_subset[of "ri_reindex (j \<circ> m) p"] sub ext_essential_poly_eq[OF eq] by blast
next
  assume sub: "ext_essential p \<subseteq> j ` S"
  show "ri_poly_eq p (ri_reindex (j \<circ> m) p)"
  proof (rule ext_reindex_fixes_essential)
    fix x assume "x \<in> ext_essential p"
    then obtain c where c: "c \<in> S" and x: "x = j c" using sub by blast
    have at: "j c \<in> R \<and> m (j c) = c" by (rule ext_section_at, fact j, fact c)
    have mc: "m (j c) = c" using at by (rule conjunct2)
    show "(j \<circ> m) x = x" by (simp only: comp_apply x mc)
  qed
qed

lemma ext_essential_semantic_dependency:
  fixes p :: "('v,'c::{idom,ring_char_0}) ri_expr"
  shows "x \<in> ext_essential p \<longleftrightarrow>
    (\<exists>u a. ri_eval u p \<noteq> ri_eval (u(x := a)) p)"
proof
  assume x: "x \<in> ext_essential p"
  show "\<exists>u a. ri_eval u p \<noteq> ri_eval (u(x := a)) p"
  proof (rule ccontr)
    assume no: "\<not> (\<exists>u a. ri_eval u p \<noteq> ri_eval (u(x := a)) p)"
    let ?s = "\<lambda>y. if y = x then RI_C 0 else RI_X y"
    have ev: "ri_eval u (ri_subst_expr ?s id p) = ri_eval (u(x := 0)) p" for u
    proof -
      have "(\<lambda>y. ri_eval u (?s y)) = u(x := 0)" by (rule ext) auto
      then show ?thesis by (simp only: ri_eval_subst)
    qed
    have eq: "ri_poly_eq p (ri_subst_expr ?s id p)"
      unfolding ri_poly_eq_eval_iff
    proof (rule allI)
      fix u
      have same: "ri_eval u p = ri_eval (u(x := 0)) p" using no by blast
      have substituted: "ri_eval u (ri_subst_expr ?s id p) = ri_eval (u(x := 0)) p" by (rule ev)
      show "ri_eval u p = ri_eval u (ri_subst_expr ?s id p)"
        by (rule trans, fact same, rule sym, fact substituted)
    qed
    have nvar: "x \<notin> ri_expr_vars (ri_subst_expr ?s id p)" by (induction p) auto
    have sub: "ext_essential (ri_subst_expr ?s id p) \<subseteq> ri_expr_vars (ri_subst_expr ?s id p)"
      by (rule ext_essential_subset)
    have same: "ext_essential p = ext_essential (ri_subst_expr ?s id p)"
      by (rule ext_essential_poly_eq, fact eq)
    have x': "x \<in> ext_essential (ri_subst_expr ?s id p)"
      by (fact x[unfolded same])
    have bad: "x \<in> ri_expr_vars (ri_subst_expr ?s id p)"
      by (rule subsetD, fact sub, fact x')
    show False by (rule notE, fact nvar, fact bad)
  qed
next
  assume ex: "\<exists>u a. ri_eval u p \<noteq> ri_eval (u(x := a)) p"
  show "x \<in> ext_essential p"
  proof (rule ccontr)
    assume n: "x \<notin> ext_essential p"
    have "ri_eval u p = ri_eval (u(x := a)) p" for u a
      by (rule ext_eval_essential_cong) (use n in auto)
    then show False using ex by blast
  qed
qed

end
