theory RI_EXT6_Conditional
  imports RI_EXT6_Spectrum
begin

text \<open>Internal value variables (Inl) and old external resource variables
(Inr) are disjoint even if their underlying types coincide. The same
specialization is applied AFTER reindexing the old resource expression.
Integer external literals suffice; equality is still formal polynomial
equality in the internal variables, not equality at one internal valuation.\<close>

definition ext6_specialize :: "'r set \<Rightarrow> ('r \<Rightarrow> ('v,real) ri_expr) \<Rightarrow>
    ('r,int) ri_expr \<Rightarrow> ('v + 'r,real) ri_expr" where
  "ext6_specialize I q p = ri_subst_expr
    (\<lambda>r. if r \<in> I then ri_reindex Inl (q r) else RI_X (Inr r)) of_int p"

definition ext6_external_literals :: "('r \<Rightarrow> int) \<Rightarrow>
    ('v + 'r,real) ri_expr \<Rightarrow> ('v,real) ri_expr" where
  "ext6_external_literals u A = ri_subst_expr (case_sum RI_X (\<lambda>r. RI_C (of_int (u r)))) id A"

lemma ext6_literal_eval:
  fixes A :: "('v + 'r,real) ri_expr" and u :: "'r \<Rightarrow> int" and v :: "'v \<Rightarrow> real"
  shows "ri_eval v (ext6_external_literals u A) = ri_eval (case_sum v (\<lambda>r. of_int (u r))) A"
proof -
  let ?s = "case_sum RI_X (\<lambda>r. RI_C (of_int (u r)))"
  have eq: "(\<lambda>x. ri_eval v (?s x)) = case_sum v (\<lambda>r. of_int (u r))"
  proof (rule ext)
    fix x :: "'v + 'r"
    show "ri_eval v (?s x) = case_sum v (\<lambda>r. of_int (u r)) x" by (cases x) simp_all
  qed
  show ?thesis unfolding ext6_external_literals_def ri_eval_subst by (simp only: eq)
qed

lemma ext6_literal_grid_eval:
  fixes A :: "('v + 'r,real) ri_expr" and w :: "'v + 'r \<Rightarrow> int"
  shows "ri_eval (\<lambda>x. of_int (w (Inl x))) (ext6_external_literals (w \<circ> Inr) A) =
    ri_eval (\<lambda>x. of_int (w x)) A"
proof -
  have eq: "case_sum (\<lambda>x. (of_int (w (Inl x))::real)) (\<lambda>r. of_int ((w \<circ> Inr) r)) = (\<lambda>x. of_int (w x))"
  proof (rule ext)
    fix x :: "'v + 'r"
    show "case_sum (\<lambda>x. (of_int (w (Inl x))::real))
      (\<lambda>r. of_int ((w \<circ> Inr) r)) x = of_int (w x)"
    proof (cases x)
      case (Inl a)
      show ?thesis unfolding Inl by simp
    next
      case (Inr r)
      show ?thesis unfolding Inr by (simp add: comp_apply)
    qed
  qed
  have ev: "ri_eval (\<lambda>x. of_int (w (Inl x))) (ext6_external_literals (w \<circ> Inr) A) =
    ri_eval (case_sum (\<lambda>x. of_int (w (Inl x))) (\<lambda>r. of_int ((w \<circ> Inr) r))) A"
    by (rule ext6_literal_eval)
  show ?thesis by (fact ev[unfolded eq])
qed

lemma ext6_fixed_external_iff:
  fixes A B :: "('v + 'r,real) ri_expr"
  shows "ri_poly_eq A B \<longleftrightarrow>
    (\<forall>u::'r \<Rightarrow> int. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u B))"
proof (rule iffI)
  assume eq: "ri_poly_eq A B"
  show "\<forall>u::'r \<Rightarrow> int. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u B)"
  proof (rule allI)
    fix u :: "'r \<Rightarrow> int"
    show "ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u B)"
      unfolding ext6_external_literals_def by (rule ri_poly_eq_subst, fact eq)
  qed
next
  assume all: "\<forall>u::'r \<Rightarrow> int. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u B)"
  show "ri_poly_eq A B"
  proof (rule iffD2[OF ri_poly_eq_grid_iff], rule allI)
    fix w :: "'v + 'r \<Rightarrow> int"
    let ?u = "w \<circ> Inr"
    let ?v = "\<lambda>x. (of_int (w (Inl x))::real)"
    have eq: "ri_poly_eq (ext6_external_literals ?u A) (ext6_external_literals ?u B)"
      by (rule all[THEN spec[where x="?u"]])
    have ev: "ri_eval ?v (ext6_external_literals ?u A) = ri_eval ?v (ext6_external_literals ?u B)"
      by (rule ri_poly_eq_eval, fact eq)
    have ea: "ri_eval ?v (ext6_external_literals ?u A) = ri_eval (\<lambda>x. of_int (w x)) A"
      by (rule ext6_literal_grid_eval)
    have eb: "ri_eval ?v (ext6_external_literals ?u B) = ri_eval (\<lambda>x. of_int (w x)) B"
      by (rule ext6_literal_grid_eval)
    show "ri_eval (\<lambda>x. of_int (w x)) A = ri_eval (\<lambda>x. of_int (w x)) B"
      by (rule trans, rule sym, fact ea, rule trans, fact ev, fact eb)
  qed
qed

lemma ext6_finite_external_iff:
  fixes A :: "('v + 'r,real) ri_expr" and B :: "'i \<Rightarrow> ('v + 'r,real) ri_expr"
  assumes fin: "finite C"
  shows "(\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>C. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u (B j)))
    \<longleftrightarrow> (\<exists>j\<in>C. ri_poly_eq A (B j))"
proof (rule iffI)
  assume all: "\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>C. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u (B j))"
  show "\<exists>j\<in>C. ri_poly_eq A (B j)"
  proof (rule ccontr)
    assume no: "\<not> (\<exists>j\<in>C. ri_poly_eq A (B j))"
    have fQ: "finite (B ` C)" by (rule finite_imageI, fact fin)
    have neq: "\<not> ri_poly_eq A b" if b: "b \<in> B ` C" for b
    proof (rule notI)
      assume eq: "ri_poly_eq A b"
      from b obtain j where bj: "b = B j" and j: "j \<in> C" by (elim imageE)
      have ex: "\<exists>j\<in>C. ri_poly_eq A (B j)"
        by (rule bexI[where x=j], fact eq[unfolded bj], fact j)
      show False by (rule notE, fact no, fact ex)
    qed
    have sep_ex: "\<exists>w::'v + 'r \<Rightarrow> int. \<forall>b\<in>B ` C.
      ri_eval (\<lambda>x. of_int (w x)) A \<noteq> ri_eval (\<lambda>x. of_int (w x)) b"
      by (rule ri_grid_separate_family, fact fQ, rule neq, assumption)
    from sep_ex obtain w :: "'v + 'r \<Rightarrow> int" where sep: "\<forall>b\<in>B ` C.
      ri_eval (\<lambda>x. of_int (w x)) A \<noteq> ri_eval (\<lambda>x. of_int (w x)) b" by (elim exE)
    let ?u = "w \<circ> Inr"
    let ?v = "\<lambda>x. (of_int (w (Inl x))::real)"
    have ex: "\<exists>j\<in>C. ri_poly_eq (ext6_external_literals ?u A) (ext6_external_literals ?u (B j))"
      by (rule all[THEN spec[where x="?u"]])
    from ex obtain j where j: "j \<in> C" and eq: "ri_poly_eq (ext6_external_literals ?u A) (ext6_external_literals ?u (B j))" by (elim bexE)
    have ev: "ri_eval ?v (ext6_external_literals ?u A) = ri_eval ?v (ext6_external_literals ?u (B j))"
      by (rule ri_poly_eq_eval, fact eq)
    have ea: "ri_eval ?v (ext6_external_literals ?u A) = ri_eval (\<lambda>x. of_int (w x)) A"
      by (rule ext6_literal_grid_eval)
    have eb: "ri_eval ?v (ext6_external_literals ?u (B j)) = ri_eval (\<lambda>x. of_int (w x)) (B j)"
      by (rule ext6_literal_grid_eval)
    have same: "ri_eval (\<lambda>x. of_int (w x)) A = ri_eval (\<lambda>x. of_int (w x)) (B j)"
      by (rule trans, rule sym, fact ea, rule trans, fact ev, fact eb)
    have mem: "B j \<in> B ` C" by (rule imageI, fact j)
    have diff: "ri_eval (\<lambda>x. of_int (w x)) A \<noteq> ri_eval (\<lambda>x. of_int (w x)) (B j)"
      by (rule sep[THEN bspec[where x="B j"]], fact mem)
    show False by (rule notE, fact diff, fact same)
  qed
next
  assume ex: "\<exists>j\<in>C. ri_poly_eq A (B j)"
  from ex obtain j where j: "j \<in> C" and eq: "ri_poly_eq A (B j)" by (elim bexE)
  show "\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>C. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u (B j))"
  proof (rule allI)
    fix u :: "'r \<Rightarrow> int"
    have same: "ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u (B j))"
      unfolding ext6_external_literals_def by (rule ri_poly_eq_subst, fact eq)
    show "\<exists>j\<in>C. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u (B j))"
      by (rule bexI[where x=j], fact same, fact j)
  qed
qed

text \<open>Permitted sections may be an arbitrary subset of the finite family.
No injectivity criterion is imposed on conditional preservation.\<close>
lemma ri_ext6_conditional_uniform:
  fixes p :: "('r,int) ri_expr" and q :: "'r \<Rightarrow> ('v,real) ri_expr"
  assumes fr: "finite R" and onto: "m ` R = S" and permitted: "C \<subseteq> ext_sections R S m"
  shows "(\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>C. ri_poly_eq
      (ext6_external_literals u (ext6_specialize I q p))
      (ext6_external_literals u (ext6_specialize I q (ri_reindex (j \<circ> m) p))))
    \<longleftrightarrow> (\<exists>j\<in>C. ri_poly_eq (ext6_specialize I q p)
      (ext6_specialize I q (ri_reindex (j \<circ> m) p)))"
proof -
  have fi: "finite (m ` R)" by (rule finite_imageI, fact fr)
  have fs: "finite S" by (fact fi[unfolded onto])
  have fj: "finite (ext_sections R S m)" by (rule ext_sections_finite, fact fr, fact fs)
  have fc: "finite C" by (rule finite_subset, fact permitted, fact fj)
  show ?thesis by (rule ext6_finite_external_iff[where B="\<lambda>j. ext6_specialize I q (ri_reindex (j \<circ> m) p)"], fact fc)
qed

lemma ri_ext6_conditional_quantifiers:
  fixes A :: "('v + 'r,real) ri_expr" and B :: "'i \<Rightarrow> ('v + 'r,real) ri_expr"
  assumes fin: "finite C"
  shows "(\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>C. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u (B j)))
    \<longleftrightarrow> (\<exists>j\<in>C. \<forall>u::'r \<Rightarrow> int. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u (B j)))"
proof -
  have left: "(\<forall>u::'r \<Rightarrow> int. \<exists>j\<in>C. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u (B j))) =
    (\<exists>j\<in>C. ri_poly_eq A (B j))" by (rule ext6_finite_external_iff, fact fin)
  have right: "(\<exists>j\<in>C. ri_poly_eq A (B j)) =
    (\<exists>j\<in>C. \<forall>u::'r \<Rightarrow> int. ri_poly_eq (ext6_external_literals u A) (ext6_external_literals u (B j)))"
    by (simp only: ext6_fixed_external_iff)
  show ?thesis by (rule trans, fact left, fact right)
qed


lemma ext6_specialize_literals:
  fixes p :: "('r,int) ri_expr" and q :: "'r \<Rightarrow> ('v,real) ri_expr" and u :: "'r \<Rightarrow> int"
  shows "ext6_external_literals u (ext6_specialize I q p) =
    ri_subst_expr (\<lambda>r. if r \<in> I then q r else RI_C (of_int (u r))) of_int p"
proof -
  let ?s = "case_sum RI_X (\<lambda>r. RI_C (of_int (u r)))"
  let ?t = "\<lambda>r. if r \<in> I then ri_reindex Inl (q r) else RI_X (Inr r)"
  have comp: "?s \<circ> Inl = (RI_X :: 'v \<Rightarrow> ('v,real) ri_expr)" by (rule ext) (simp add: comp_def)
  have ident: "ri_subst_expr RI_X id a = a" for a :: "('v,real) ri_expr"
    by (induction a) simp_all
  have inner: "ri_subst_expr ?s id (?t r) = (if r \<in> I then q r else RI_C (of_int (u r)))" for r
    by (cases "r \<in> I") (simp_all add: ri_subst_reindex comp ident)
  have c: "id \<circ> (of_int :: int \<Rightarrow> real) = of_int" by (rule ext) simp
  show ?thesis unfolding ext6_external_literals_def ext6_specialize_def ri_subst_comp c
    by (rule ri_subst_expr_agree, rule inner)
qed

lemma ext6_specialize_external_vars:
  fixes p :: "('r,int) ri_expr" and q :: "'r \<Rightarrow> ('v,real) ri_expr"
  assumes mem: "Inr r \<in> ri_expr_vars (ext6_specialize I q p)"
  shows "r \<in> ri_expr_vars p \<and> r \<notin> I"
  using mem by (induction p) (auto simp: ext6_specialize_def ri_reindex_vars split: if_splits)

lemma ext6_conditional_essential_necessary:
  fixes p :: "('r,int) ri_expr" and q :: "'r \<Rightarrow> ('v,real) ri_expr"
  assumes vars: "ri_expr_vars p \<subseteq> R" and onto: "m ` R = S" and j: "j \<in> ext_sections R S m"
    and eq: "ri_poly_eq (ext6_specialize I q p) (ext6_specialize I q (ri_reindex (j \<circ> m) p))"
    and ess: "Inr r \<in> ext_essential (ext6_specialize I q p)"
  shows "r \<in> j ` S"
proof -
  let ?B = "ext6_specialize I q (ri_reindex (j \<circ> m) p)"
  have eqE: "ext_essential (ext6_specialize I q p) = ext_essential ?B"
    by (rule ext_essential_poly_eq, fact eq)
  have eB: "Inr r \<in> ext_essential ?B" by (fact ess[unfolded eqE])
  have sub: "ext_essential ?B \<subseteq> ri_expr_vars ?B" by (rule ext_essential_subset)
  have mem: "Inr r \<in> ri_expr_vars ?B" by (rule subsetD, fact sub, fact eB)
  have exv: "r \<in> ri_expr_vars (ri_reindex (j \<circ> m) p) \<and> r \<notin> I"
    by (rule ext6_specialize_external_vars, fact mem)
  have rimg: "r \<in> (j \<circ> m) ` ri_expr_vars p" by (rule exv[THEN conjunct1, unfolded ri_reindex_vars])
  from rimg obtain a where a: "a \<in> ri_expr_vars p" and eqr: "r = (j \<circ> m) a" by (elim imageE)
  have ar: "a \<in> R" by (rule subsetD, fact vars, fact a)
  have ma: "m a \<in> m ` R" by (rule imageI, fact ar)
  have ms: "m a \<in> S" by (fact ma[unfolded onto])
  have im: "j (m a) \<in> j ` S" by (rule imageI, fact ms)
  show ?thesis unfolding eqr comp_apply by (fact im)
qed

end
