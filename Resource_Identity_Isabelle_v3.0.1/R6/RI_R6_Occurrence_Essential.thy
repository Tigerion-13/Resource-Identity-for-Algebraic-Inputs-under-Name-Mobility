theory RI_R6_Occurrence_Essential
  imports "RI_EXT4_Preservation.RI_EXT4_Essential"
begin

text \<open>Constant-free occurrence expressions have a stronger property than
semantic dependence: fixing all other coordinates appropriately, any one
coordinate can range over all integer output values. No assertion is made
about sharing or arbitrary expressions with repeated variables.\<close>

definition r6_probe :: "('v,int) ri_expr \<Rightarrow> 'v \<Rightarrow> bool" where
  "r6_probe p x \<longleftrightarrow> (\<exists>u. \<forall>n::int. \<exists>a::int. ri_eval (u(x := a)) p = n)"

lemma r6_probe_reindex:
  assumes inj: "inj_on h (ri_expr_vars p)" and xm: "x \<in> ri_expr_vars p"
    and pr: "r6_probe p x"
  shows "r6_probe (ri_reindex h p) (h x)"
proof -
  from pr[unfolded r6_probe_def] obtain u where u: "\<forall>n::int. \<exists>a::int. ri_eval (u(x := a)) p = n"
    by (elim exE)
  let ?v = "u \<circ> inv_into (ri_expr_vars p) h"
  show ?thesis unfolding r6_probe_def
  proof (rule exI[where x="?v"], rule allI)
    fix n :: int
    have ex: "\<exists>a::int. ri_eval (u(x := a)) p = n"
      by (rule u[THEN spec[where x=n]])
    from ex obtain a where a: "ri_eval (u(x := a)) p = n" by (elim exE)
    have ev: "ri_eval ((?v(h x := a)) \<circ> h) p = ri_eval (u(x := a)) p"
    proof (rule ri_eval_cong)
      fix y assume y: "y \<in> ri_expr_vars p"
      show "((?v(h x := a)) \<circ> h) y = (u(x := a)) y"
      proof (cases "y = x")
        case True
        show ?thesis unfolding True comp_apply by (simp only: fun_upd_same)
      next
        case False
        have ne: "h y \<noteq> h x"
        proof
          assume eq: "h y = h x"
          have same: "y = x" by (rule inj_onD, fact inj, fact eq, fact y, fact xm)
          show False by (rule notE, fact False, fact same)
        qed
        have iv: "inv_into (ri_expr_vars p) h (h y) = y"
          by (rule inv_into_f_f, fact inj, fact y)
        show ?thesis using ne False iv by (simp add: comp_def)
      qed
    qed
    have "ri_eval (?v(h x := a)) (ri_reindex h p) = n"
      unfolding ri_eval_reindex by (rule trans, fact ev, fact a)
    then show "\<exists>a::int. ri_eval (?v(h x := a)) (ri_reindex h p) = n"
      by (rule exI)
  qed
qed

lemma r6_probe_value:
  assumes pr: "r6_probe p x"
  shows "\<exists>v. ri_eval v p = (n::int)"
proof -
  from pr[unfolded r6_probe_def] obtain u where u: "\<forall>n::int. \<exists>a::int. ri_eval (u(x := a)) p = n"
    by (elim exE)
  have ex: "\<exists>a::int. ri_eval (u(x := a)) p = n" by (rule u[THEN spec[where x=n]])
  from ex obtain a where a: "ri_eval (u(x := a)) p = n" by (elim exE)
  show ?thesis by (rule exI[where x="u(x := a)"], fact a)
qed

lemma r6_probe_binary_left:
  fixes p q r :: "('v,int) ri_expr" and F :: "int \<Rightarrow> int \<Rightarrow> int"
  assumes sep: "ri_expr_vars p \<inter> ri_expr_vars q = {}"
    and xm: "x \<in> ri_expr_vars p" and pr: "r6_probe p x"
    and qval: "ri_eval v q = c"
    and ev: "\<And>w. ri_eval w r = F (ri_eval w p) (ri_eval w q)"
    and unit: "\<And>n. F n c = n"
  shows "r6_probe r x"
proof -
  from pr[unfolded r6_probe_def] obtain u where u: "\<forall>n::int. \<exists>a::int. ri_eval (u(x := a)) p = n"
    by (elim exE)
  let ?w = "\<lambda>y. if y \<in> ri_expr_vars p then u y else v y"
  show ?thesis unfolding r6_probe_def
  proof (rule exI[where x="?w"], rule allI)
    fix n :: int
    have ex: "\<exists>a::int. ri_eval (u(x := a)) p = n" by (rule u[THEN spec[where x=n]])
    from ex obtain a where a: "ri_eval (u(x := a)) p = n" by (elim exE)
    have lp: "ri_eval (?w(x := a)) p = ri_eval (u(x := a)) p"
    proof (rule ri_eval_cong)
      fix y assume y: "y \<in> ri_expr_vars p"
      show "(?w(x := a)) y = (u(x := a)) y" using y by (cases "y = x") simp_all
    qed
    have rq: "ri_eval (?w(x := a)) q = ri_eval v q"
    proof (rule ri_eval_cong)
      fix y assume y: "y \<in> ri_expr_vars q"
      have no: "y \<notin> ri_expr_vars p" using y sep by auto
      have ne: "y \<noteq> x" using no xm by auto
      show "(?w(x := a)) y = v y" using ne no by simp
    qed
    have "ri_eval (?w(x := a)) r = n" by (simp only: ev lp rq a qval unit)
    then show "\<exists>a::int. ri_eval (?w(x := a)) r = n" by (rule exI)
  qed
qed

lemma r6_probe_binary:
  fixes p q r :: "('v,int) ri_expr" and F :: "int \<Rightarrow> int \<Rightarrow> int"
  assumes pn: "ri_expr_vars p \<noteq> {}" and qn: "ri_expr_vars q \<noteq> {}"
    and pl: "\<And>x. x \<in> ri_expr_vars p \<Longrightarrow> r6_probe p x"
    and ql: "\<And>x. x \<in> ri_expr_vars q \<Longrightarrow> r6_probe q x"
    and sep: "ri_expr_vars p \<inter> ri_expr_vars q = {}"
    and vars: "ri_expr_vars r = ri_expr_vars p \<union> ri_expr_vars q"
    and ev: "\<And>w. ri_eval w r = F (ri_eval w p) (ri_eval w q)"
    and ul: "\<And>n. F n c = n" and ur: "\<And>n. F c n = n"
    and x: "x \<in> ri_expr_vars r"
  shows "r6_probe r x"
proof -
  have both: "x \<in> ri_expr_vars p \<union> ri_expr_vars q" by (fact x[unfolded vars])
  from both show ?thesis
  proof (rule UnE)
    assume xm: "x \<in> ri_expr_vars p"
    have ex: "\<exists>y. y \<in> ri_expr_vars q" using qn by auto
    from ex obtain y where y: "y \<in> ri_expr_vars q" by (elim exE)
    have pr: "r6_probe q y" by (rule ql, fact y)
    have ve: "\<exists>v. ri_eval v q = c" by (rule r6_probe_value, fact pr)
    from ve obtain v where v: "ri_eval v q = c" by (elim exE)
    show ?thesis by (rule r6_probe_binary_left[where p=p and q=q and F=F and c=c and v=v],
      fact sep, fact xm, rule pl, fact xm, fact v, rule ev, rule ul)
  next
    assume xm: "x \<in> ri_expr_vars q"
    have ex: "\<exists>y. y \<in> ri_expr_vars p" using pn by auto
    from ex obtain y where y: "y \<in> ri_expr_vars p" by (elim exE)
    have pr: "r6_probe p y" by (rule pl, fact y)
    have ve: "\<exists>v. ri_eval v p = c" by (rule r6_probe_value, fact pr)
    from ve obtain v where v: "ri_eval v p = c" by (elim exE)
    have sep': "ri_expr_vars q \<inter> ri_expr_vars p = {}" using sep by (simp add: Int_commute)
    show ?thesis by (rule r6_probe_binary_left[where p=q and q=p and F="\<lambda>a b. F b a" and c=c and v=v],
      fact sep', fact xm, rule ql, fact xm, fact v, rule ev, rule ur)
  qed
qed

lemma r6_probe_neg:
  assumes pr: "r6_probe p x"
  shows "r6_probe (RI_Minus p) x"
proof -
  from pr[unfolded r6_probe_def] obtain u where u: "\<forall>n::int. \<exists>a::int. ri_eval (u(x := a)) p = n"
    by (elim exE)
  show ?thesis unfolding r6_probe_def
  proof (rule exI[where x=u], rule allI)
    fix n :: int
    have ex: "\<exists>a::int. ri_eval (u(x := a)) p = -n" by (rule u[THEN spec[where x="-n"]])
    from ex obtain a where a: "ri_eval (u(x := a)) p = -n" by (elim exE)
    have "ri_eval (u(x := a)) (RI_Minus p) = n" by (simp add: a)
    then show "\<exists>a::int. ri_eval (u(x := a)) (RI_Minus p) = n" by (rule exI)
  qed
qed

lemma r6_probe_prefix:
  assumes pr: "\<And>x. x \<in> ri_roles e \<Longrightarrow> r6_probe (ri_occ_expr e) x"
    and mem: "y \<in> ri_expr_vars (ri_reindex (Cons b) (ri_occ_expr e))"
  shows "r6_probe (ri_reindex (Cons b) (ri_occ_expr e)) y"
proof -
  have im: "y \<in> Cons b ` ri_roles e" by (fact mem[unfolded ri_reindex_vars ri_occ_vars])
  from im obtain x where y: "y = Cons b x" and x: "x \<in> ri_roles e" by (elim imageE)
  have inj: "inj_on (Cons b) (ri_expr_vars (ri_occ_expr e))" by (rule inj_onI) simp
  have xm: "x \<in> ri_expr_vars (ri_occ_expr e)" by (simp only: ri_occ_vars, fact x)
  have px: "r6_probe (ri_occ_expr e) x" by (rule pr, fact x)
  show ?thesis unfolding y by (rule r6_probe_reindex, fact inj, fact xm, fact px)
qed

lemma r6_occ_binary:
  fixes r :: ri_occ_expression and F :: "int \<Rightarrow> int \<Rightarrow> int"
  assumes pl: "\<And>x. x \<in> ri_roles e \<Longrightarrow> r6_probe (ri_occ_expr e) x"
    and ql: "\<And>x. x \<in> ri_roles f \<Longrightarrow> r6_probe (ri_occ_expr f) x"
    and vars: "ri_expr_vars r = Cons False ` ri_roles e \<union> Cons True ` ri_roles f"
    and ev: "\<And>w. ri_eval w r = F (ri_eval w (ri_reindex (Cons False) (ri_occ_expr e)))
      (ri_eval w (ri_reindex (Cons True) (ri_occ_expr f)))"
    and ul: "\<And>n. F n c = n" and ur: "\<And>n. F c n = n"
    and x: "x \<in> ri_expr_vars r"
  shows "r6_probe r x"
proof -
  let ?p = "ri_reindex (Cons False) (ri_occ_expr e)"
  let ?q = "ri_reindex (Cons True) (ri_occ_expr f)"
  have pn: "ri_expr_vars ?p \<noteq> {}" unfolding ri_reindex_vars ri_occ_vars using ri_roles_nonempty[of e] by simp
  have qn: "ri_expr_vars ?q \<noteq> {}" unfolding ri_reindex_vars ri_occ_vars using ri_roles_nonempty[of f] by simp
  have sep: "ri_expr_vars ?p \<inter> ri_expr_vars ?q = {}"
    unfolding ri_reindex_vars ri_occ_vars by auto
  have vv: "ri_expr_vars r = ri_expr_vars ?p \<union> ri_expr_vars ?q" by (simp only: vars ri_reindex_vars ri_occ_vars)
  have pp: "r6_probe ?p y" if "y \<in> ri_expr_vars ?p" for y
    by (rule r6_probe_prefix, rule pl, assumption, fact that)
  have qq: "r6_probe ?q y" if "y \<in> ri_expr_vars ?q" for y
    by (rule r6_probe_prefix, rule ql, assumption, fact that)
  show ?thesis by (rule r6_probe_binary[where p="?p" and q="?q" and F=F and c=c],
    fact pn, fact qn, rule pp, assumption, rule qq, assumption,
    fact sep, fact vv, rule ev, rule ul, rule ur, fact x)
qed

lemma r6_occ_probe_all:
  "\<forall>x\<in>ri_roles e. r6_probe (ri_occ_expr e) x"
proof (nominal_induct e rule: ri_input.strong_induct)
  case (RILeaf a)
  show ?case
  proof (rule ballI)
    fix x assume x: "x \<in> ri_roles (RILeaf a)"
    have xx: "x = []" using x by simp
    show "r6_probe (ri_occ_expr (RILeaf a)) x" unfolding ri_occ_Leaf xx r6_probe_def
    proof (rule exI[where x="\<lambda>_. 0"], rule allI)
      fix n :: int
      show "\<exists>b::int. ri_eval ((\<lambda>_::ri_role. 0)([] := b)) (RI_X []) = n"
        by (rule exI[where x=n]) simp
    qed
  qed
next
  case (RIAdd e f)
  show ?case
  proof (rule ballI)
    fix x assume x: "x \<in> ri_roles (RIAdd e f)"
    have v: "ri_expr_vars (ri_occ_expr (RIAdd e f)) = Cons False ` ri_roles e \<union> Cons True ` ri_roles f"
      by (simp only: ri_occ_vars ri_roles_Add)
    have xm: "x \<in> ri_expr_vars (ri_occ_expr (RIAdd e f))" by (simp only: ri_occ_vars, fact x)
    show "r6_probe (ri_occ_expr (RIAdd e f)) x"
    proof (rule r6_occ_binary[where e=e and f=f and F="\<lambda>a b. a + b" and c=0])
      show "r6_probe (ri_occ_expr e) y" if "y \<in> ri_roles e" for y
        by (rule RIAdd.hyps(1)[THEN bspec[where x=y]], fact that)
      show "r6_probe (ri_occ_expr f) y" if "y \<in> ri_roles f" for y
        by (rule RIAdd.hyps(2)[THEN bspec[where x=y]], fact that)
      show "ri_expr_vars (ri_occ_expr (RIAdd e f)) = Cons False ` ri_roles e \<union> Cons True ` ri_roles f" by (fact v)
      show "ri_eval w (ri_occ_expr (RIAdd e f)) = ri_eval w (ri_reindex (Cons False) (ri_occ_expr e)) + ri_eval w (ri_reindex (Cons True) (ri_occ_expr f))" for w by (simp only: ri_occ_Add ri_eval.simps)
      show "n + (0::int) = n" for n by simp
      show "(0::int) + n = n" for n by simp
      show "x \<in> ri_expr_vars (ri_occ_expr (RIAdd e f))" by (fact xm)
    qed
  qed
next
  case (RIMul e f)
  show ?case
  proof (rule ballI)
    fix x assume x: "x \<in> ri_roles (RIMul e f)"
    have v: "ri_expr_vars (ri_occ_expr (RIMul e f)) = Cons False ` ri_roles e \<union> Cons True ` ri_roles f"
      by (simp only: ri_occ_vars ri_roles_Mul)
    have xm: "x \<in> ri_expr_vars (ri_occ_expr (RIMul e f))" by (simp only: ri_occ_vars, fact x)
    show "r6_probe (ri_occ_expr (RIMul e f)) x"
    proof (rule r6_occ_binary[where e=e and f=f and F="\<lambda>a b. a * b" and c=1])
      show "r6_probe (ri_occ_expr e) y" if "y \<in> ri_roles e" for y
        by (rule RIMul.hyps(1)[THEN bspec[where x=y]], fact that)
      show "r6_probe (ri_occ_expr f) y" if "y \<in> ri_roles f" for y
        by (rule RIMul.hyps(2)[THEN bspec[where x=y]], fact that)
      show "ri_expr_vars (ri_occ_expr (RIMul e f)) = Cons False ` ri_roles e \<union> Cons True ` ri_roles f" by (fact v)
      show "ri_eval w (ri_occ_expr (RIMul e f)) = ri_eval w (ri_reindex (Cons False) (ri_occ_expr e)) * ri_eval w (ri_reindex (Cons True) (ri_occ_expr f))" for w by (simp only: ri_occ_Mul ri_eval.simps)
      show "n * (1::int) = n" for n by simp
      show "(1::int) * n = n" for n by simp
      show "x \<in> ri_expr_vars (ri_occ_expr (RIMul e f))" by (fact xm)
    qed
  qed
next
  case (RINeg e)
  show ?case
  proof (rule ballI)
    fix x assume x: "x \<in> ri_roles (RINeg e)"
    have xm: "x \<in> ri_roles e" by (fact x[unfolded ri_roles_Neg])
    have pr: "r6_probe (ri_occ_expr e) x" by (rule RINeg.hyps[THEN bspec[where x=x]], fact xm)
    show "r6_probe (ri_occ_expr (RINeg e)) x" unfolding ri_occ_Neg by (rule r6_probe_neg, fact pr)
  qed
qed

lemma r6_occ_probe:
  assumes x: "x \<in> ri_roles e"
  shows "r6_probe (ri_occ_expr e) x"
  by (rule r6_occ_probe_all[THEN bspec[where x=x]], fact x)

lemma r6_probe_essential:
  assumes pr: "r6_probe p x"
  shows "x \<in> ext_essential p"
proof -
  from pr[unfolded r6_probe_def] obtain u where u: "\<forall>n::int. \<exists>a::int. ri_eval (u(x := a)) p = n" by (elim exE)
  have ex0: "\<exists>a::int. ri_eval (u(x := a)) p = 0" by (rule u[THEN spec[where x=0]])
  have ex1: "\<exists>a::int. ri_eval (u(x := a)) p = 1" by (rule u[THEN spec[where x=1]])
  from ex0 obtain a where a: "ri_eval (u(x := a)) p = 0" by (elim exE)
  from ex1 obtain b where b: "ri_eval (u(x := b)) p = 1" by (elim exE)
  have diff: "ri_eval (u(x := a)) p \<noteq> ri_eval ((u(x := a))(x := b)) p"
    by (simp add: a b)
  have dep: "\<exists>v c. ri_eval v p \<noteq> ri_eval (v(x := c)) p"
    by (rule exI[where x="u(x := a)"], rule exI[where x=b], fact diff)
  show ?thesis by (rule ext_essential_semantic_dependency[THEN iffD2], fact dep)
qed

theorem ri_r6_occurrence_roles_essential:
  "ext_essential (ri_occ_expr e) = ri_roles e"
proof (rule equalityI)
  show "ext_essential (ri_occ_expr e) \<subseteq> ri_roles e" using ext_essential_subset[of "ri_occ_expr e"] by (simp only: ri_occ_vars)
  show "ri_roles e \<subseteq> ext_essential (ri_occ_expr e)"
  proof (rule subsetI)
    fix x assume x: "x \<in> ri_roles e"
    have pr: "r6_probe (ri_occ_expr e) x" by (rule r6_occ_probe, fact x)
    show "x \<in> ext_essential (ri_occ_expr e)" by (rule r6_probe_essential, fact pr)
  qed
qed

theorem ri_r6_occurrence_resources_essential:
  "ext_essential (ri_res_expr Occurrence e) = ri_resources Occurrence e"
proof (rule equalityI)
  show "ext_essential (ri_res_expr Occurrence e) \<subseteq> ri_resources Occurrence e"
    using ext_essential_subset[of "ri_res_expr Occurrence e"] by (simp only: ri_res_vars)
  show "ri_resources Occurrence e \<subseteq> ext_essential (ri_res_expr Occurrence e)"
  proof (rule subsetI)
    fix r assume r: "r \<in> ri_resources Occurrence e"
    have im: "r \<in> ri_mu Occurrence e ` ri_roles e" by (simp only: ri_mu_image, fact r)
    from im obtain x where r_eq: "r = ri_mu Occurrence e x" and x: "x \<in> ri_roles e" by (elim imageE)
    have inj: "inj_on (ri_mu Occurrence e) (ri_expr_vars (ri_occ_expr e))"
      unfolding ri_occ_vars by (rule inj_onI) (simp add: ri_mu_occ)
    have xm: "x \<in> ri_expr_vars (ri_occ_expr e)" by (simp only: ri_occ_vars, fact x)
    have pr: "r6_probe (ri_occ_expr e) x" by (rule r6_occ_probe, fact x)
    have rp: "r6_probe (ri_res_expr Occurrence e) r" unfolding ri_res_expr_def r_eq
      by (rule r6_probe_reindex, fact inj, fact xm, fact pr)
    show "r \<in> ext_essential (ri_res_expr Occurrence e)" by (rule r6_probe_essential, fact rp)
  qed
qed

end
