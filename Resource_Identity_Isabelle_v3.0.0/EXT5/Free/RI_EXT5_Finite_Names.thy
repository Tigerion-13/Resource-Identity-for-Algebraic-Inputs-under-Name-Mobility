theory RI_EXT5_Finite_Names
  imports "RI_EXT5_Obstruction.RI_EXT5_Obstruction"
begin

abbreviation ri_ext_perm :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> bool" where
  "ri_ext_perm p \<equiv> bij p \<and> d6_finite_change p"

lemma ri_ext_finite_restrict:
  assumes fin: "finite A"
  shows "d6_finite_change (\<lambda>a. if a \<in> A then f a else a)"
proof -
  have sub: "{a. (if a \<in> A then f a else a) \<noteq> a} \<subseteq> A" by auto
  show ?thesis unfolding d6_finite_change_def
    by (rule finite_subset, fact sub, fact fin)
qed

lemma ri_ext_finite_label_injection:
  assumes fin: "finite A"
  shows "\<exists>l :: 'a \<Rightarrow> ri_name. inj_on l A"
  using fin
proof (induction A rule: finite_induct)
  case empty
  show ?case by (rule exI[where x="\<lambda>_. undefined"], simp add: inj_on_def)
next
  case (insert a A)
  from insert.IH obtain l :: "'a \<Rightarrow> ri_name" where inj: "inj_on l A" by (elim exE)
  have fin: "finite (l ` A)" using insert.hyps(1) by simp
  obtain b where b: "b \<notin> l ` A" using d6_fresh_name[OF fin] by (elim exE)
  show ?case
  proof (rule exI[where x="l(a := b)"], rule inj_onI)
    fix x y assume x: "x \<in> insert a A" and y: "y \<in> insert a A"
      and eq: "(l(a := b)) x = (l(a := b)) y"
    show "x = y" using x y eq b insert.hyps(2) inj
      by (auto simp: inj_on_def split: if_splits)
  qed
qed

abbreviation ri_ext_swap :: "ri_name \<Rightarrow> ri_name \<Rightarrow> ri_name \<Rightarrow> ri_name" where
  "ri_ext_swap a b \<equiv> (\<lambda>x. if x = a then b else if x = b then a else x)"

lemma ri_ext_swap_perm: "ri_ext_perm (ri_ext_swap a b)"
proof (rule conjI)
  show "bij (ri_ext_swap a b)"
  proof (rule rw3_bij_inverse[where g="ri_ext_swap a b"])
    show "\<And>x. x \<in> UNIV \<Longrightarrow> ri_ext_swap a b x \<in> UNIV" by (rule UNIV_I)
    show "\<And>x. x \<in> UNIV \<Longrightarrow> ri_ext_swap a b x \<in> UNIV" by (rule UNIV_I)
    show "\<And>x. x \<in> UNIV \<Longrightarrow> ri_ext_swap a b (ri_ext_swap a b x) = x" by auto
    show "\<And>x. x \<in> UNIV \<Longrightarrow> ri_ext_swap a b (ri_ext_swap a b x) = x" by auto
  qed
  have sub: "{x. ri_ext_swap a b x \<noteq> x} \<subseteq> {a,b}" by auto
  show "d6_finite_change (ri_ext_swap a b)" unfolding d6_finite_change_def
    by (rule finite_subset, fact sub, simp)
qed

lemma ri_ext_perm_extend:
  fixes f :: "ri_name \<Rightarrow> ri_name"
  assumes fin: "finite A" and inj: "inj_on f A"
  shows "\<exists>p. ri_ext_perm p \<and> (\<forall>a\<in>A. p a = f a)"
  using fin inj
proof (induction A rule: finite_induct)
  case empty
  have perm_id: "ri_ext_perm id"
  proof (rule conjI)
    show "bij (id :: ri_name \<Rightarrow> ri_name)"
      by (simp add: bij_betw_def inj_on_def)
    show "d6_finite_change id" by (fact d6_finite_change_id)
  qed
  show ?case
  proof (rule exI[where x=id], rule conjI)
    show "ri_ext_perm id" by (fact perm_id)
    show "\<forall>a\<in>{}. id a = f a" by simp
  qed
next
  case (insert a A)
  have injA: "inj_on f A" using insert.prems by (auto simp: inj_on_def)
  obtain p where pb: "bij p" and pf: "d6_finite_change p" and agree: "\<forall>x\<in>A. p x = f x"
    using insert.IH[OF injA] by (elim exE conjE)
  let ?s = "ri_ext_swap (p a) (f a)"
  have sp: "ri_ext_perm ?s" by (rule ri_ext_swap_perm)
  have sb: "bij ?s" by (rule sp[THEN conjunct1])
  have sf: "d6_finite_change ?s" by (rule sp[THEN conjunct2])
  have pj: "inj_on p UNIV" using pb unfolding bij_betw_def by (rule conjunct1)
  have aa: "a \<notin> A" by (fact insert.hyps(2))
  show ?case
  proof (rule exI[where x="?s \<circ> p"], rule conjI)
    show "ri_ext_perm (?s \<circ> p)"
    proof (rule conjI)
      show "bij (?s \<circ> p)" by (rule bij_betw_trans, fact pb, fact sb)
      show "d6_finite_change (?s \<circ> p)" by (rule d6_finite_change_comp, fact pf, fact sf)
    qed
    show "\<forall>x\<in>insert a A. (?s \<circ> p) x = f x"
    proof (rule ballI)
      fix x assume x: "x \<in> insert a A"
      show "(?s \<circ> p) x = f x"
      proof (cases "x = a")
        case True
        then show ?thesis by (simp add: comp_apply)
      next
        case False
        have xA: "x \<in> A" using x False by simp
        have eq: "p x = f x" by (rule agree[THEN bspec[where x=x]], fact xA)
        have px: "p x \<noteq> p a" using pj False by (auto simp: inj_on_def)
        have fx: "f x \<noteq> f a" using insert.prems xA False by (auto simp: inj_on_def)
        show ?thesis using px fx eq by (simp add: comp_apply)
      qed
    qed
  qed
qed

end
