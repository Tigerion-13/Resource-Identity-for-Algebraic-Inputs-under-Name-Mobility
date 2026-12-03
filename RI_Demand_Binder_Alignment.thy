theory RI_Demand_Binder_Alignment
  imports RI_Binding_Semantic_Lifting
begin

text \<open>Finite value-variable alignment, including overlapping binder
sets. Only value atoms are swapped; all names and handles remain fixed.\<close>
definition ri_value_only_perm :: "perm \<Rightarrow> bool" where
  "ri_value_only_perm p \<longleftrightarrow>
    (\<forall>a::ri_name. p \<bullet> a = a) \<and> (\<forall>h::ri_handle. p \<bullet> h = h)"

lemma ri_value_only_zero: "ri_value_only_perm 0"
  unfolding ri_value_only_perm_def by (simp add: permute_zero)

lemma ri_value_only_plus:
  assumes p: "ri_value_only_perm p" and q: "ri_value_only_perm q"
  shows "ri_value_only_perm (q + p)"
  using p q unfolding ri_value_only_perm_def permute_plus by auto

lemma ri_value_only_swap:
  fixes a b :: ri_vvar
  shows "ri_value_only_perm (atom a \<rightleftharpoons> atom b)"
proof (unfold ri_value_only_perm_def, rule conjI)
  show "\<forall>x::ri_name. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
  proof (rule allI)
    fix x :: ri_name
    have fr: "atom a \<sharp> x" "atom b \<sharp> x" by (simp_all add: fresh_def supp_at_base)
    show "(atom a \<rightleftharpoons> atom b) \<bullet> x = x"
      by (rule swap_fresh_fresh, fact fr(1), fact fr(2))
  qed
  show "\<forall>h::ri_handle. (atom a \<rightleftharpoons> atom b) \<bullet> h = h"
  proof (rule allI)
    fix h :: ri_handle
    have fr: "atom a \<sharp> h" "atom b \<sharp> h" by (simp_all add: fresh_def supp_at_base)
    show "(atom a \<rightleftharpoons> atom b) \<bullet> h = h"
      by (rule swap_fresh_fresh, fact fr(1), fact fr(2))
  qed
qed

lemma ri_value_swap_base_fixes:
  fixes a b :: ri_vvar
  assumes a: "a \<notin> dom T" and b: "b \<notin> dom T"
  shows "ri_base_fixes (atom a \<rightleftharpoons> atom b) G T"
proof (unfold ri_base_fixes_def, rule conjI)
  show "\<forall>x\<in>dom G. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_name assume "x \<in> dom G"
    show "(atom a \<rightleftharpoons> atom b) \<bullet> x = x"
      by (rule spec[where x=x], fact ri_value_only_swap[of a b, unfolded ri_value_only_perm_def, THEN conjunct1])
  qed
  show "\<forall>x\<in>dom T. (atom a \<rightleftharpoons> atom b) \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar assume x: "x \<in> dom T"
    have ax: "a \<noteq> x" using a x by auto
    have bx: "b \<noteq> x" using b x by auto
    have na: "atom a \<noteq> atom x" using ax by simp
    have nb: "atom b \<noteq> atom x" using bx by simp
    show "(atom a \<rightleftharpoons> atom b) \<bullet> x = x"
      by (rule ri_swap_fix_atom, fact na, fact nb)
  qed
qed

lemma ri_binder_align_finite:
  fixes c d :: "'a \<Rightarrow> ri_vvar"
  assumes fin: "finite A" and ic: "inj_on c A" and idd: "inj_on d A"
    and fc: "c ` A \<inter> dom T = {}" and fd: "d ` A \<inter> dom T = {}"
  shows "\<exists>p. ri_base_fixes p G T \<and> (\<forall>h\<in>A. p \<bullet> c h = d h) \<and> ri_value_only_perm p"
  using fin ic idd fc fd
proof (induction A rule: finite_induct)
  case empty
  show ?case by (rule exI[where x=0]) (simp add: ri_base_fixes_zero ri_value_only_zero)
next
  case (insert h A)
  have ic: "inj_on c A"
  proof (rule inj_onI)
    fix j l :: 'a
    assume j: "j \<in> A" and l: "l \<in> A" and eq: "c j = c l"
    have ji: "j \<in> insert h A" by (rule insertI2, rule j)
    have li: "l \<in> insert h A" by (rule insertI2, rule l)
    show "j = l"
      by (rule inj_onD, rule insert.prems(1), rule eq, rule ji, rule li)
  qed
  have idd: "inj_on d A"
  proof (rule inj_onI)
    fix j l :: 'a
    assume j: "j \<in> A" and l: "l \<in> A" and eq: "d j = d l"
    have ji: "j \<in> insert h A" by (rule insertI2, rule j)
    have li: "l \<in> insert h A" by (rule insertI2, rule l)
    show "j = l"
      by (rule inj_onD, rule insert.prems(2), rule eq, rule ji, rule li)
  qed
  have fc: "c ` A \<inter> dom T = {}" using insert.prems(3) by auto
  have fd: "d ` A \<inter> dom T = {}" using insert.prems(4) by auto
  have ex: "\<exists>p. ri_base_fixes p G T \<and> (\<forall>j\<in>A. p \<bullet> c j = d j) \<and> ri_value_only_perm p"
    by (rule insert.IH, rule ic, rule idd, rule fc, rule fd)
  from ex obtain p where base: "ri_base_fixes p G T" and aligned: "\<forall>j\<in>A. p \<bullet> c j = d j"
    and only_values: "ri_value_only_perm p"
    by (elim exE conjE)
  let ?a = "p \<bullet> c h"
  let ?b = "d h"
  let ?s = "(atom ?a \<rightleftharpoons> atom ?b)"
  have cfr: "c h \<notin> dom T" using insert.prems(3) by auto
  have bfr: "?b \<notin> dom T" using insert.prems(4) by auto
  have afr: "?a \<notin> dom T"
  proof (rule notI)
    assume mem: "?a \<in> dom T"
    have pp: "p \<bullet> ?a = ?a" by (rule bspec, fact base[unfolded ri_base_fixes_def, THEN conjunct2], rule mem)
    have eq: "?a = c h" by (rule ri_boundary_perm_eq[THEN iffD1], rule pp)
    have bad: "c h \<in> dom T" by (fact mem[unfolded eq])
    show False using cfr bad by contradiction
  qed
  have sf: "ri_base_fixes ?s G T" by (rule ri_value_swap_base_fixes, fact afr, fact bfr)
  have base': "ri_base_fixes (?s + p) G T" by (rule ri_base_fixes_plus, rule sf, rule base)
  have mapped: "(?s + p) \<bullet> c h = d h"
    unfolding permute_plus by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have all: "\<forall>j\<in>insert h A. (?s + p) \<bullet> c j = d j"
  proof (rule ballI)
    fix j assume j: "j \<in> insert h A"
    show "(?s + p) \<bullet> c j = d j"
    proof (cases "j = h")
      case True show ?thesis unfolding True by (rule mapped)
    next
      case False
      have jA: "j \<in> A" using j False by simp
      have at: "p \<bullet> c j = d j" by (rule bspec, rule aligned, rule jA)
      have cne: "c j \<noteq> c h"
      proof (rule notI)
        assume eq: "c j = c h"
        have "j = h" by (rule inj_onD, rule insert.prems(1), rule eq, rule j, simp)
        with False show False by contradiction
      qed
      have dne: "d j \<noteq> d h"
      proof (rule notI)
        assume eq: "d j = d h"
        have "j = h" by (rule inj_onD, rule insert.prems(2), rule eq, rule j, simp)
        with False show False by contradiction
      qed
      have ane: "d j \<noteq> ?a"
        unfolding at[symmetric] ri_boundary_perm_eq by (fact cne)
      have fresh_a: "atom ?a \<sharp> d j" using ane by (auto simp: fresh_def supp_at_base)
      have fresh_b: "atom ?b \<sharp> d j" using dne by (auto simp: fresh_def supp_at_base)
      have fixed: "?s \<bullet> d j = d j" by (rule swap_fresh_fresh, rule fresh_a, rule fresh_b)
      show ?thesis by (simp only: permute_plus at fixed)
    qed
  qed
  show ?case by (rule exI[where x="?s + p"], rule conjI, rule base', rule conjI, rule all,
        rule ri_value_only_plus, rule only_values, rule ri_value_only_swap)
qed

end
