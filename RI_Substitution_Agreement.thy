theory RI_Substitution_Agreement
  imports RI_Process_Substitution_Typing
begin

text \<open>Agreement is required only on declared source names and
  variables. Total HOL functions outside those domains are immaterial.
  This is syntactic equality of substituted expressions, not equality
  modulo polynomial equivalence.\<close>

definition ri_maps_agree where
  "ri_maps_agree G T g s h t \<longleftrightarrow>
    (\<forall>a\<in>dom G. g a = h a) \<and> (\<forall>x\<in>dom T. s x = t x)"

lemma ri_maps_agree_name:
  assumes ag: "ri_maps_agree G T g s h t" and mem: "a \<in> dom G"
  shows "g a = h a"
  using ag mem unfolding ri_maps_agree_def by auto
lemma ri_maps_agree_value:
  assumes ag: "ri_maps_agree G T g s h t" and mem: "x \<in> dom T"
  shows "s x = t x"
  using ag mem unfolding ri_maps_agree_def by auto

lemma ri_maps_agree_sym:
  "ri_maps_agree G T g s h t \<Longrightarrow> ri_maps_agree G T h t g s"
  unfolding ri_maps_agree_def by auto

lemma ri_maps_agree_name_lift:
  assumes ag: "ri_maps_agree G T g s h t"
  shows "ri_maps_agree (G(a := Some K)) T (g(a := b)) s (h(a := b)) t"
  using ag unfolding ri_maps_agree_def ri_scope_dom_update
  by (auto simp: fun_upd_apply)
lemma ri_maps_agree_value_lift:
  assumes ag: "ri_maps_agree G T g s h t"
  shows "ri_maps_agree G (T(x := Some D)) g (s(x := v)) h (t(x := v))"
  using ag unfolding ri_maps_agree_def ri_scope_dom_update
  by (auto simp: fun_upd_apply)

lemma ri_subst_pair_agree:
  assumes pair: "ri_subst_pair G T H U g s"
      and ag: "ri_maps_agree G T g s h t"
  shows "ri_subst_pair G T H U h t"
proof -
  have mg: "ri_typed_map G H g" by (rule ri_subst_pair_name[OF pair])
  have vs: "ri_typed_vsubst T U s" by (rule ri_subst_pair_value[OF pair])
  have n: "ri_typed_map G H h"
  proof (unfold ri_typed_map_def, intro conjI allI impI)
    show "finite (dom G)" by (rule ri_subst_pair_finite(1)[OF pair])
    show "finite (dom H)" by (rule ri_subst_pair_finite(3)[OF pair])
    fix a K assume decl: "G a = Some K"
    have mem: "a \<in> dom G" using decl by (simp add: dom_def)
    have eq: "g a = h a" by (rule ri_maps_agree_name[OF ag mem])
    have dest: "H (g a) = Some K" by (rule ri_typed_map_kind[OF mg decl])
    show "H (h a) = Some K" by (rule dest[unfolded eq])
  qed
  have v: "ri_typed_vsubst T U t"
  proof (unfold ri_typed_vsubst_def, intro conjI allI impI)
    show "finite (dom T)" by (rule ri_subst_pair_finite(2)[OF pair])
    show "finite (dom U)" by (rule ri_subst_pair_finite(4)[OF pair])
    fix x D assume decl: "T x = Some D"
    have mem: "x \<in> dom T" using decl by (simp add: dom_def)
    have eq: "s x = t x" by (rule ri_maps_agree_value[OF ag mem])
    have dest: "ri_value_adm U (s x) D" by (rule ri_typed_vsubst_at[OF vs decl])
    show "ri_value_adm U (t x) D" by (rule dest[unfolded eq])
  qed
  show ?thesis unfolding ri_subst_pair_def by (rule conjI[OF n v])
qed

lemma ri_rename_agree_dim:
  assumes dim: "ri_input_dim G e D"
      and ag: "\<And>a. a \<in> dom G \<Longrightarrow> g a = h a"
  shows "ri_rename g e = ri_rename h e"
  using dim ag
proof (induction rule: ri_input_dim.induct)
  case (Leaf G a D)
  have mem: "a \<in> dom G" using Leaf.hyps by (simp add: dom_def)
  have eq: "g a = h a" by (rule Leaf.prems, rule mem)
  show ?case by (simp only: ri_rename_Leaf eq)
next
  case Add
  note left = Add.IH(1)[OF Add.prems]
  note right = Add.IH(2)[OF Add.prems]
  show ?case by (simp only: ri_rename_Add left right)
next
  case Mul
  note left = Mul.IH(1)[OF Mul.prems]
  note right = Mul.IH(2)[OF Mul.prems]
  show ?case by (simp only: ri_rename_Mul left right)
next
  case Neg
  show ?case unfolding ri_rename_Neg
    by (rule arg_cong, rule Neg.IH, rule Neg.prems)
qed

lemma ri_subst_expr_agree:
  assumes ag: "\<And>x. x \<in> ri_expr_vars v \<Longrightarrow> s x = t x"
  shows "ri_subst_expr s c v = ri_subst_expr t c v"
  using ag by (induction v) auto

lemma ri_guard_map_agree:
  assumes ag: "\<And>a. a \<in> ri_guard_atoms c \<Longrightarrow> f a = g a"
  shows "ri_guard_map f c = ri_guard_map g c"
  using ag by (induction c) auto

lemma ri_ncond_rename_agree:
  assumes ag: "\<And>a. a \<in> ri_ncond_names c \<Longrightarrow> g a = h a"
  shows "ri_ncond_rename g c = ri_ncond_rename h c"
  unfolding ri_ncond_rename_def
proof (rule ri_guard_map_agree)
  fix a assume mem: "a \<in> ri_guard_atoms c"
  obtain n m where a: "a = (n,m)" by (cases a) auto
  have pair_mem: "(n,m) \<in> ri_guard_atoms c" by (rule mem[unfolded a])
  have n: "n \<in> ri_ncond_names c"
    unfolding ri_ncond_names_def
    by (rule UN_I[OF pair_mem], simp)
  have m: "m \<in> ri_ncond_names c"
    unfolding ri_ncond_names_def
    by (rule UN_I[OF pair_mem], simp)
  show "ri_natom_rename g a = ri_natom_rename h a"
    by (simp only: a ri_natom_rename.simps ag[OF n] ag[OF m])
qed

lemma ri_vcond_subst_agree:
  assumes ag: "\<And>x. x \<in> ri_vcond_vars c \<Longrightarrow> s x = t x"
  shows "ri_vcond_subst s c = ri_vcond_subst t c"
  unfolding ri_vcond_subst_def
proof (rule ri_guard_map_agree)
  fix a assume mem: "a \<in> ri_guard_atoms c"
  obtain b v w where a: "a = (b,(v,w))" by (cases a) (auto split: prod.splits)
  have sub: "ri_expr_vars v \<union> ri_expr_vars w \<subseteq> ri_vcond_vars c"
    unfolding ri_vcond_vars_def using mem a by auto
  have v: "ri_subst_expr s id v = ri_subst_expr t id v"
    by (rule ri_subst_expr_agree, rule ag, rule subsetD[OF sub], rule UnI1, assumption)
  have w: "ri_subst_expr s id w = ri_subst_expr t id w"
    by (rule ri_subst_expr_agree, rule ag, rule subsetD[OF sub], rule UnI2, assumption)
  show "ri_vatom_subst s a = ri_vatom_subst t a"
    by (simp only: a ri_vatom_subst.simps v w)
qed

lemma ri_proc_subst_agree:
  assumes r: "ri_proc_subst G T H U g s P Q"
      and ag: "ri_maps_agree G T g s h t"
  shows "ri_proc_subst G T H U h t P Q"
  using r ag
proof (induction arbitrary: h t rule: ri_proc_subst.induct)

  case PSZero
  show ?case by (rule ri_proc_subst.PSZero, rule ri_subst_pair_agree,
      rule PSZero.hyps, rule PSZero.prems)
next
  case PSPar
  show ?case by (rule ri_proc_subst.PSPar, rule ri_subst_pair_agree,
      rule PSPar.hyps(1), rule PSPar.prems,
      rule PSPar.IH(1), rule PSPar.prems, rule PSPar.IH(2), rule PSPar.prems)
next
  case PSRep
  show ?case by (rule ri_proc_subst.PSRep, rule ri_subst_pair_agree,
      rule PSRep.hyps(1), rule PSRep.prems, rule PSRep.IH, rule PSRep.prems)
next
  case PSNew
  show ?case by (rule ri_proc_subst.PSNew, rule ri_subst_pair_agree,
      rule PSNew.hyps(1), rule PSNew.prems,
      rule PSNew.hyps(2), rule PSNew.hyps(3),
      rule PSNew.IH, rule ri_maps_agree_name_lift, rule PSNew.prems)
next
  case (PSNIn G T H U g s a n m K P P')
  have mem: "a \<in> dom G" using PSNIn.hyps(2) by (simp add: dom_def)
  have eq: "g a = h a" by (rule ri_maps_agree_name[OF PSNIn.prems mem])
  show ?case unfolding eq
    by (rule ri_proc_subst.PSNIn, rule ri_subst_pair_agree,
      rule PSNIn.hyps(1), rule PSNIn.prems,
      rule PSNIn.hyps(2), rule PSNIn.hyps(3), rule PSNIn.hyps(4),
      rule PSNIn.IH, rule ri_maps_agree_name_lift, rule PSNIn.prems)
next
  case (PSNOut G T H U g s a n K)
  have am: "a \<in> dom G" using PSNOut.hyps(2) by (simp add: dom_def)
  have nm: "n \<in> dom G" using PSNOut.hyps(3) by (simp add: dom_def)
  have ae: "g a = h a" by (rule ri_maps_agree_name[OF PSNOut.prems am])
  have ne: "g n = h n" by (rule ri_maps_agree_name[OF PSNOut.prems nm])
  show ?case unfolding ae ne
    by (rule ri_proc_subst.PSNOut, rule ri_subst_pair_agree,
      rule PSNOut.hyps(1), rule PSNOut.prems, rule PSNOut.hyps(2), rule PSNOut.hyps(3))
next
  case (PSVIn G T H U g s e D x y P P')
  have eq: "ri_rename g e = ri_rename h e"
    by (rule ri_rename_agree_dim, rule PSVIn.hyps(2),
        rule ri_maps_agree_name, rule PSVIn.prems, assumption)
  show ?case unfolding eq
    by (rule ri_proc_subst.PSVIn, rule ri_subst_pair_agree,
      rule PSVIn.hyps(1), rule PSVIn.prems,
      rule PSVIn.hyps(2), rule PSVIn.hyps(3), rule PSVIn.hyps(4),
      rule PSVIn.IH, rule ri_maps_agree_value_lift, rule PSVIn.prems)
next
  case (PSVOut G T H U g s a D v)
  have mem: "a \<in> dom G" using PSVOut.hyps(2) by (simp add: dom_def)
  have eq: "g a = h a" by (rule ri_maps_agree_name[OF PSVOut.prems mem])
  have sub: "ri_expr_vars v \<subseteq> dom T" by (rule ri_value_vars_declared[OF PSVOut.hyps(3)])
  have ve: "ri_subst_expr s id v = ri_subst_expr t id v"
    by (rule ri_subst_expr_agree, rule ri_maps_agree_value, rule PSVOut.prems,
        rule subsetD[OF sub], assumption)
  show ?case unfolding eq ve
    by (rule ri_proc_subst.PSVOut, rule ri_subst_pair_agree,
      rule PSVOut.hyps(1), rule PSVOut.prems, rule PSVOut.hyps(2), rule PSVOut.hyps(3))
next
  case (PSNGuard G T H U g s c P P')
  have sub: "ri_ncond_names c \<subseteq> dom G" by (rule ri_ncond_wf_names[OF PSNGuard.hyps(2)])
  have eq: "ri_ncond_rename g c = ri_ncond_rename h c"
    by (rule ri_ncond_rename_agree, rule ri_maps_agree_name, rule PSNGuard.prems,
        rule subsetD[OF sub], assumption)
  show ?case unfolding eq
    by (rule ri_proc_subst.PSNGuard, rule ri_subst_pair_agree,
      rule PSNGuard.hyps(1), rule PSNGuard.prems,
      rule PSNGuard.hyps(2), rule PSNGuard.IH, rule PSNGuard.prems)
next
  case (PSVGuard G T H U g s c P P')
  have sub: "ri_vcond_vars c \<subseteq> dom T" by (rule ri_vcond_wf_vars[OF PSVGuard.hyps(2)])
  have eq: "ri_vcond_subst s c = ri_vcond_subst t c"
    by (rule ri_vcond_subst_agree, rule ri_maps_agree_value, rule PSVGuard.prems,
        rule subsetD[OF sub], assumption)
  show ?case unfolding eq
    by (rule ri_proc_subst.PSVGuard, rule ri_subst_pair_agree,
      rule PSVGuard.hyps(1), rule PSVGuard.prems,
      rule PSVGuard.hyps(2), rule PSVGuard.IH, rule PSVGuard.prems)
qed

lemma ri_proc_subst_agree_iff:
  assumes ag: "ri_maps_agree G T g s h t"
  shows "ri_proc_subst G T H U g s P Q \<longleftrightarrow> ri_proc_subst G T H U h t P Q"
proof (rule iffI)
  assume r: "ri_proc_subst G T H U g s P Q"
  show "ri_proc_subst G T H U h t P Q" by (rule ri_proc_subst_agree[OF r ag])
next
  assume r: "ri_proc_subst G T H U h t P Q"
  show "ri_proc_subst G T H U g s P Q"
    by (rule ri_proc_subst_agree, rule r, rule ri_maps_agree_sym[OF ag])
qed

end
