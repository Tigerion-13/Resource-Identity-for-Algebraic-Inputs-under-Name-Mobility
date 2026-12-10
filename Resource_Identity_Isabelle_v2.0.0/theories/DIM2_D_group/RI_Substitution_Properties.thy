theory RI_Substitution_Properties
  imports RI_Process_Substitution_Typing
begin

section \<open>Substitution Agreement\<close>

(* Source theory: RI_Substitution_Agreement (v1.1.0). Original body follows. *)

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


section \<open>Substitution Transport\<close>

(* Source theory: RI_Substitution_Transport (v1.1.0). Original body follows. *)

text \<open>Independent source and target permutations. This is deliberately
  stronger than diagonal equivariance: it can move the two binders of a
  substitution derivation independently. No support restriction is placed
  on either total function.\<close>

definition ri_bimap :: "perm \<Rightarrow> perm \<Rightarrow> ('a::pt \<Rightarrow> 'b::pt) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "ri_bimap p q f x = q \<bullet> f ((-p) \<bullet> x)"

lemma ri_bimap_at [simp]:
  "ri_bimap p q f (p \<bullet> x) = q \<bullet> f x"
  by (simp only: ri_bimap_def permute_minus_cancel)

lemma ri_bimap_update:
  "ri_bimap p q (f(x := v)) = (ri_bimap p q f)(p \<bullet> x := q \<bullet> v)"
proof (rule ext)
  fix y
  have eq: "((-p) \<bullet> y = x) = (y = p \<bullet> x)"
  proof (rule iffI)
    assume h: "(-p) \<bullet> y = x"
    have "p \<bullet> ((-p) \<bullet> y) = p \<bullet> x" by (simp only: h)
    then show "y = p \<bullet> x" by simp
  next
    assume h: "y = p \<bullet> x"
    show "(-p) \<bullet> y = x" unfolding h by (rule permute_minus_cancel)
  qed
  show "ri_bimap p q (f(x := v)) y = ((ri_bimap p q f)(p \<bullet> x := q \<bullet> v)) y"
    unfolding ri_bimap_def fun_upd_apply eq
    by (cases "y = p \<bullet> x") simp_all
qed

lemma ri_subst_pair_bimap:
  assumes pair: "ri_subst_pair G T H U g s"
  shows "ri_subst_pair (p \<bullet> G) (p \<bullet> T) (q \<bullet> H) (q \<bullet> U)
      (ri_bimap p q g) (ri_bimap p q s)"
proof -
  have mg: "ri_typed_map G H g" by (rule ri_subst_pair_name[OF pair])
  have vs: "ri_typed_vsubst T U s" by (rule ri_subst_pair_value[OF pair])
  have n: "ri_typed_map (p \<bullet> G) (q \<bullet> H) (ri_bimap p q g)"
  proof (unfold ri_typed_map_def, intro conjI allI impI)
    show "finite (dom (p \<bullet> G))" by (rule ri_ctx_perm_finite, rule ri_subst_pair_finite(1)[OF pair])
    show "finite (dom (q \<bullet> H))" by (rule ri_ctx_perm_finite, rule ri_subst_pair_finite(3)[OF pair])
    fix a K assume decl: "(p \<bullet> G) a = Some K"
    have orig: "G ((-p) \<bullet> a) = Some K"
      using decl by (simp add: permute_fun_def permute_pure)
    have dest: "H (g ((-p) \<bullet> a)) = Some K"
      by (rule ri_typed_map_kind[OF mg orig])
    have moved: "(q \<bullet> H) (q \<bullet> g ((-p) \<bullet> a)) = Some K"
      by (rule ri_ctx_decl_perm, rule dest)
    show "(q \<bullet> H) (ri_bimap p q g a) = Some K"
      unfolding ri_bimap_def by (rule moved)
  qed
  have v: "ri_typed_vsubst (p \<bullet> T) (q \<bullet> U) (ri_bimap p q s)"
  proof (unfold ri_typed_vsubst_def, intro conjI allI impI)
    show "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite, rule ri_subst_pair_finite(2)[OF pair])
    show "finite (dom (q \<bullet> U))" by (rule ri_ctx_perm_finite, rule ri_subst_pair_finite(4)[OF pair])
    fix x D assume decl: "(p \<bullet> T) x = Some D"
    have orig: "T ((-p) \<bullet> x) = Some D"
      using decl by (simp add: permute_fun_def permute_pure)
    have dest: "ri_value_adm U (s ((-p) \<bullet> x)) D"
      by (rule ri_typed_vsubst_at[OF vs orig])
    have moved: "ri_value_adm (q \<bullet> U) (q \<bullet> s ((-p) \<bullet> x)) D"
      by (rule ri_value_adm_perm_forward, rule ri_subst_pair_finite(4)[OF pair], rule dest)
    show "ri_value_adm (q \<bullet> U) (ri_bimap p q s x) D"
      unfolding ri_bimap_def by (rule moved)
  qed
  show ?thesis unfolding ri_subst_pair_def by (rule conjI[OF n v])
qed

lemma ri_rename_bimap:
  "ri_rename (ri_bimap p q g) (p \<bullet> e) = q \<bullet> ri_rename g e"
  by (nominal_induct e rule: ri_input.strong_induct)
    (simp_all only: ri_input.perm_simps ri_rename_Leaf ri_rename_Add ri_rename_Mul ri_rename_Neg ri_bimap_at)

lemma ri_value_subst_bimap:
  fixes v :: ri_value_expression
  shows "ri_subst_expr (ri_bimap p q s) id (p \<bullet> v) = q \<bullet> ri_subst_expr s id v"
  by (induction v) (simp_all only: ri_expr_perm ri_subst_expr.simps ri_bimap_at id_apply)

lemma ri_guard_map_compose:
  "ri_guard_map f (ri_guard_map g c) = ri_guard_map (\<lambda>a. f (g a)) c"
  by (induction c) simp_all

lemma ri_ncond_rename_bimap:
  fixes c :: ri_ncond
  shows "ri_ncond_rename (ri_bimap p q g) (p \<bullet> c) = q \<bullet> ri_ncond_rename g c"
proof -
  have at: "ri_natom_rename (ri_bimap p q g) (p \<bullet> a) = q \<bullet> ri_natom_rename g a"
    for a :: "ri_name \<times> ri_name"
    by (cases a) (simp only: permute_prod.simps ri_natom_rename.simps ri_bimap_at)
  show ?thesis
    unfolding ri_ncond_rename_def permute_ri_guard_def ri_guard_map_compose
    by (rule ri_guard_map_agree, rule at)
qed

lemma ri_vcond_subst_bimap:
  fixes c :: ri_vcond
  shows "ri_vcond_subst (ri_bimap p q s) (p \<bullet> c) = q \<bullet> ri_vcond_subst s c"
proof -
  have at: "ri_vatom_subst (ri_bimap p q s) (p \<bullet> a) = q \<bullet> ri_vatom_subst s a"
    for a :: ri_vatom
  proof -
    obtain b v w where a: "a = (b,(v,w))" by (cases a) (auto split: prod.splits)
    show ?thesis unfolding a
      by (simp only: permute_prod.simps permute_pure ri_vatom_subst.simps ri_value_subst_bimap)
  qed
  show ?thesis
    unfolding ri_vcond_subst_def permute_ri_guard_def ri_guard_map_compose
    by (rule ri_guard_map_agree, rule at)
qed

text \<open>All ten constructors are transported at once, with a separate
  permutation for each endpoint. The update equalities are applied to the
  inductive hypothesis before rule matching, not unfolded into if terms.\<close>
lemma ri_proc_subst_bimap:
  assumes r: "ri_proc_subst G T H U g s P Q"
  shows "ri_proc_subst (p \<bullet> G) (p \<bullet> T) (q \<bullet> H) (q \<bullet> U)
    (ri_bimap p q g) (ri_bimap p q s) (p \<bullet> P) (q \<bullet> Q)"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_subst.PSZero, rule ri_subst_pair_bimap, rule PSZero.hyps)
next
  case PSPar
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_subst.PSPar, rule ri_subst_pair_bimap, rule PSPar.hyps(1),
        rule PSPar.IH(1), rule PSPar.IH(2))
next
  case PSRep
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_proc_subst.PSRep, rule ri_subst_pair_bimap, rule PSRep.hyps(1), rule PSRep.IH)
next
  case PSNew
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_proc_subst.PSNew, rule ri_subst_pair_bimap, rule PSNew.hyps(1),
        rule ri_ctx_absent_perm, rule PSNew.hyps(2),
        rule ri_ctx_absent_perm, rule PSNew.hyps(3),
        rule PSNew.IH[unfolded ri_ctx_update_perm ri_bimap_update])
next
  case (PSNIn G T H U g s a n m K P P')
  have eq: "ri_bimap p q g (p \<bullet> a) = q \<bullet> g a" by (rule ri_bimap_at)
  show ?case unfolding ri_proc.perm_simps permute_pure eq[symmetric]
    by (rule ri_proc_subst.PSNIn, rule ri_subst_pair_bimap, rule PSNIn.hyps(1),
        rule ri_ctx_decl_perm, rule PSNIn.hyps(2),
        rule ri_ctx_absent_perm, rule PSNIn.hyps(3),
        rule ri_ctx_absent_perm, rule PSNIn.hyps(4),
        rule PSNIn.IH[unfolded ri_ctx_update_perm ri_bimap_update])
next
  case (PSNOut G T H U g s a n K)
  have ae: "ri_bimap p q g (p \<bullet> a) = q \<bullet> g a" by (rule ri_bimap_at)
  have ne: "ri_bimap p q g (p \<bullet> n) = q \<bullet> g n" by (rule ri_bimap_at)
  show ?case unfolding ri_proc.perm_simps ae[symmetric] ne[symmetric]
    by (rule ri_proc_subst.PSNOut, rule ri_subst_pair_bimap, rule PSNOut.hyps(1),
        rule ri_ctx_decl_perm, rule PSNOut.hyps(2), rule ri_ctx_decl_perm, rule PSNOut.hyps(3))
next
  case (PSVIn G T H U g s e D x y P P')
  have eq: "ri_rename (ri_bimap p q g) (p \<bullet> e) = q \<bullet> ri_rename g e"
    by (rule ri_rename_bimap)
  show ?case unfolding ri_proc.perm_simps eq[symmetric]
    by (rule ri_proc_subst.PSVIn, rule ri_subst_pair_bimap, rule PSVIn.hyps(1),
        rule ri_input_dim_perm_forward, rule ri_subst_pair_finite(1)[OF PSVIn.hyps(1)], rule PSVIn.hyps(2),
        rule ri_ctx_absent_perm, rule PSVIn.hyps(3),
        rule ri_ctx_absent_perm, rule PSVIn.hyps(4),
        rule PSVIn.IH[unfolded ri_ctx_update_perm ri_bimap_update ri_expr_perm])
next
  case (PSVOut G T H U g s a D v)
  have ae: "ri_bimap p q g (p \<bullet> a) = q \<bullet> g a" by (rule ri_bimap_at)
  have ve: "ri_subst_expr (ri_bimap p q s) id (p \<bullet> v) = q \<bullet> ri_subst_expr s id v"
    by (rule ri_value_subst_bimap)
  show ?case unfolding ri_proc.perm_simps ae[symmetric] ve[symmetric]
    by (rule ri_proc_subst.PSVOut, rule ri_subst_pair_bimap, rule PSVOut.hyps(1),
        rule ri_ctx_decl_perm, rule PSVOut.hyps(2),
        rule ri_value_adm_perm_forward, rule ri_subst_pair_finite(2)[OF PSVOut.hyps(1)], rule PSVOut.hyps(3))
next
  case (PSNGuard G T H U g s c P P')
  have eq: "ri_ncond_rename (ri_bimap p q g) (p \<bullet> c) = q \<bullet> ri_ncond_rename g c"
    by (rule ri_ncond_rename_bimap)
  show ?case unfolding ri_proc.perm_simps eq[symmetric]
    by (rule ri_proc_subst.PSNGuard, rule ri_subst_pair_bimap, rule PSNGuard.hyps(1),
        rule ri_ncond_wf_perm_forward, rule ri_subst_pair_finite(1)[OF PSNGuard.hyps(1)], rule PSNGuard.hyps(2),
        rule PSNGuard.IH)
next
  case (PSVGuard G T H U g s c P P')
  have eq: "ri_vcond_subst (ri_bimap p q s) (p \<bullet> c) = q \<bullet> ri_vcond_subst s c"
    by (rule ri_vcond_subst_bimap)
  show ?case unfolding ri_proc.perm_simps eq[symmetric]
    by (rule ri_proc_subst.PSVGuard, rule ri_subst_pair_bimap, rule PSVGuard.hyps(1),
        rule ri_vcond_wf_perm_forward, rule ri_subst_pair_finite(2)[OF PSVGuard.hyps(1)], rule PSVGuard.hyps(2),
        rule PSVGuard.IH)
qed


section \<open>Substitution Refresh\<close>

(* Source theory: RI_Substitution_Refresh (v1.1.0). Original body follows. *)

text \<open>Refresh a pair of actual continuation derivations using swaps
  of atoms absent from the outer contexts. No global support bound for
  the total maps is needed. The agreement theorem restores the original
  maps on the extended domains after independent transport.\<close>

lemma ri_swap_ctx_fixed:
  fixes C :: "'a::Nominal2_Base.at \<Rightarrow> 'b::pure option"
  assumes fin: "finite (dom C)"
    and a: "A \<notin> atom ` dom C" and b: "B \<notin> atom ` dom C"
  shows "(A \<rightleftharpoons> B) \<bullet> C = C"
proof -
  have fa: "A \<sharp> C" unfolding fresh_def ri_ctx_support_exact[OF fin] by (rule a)
  have fb: "B \<sharp> C" unfolding fresh_def ri_ctx_support_exact[OF fin] by (rule b)
  show ?thesis by (rule swap_fresh_fresh[OF fa fb])
qed

lemma ri_swap_decl_fixed:
  fixes C :: "'a::at_base \<Rightarrow> 'b option"
  assumes mem: "x \<in> dom C"
    and a: "A \<notin> atom ` dom C" and b: "B \<notin> atom ` dom C"
  shows "(A \<rightleftharpoons> B) \<bullet> x = x"
proof -
  have fa: "A \<sharp> x" using a mem by (auto simp: fresh_def supp_at_base)
  have fb: "B \<sharp> x" using b mem by (auto simp: fresh_def supp_at_base)
  show ?thesis by (rule swap_fresh_fresh[OF fa fb])
qed

lemma ri_swap_maps_agree:
  assumes pair: "ri_subst_pair G T H U g s"
    and sa: "A \<notin> atom ` dom G" "B \<notin> atom ` dom G"
    and sv: "A \<notin> atom ` dom T" "B \<notin> atom ` dom T"
    and ta: "C \<notin> atom ` dom H" "E \<notin> atom ` dom H"
    and tv: "C \<notin> atom ` dom U" "E \<notin> atom ` dom U"
  shows "ri_maps_agree G T
    (ri_bimap (A \<rightleftharpoons> B) (C \<rightleftharpoons> E) g)
    (ri_bimap (A \<rightleftharpoons> B) (C \<rightleftharpoons> E) s) g s"
proof -
  let ?p = "(A \<rightleftharpoons> B)"
  let ?q = "(C \<rightleftharpoons> E)"
  have mg: "ri_typed_map G H g" by (rule ri_subst_pair_name[OF pair])
  have vs: "ri_typed_vsubst T U s" by (rule ri_subst_pair_value[OF pair])
  have n: "\<forall>a\<in>dom G. ri_bimap ?p ?q g a = g a"
  proof (rule ballI)
    fix a assume mem: "a \<in> dom G"
    obtain K where decl: "G a = Some K" using mem by (auto simp: dom_def)
    have d: "H (g a) = Some K" by (rule ri_typed_map_kind[OF mg decl])
    have tm: "g a \<in> dom H" using d by (simp add: dom_def)
    have sp: "?p \<bullet> a = a" by (rule ri_swap_decl_fixed[OF mem sa])
    have tq: "?q \<bullet> g a = g a" by (rule ri_swap_decl_fixed[OF tm ta])
    have eq: "ri_bimap ?p ?q g (?p \<bullet> a) = ?q \<bullet> g a" by (rule ri_bimap_at)
    show "ri_bimap ?p ?q g a = g a" by (rule eq[unfolded sp tq])
  qed
  have v: "\<forall>x\<in>dom T. ri_bimap ?p ?q s x = s x"
  proof (rule ballI)
    fix x assume mem: "x \<in> dom T"
    obtain D where decl: "T x = Some D" using mem by (auto simp: dom_def)
    have d: "ri_value_adm U (s x) D" by (rule ri_typed_vsubst_at[OF vs decl])
    have sub: "ri_expr_vars (s x) \<subseteq> dom U" by (rule ri_value_vars_declared[OF d])
    have fc: "C \<sharp> s x" unfolding ri_value_fresh using sub tv(1) by auto
    have fe: "E \<sharp> s x" unfolding ri_value_fresh using sub tv(2) by auto
    have sp: "?p \<bullet> x = x" by (rule ri_swap_decl_fixed[OF mem sv])
    have tq: "?q \<bullet> s x = s x" by (rule swap_fresh_fresh[OF fc fe])
    have eq: "ri_bimap ?p ?q s (?p \<bullet> x) = ?q \<bullet> s x" by (rule ri_bimap_at)
    show "ri_bimap ?p ?q s x = s x" by (rule eq[unfolded sp tq])
  qed
  show ?thesis unfolding ri_maps_agree_def by (rule conjI[OF n v])
qed

lemma ri_proc_subst_name_refresh:
  fixes a a' b b' :: ri_name
  assumes pair: "ri_subst_pair G T H U g s"
    and src: "a \<notin> dom G" "a' \<notin> dom G"
    and dst: "b \<notin> dom H" "b' \<notin> dom H"
    and r: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P Q"
  shows "ri_proc_subst (G(a' := Some K)) T (H(b' := Some K)) U (g(a' := b')) s
    ((atom a \<rightleftharpoons> atom a') \<bullet> P) ((atom b \<rightleftharpoons> atom b') \<bullet> Q)"
proof -
  let ?p = "(atom a \<rightleftharpoons> atom a')"
  let ?q = "(atom b \<rightleftharpoons> atom b')"
  have sa: "atom a \<notin> atom ` dom G" "atom a' \<notin> atom ` dom G" using src by auto
  have sv: "atom a \<notin> atom ` dom T" "atom a' \<notin> atom ` dom T" by auto
  have ta: "atom b \<notin> atom ` dom H" "atom b' \<notin> atom ` dom H" using dst by auto
  have tv: "atom b \<notin> atom ` dom U" "atom b' \<notin> atom ` dom U" by auto
  have pg: "?p \<bullet> G = G" by (rule ri_swap_ctx_fixed[OF ri_subst_pair_finite(1)[OF pair] sa])
  have pt: "?p \<bullet> T = T" by (rule ri_swap_ctx_fixed[OF ri_subst_pair_finite(2)[OF pair] sv])
  have qh: "?q \<bullet> H = H" by (rule ri_swap_ctx_fixed[OF ri_subst_pair_finite(3)[OF pair] ta])
  have qu: "?q \<bullet> U = U" by (rule ri_swap_ctx_fixed[OF ri_subst_pair_finite(4)[OF pair] tv])
  have pa: "?p \<bullet> a = a'" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have qb: "?q \<bullet> b = b'" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have ag: "ri_maps_agree G T (ri_bimap ?p ?q g) (ri_bimap ?p ?q s) g s"
    by (rule ri_swap_maps_agree[OF pair sa sv ta tv])
  have lifted: "ri_maps_agree (G(a' := Some K)) T
      ((ri_bimap ?p ?q g)(a' := b')) (ri_bimap ?p ?q s) (g(a' := b')) s"
    by (rule ri_maps_agree_name_lift[OF ag])
  have moved: "ri_proc_subst (?p \<bullet> (G(a := Some K))) (?p \<bullet> T)
      (?q \<bullet> (H(b := Some K))) (?q \<bullet> U)
      (ri_bimap ?p ?q (g(a := b))) (ri_bimap ?p ?q s) (?p \<bullet> P) (?q \<bullet> Q)"
    by (rule ri_proc_subst_bimap[OF r])
  note normalized = moved[unfolded ri_ctx_update_perm ri_bimap_update pg pt qh qu pa qb]
  show ?thesis by (rule ri_proc_subst_agree[OF normalized lifted])
qed

lemma ri_proc_subst_value_refresh:
  fixes x x' y y' :: ri_vvar
  assumes pair: "ri_subst_pair G T H U g s"
    and src: "x \<notin> dom T" "x' \<notin> dom T"
    and dst: "y \<notin> dom U" "y' \<notin> dom U"
    and r: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P Q"
  shows "ri_proc_subst G (T(x' := Some D)) H (U(y' := Some D)) g (s(x' := RI_X y'))
    ((atom x \<rightleftharpoons> atom x') \<bullet> P) ((atom y \<rightleftharpoons> atom y') \<bullet> Q)"
proof -
  let ?p = "(atom x \<rightleftharpoons> atom x')"
  let ?q = "(atom y \<rightleftharpoons> atom y')"
  have sa: "atom x \<notin> atom ` dom G" "atom x' \<notin> atom ` dom G" by auto
  have sv: "atom x \<notin> atom ` dom T" "atom x' \<notin> atom ` dom T" using src by auto
  have ta: "atom y \<notin> atom ` dom H" "atom y' \<notin> atom ` dom H" by auto
  have tv: "atom y \<notin> atom ` dom U" "atom y' \<notin> atom ` dom U" using dst by auto
  have pg: "?p \<bullet> G = G" by (rule ri_swap_ctx_fixed[OF ri_subst_pair_finite(1)[OF pair] sa])
  have pt: "?p \<bullet> T = T" by (rule ri_swap_ctx_fixed[OF ri_subst_pair_finite(2)[OF pair] sv])
  have qh: "?q \<bullet> H = H" by (rule ri_swap_ctx_fixed[OF ri_subst_pair_finite(3)[OF pair] ta])
  have qu: "?q \<bullet> U = U" by (rule ri_swap_ctx_fixed[OF ri_subst_pair_finite(4)[OF pair] tv])
  have px: "?p \<bullet> x = x'" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have qy: "?q \<bullet> y = y'" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have ag: "ri_maps_agree G T (ri_bimap ?p ?q g) (ri_bimap ?p ?q s) g s"
    by (rule ri_swap_maps_agree[OF pair sa sv ta tv])
  have lifted: "ri_maps_agree G (T(x' := Some D))
      (ri_bimap ?p ?q g) ((ri_bimap ?p ?q s)(x' := RI_X y')) g (s(x' := RI_X y'))"
    by (rule ri_maps_agree_value_lift[OF ag])
  have moved: "ri_proc_subst (?p \<bullet> G) (?p \<bullet> (T(x := Some D)))
      (?q \<bullet> H) (?q \<bullet> (U(y := Some D)))
      (ri_bimap ?p ?q g) (ri_bimap ?p ?q (s(x := RI_X y))) (?p \<bullet> P) (?q \<bullet> Q)"
    by (rule ri_proc_subst_bimap[OF r])
  note normalized = moved[unfolded ri_ctx_update_perm ri_bimap_update ri_expr_perm pg pt qh qu px qy]
  show ?thesis by (rule ri_proc_subst_agree[OF normalized lifted])
qed


section \<open>Substitution Alignment\<close>

(* Source theory: RI_Substitution_Alignment (v1.1.0). Original body follows. *)

text \<open>Convert a typed binder representative to any other name absent
  from the outer context. The same-binder case is included: the name
  need not be fresh for the body if it is already the bound name.\<close>

lemma ri_name_body_fresh:
  assumes wf: "ri_proc_wf (G(a := Some K)) T P"
    and absent: "b \<notin> dom G" and ne: "b \<noteq> a"
  shows "atom b \<sharp> P"
proof -
  have sub: "ri_proc_names P \<subseteq> insert a (dom G)"
    by (rule ri_proc_wf_names[OF wf, unfolded ri_scope_dom_update])
  have "b \<notin> ri_proc_names P" using sub absent ne by auto
  then show ?thesis by (rule ri_proc_name_fresh[THEN iffD2])
qed

lemma ri_value_body_fresh:
  assumes wf: "ri_proc_wf G (T(x := Some D)) P"
    and absent: "y \<notin> dom T" and ne: "y \<noteq> x"
  shows "atom y \<sharp> P"
proof -
  have sub: "ri_proc_vars P \<subseteq> insert x (dom T)"
    by (rule ri_proc_wf_vars[OF wf, unfolded ri_scope_dom_update])
  have "y \<notin> ri_proc_vars P" using sub absent ne by auto
  then show ?thesis by (rule ri_proc_var_fresh[THEN iffD2])
qed

lemma ri_new_typed_alpha:
  assumes wf: "ri_proc_wf (G(a := Some K)) T P" and absent: "b \<notin> dom G"
  shows "RIPNew a K P = RIPNew b K ((atom a \<rightleftharpoons> atom b) \<bullet> P)"
proof (cases "b = a")
  case True show ?thesis unfolding True by simp
next
  case False
  have fr: "atom b \<sharp> P" by (rule ri_name_body_fresh[OF wf absent False])
  show ?thesis by (rule ri_proc_new_alpha[OF fr])
qed

lemma ri_nin_typed_alpha:
  assumes wf: "ri_proc_wf (G(n := Some K)) T P" and absent: "m \<notin> dom G"
  shows "RIPNIn a n K P = RIPNIn a m K ((atom n \<rightleftharpoons> atom m) \<bullet> P)"
proof (cases "m = n")
  case True show ?thesis unfolding True by simp
next
  case False
  have fr: "atom m \<sharp> P" by (rule ri_name_body_fresh[OF wf absent False])
  show ?thesis by (rule ri_proc_nin_alpha[OF fr])
qed

lemma ri_vin_typed_alpha:
  assumes wf: "ri_proc_wf G (T(x := Some D)) P" and absent: "y \<notin> dom T"
  shows "RIPVIn e x P = RIPVIn e y ((atom x \<rightleftharpoons> atom y) \<bullet> P)"
proof (cases "y = x")
  case True show ?thesis unfolding True by simp
next
  case False
  have fr: "atom y \<sharp> P" by (rule ri_value_body_fresh[OF wf absent False])
  show ?thesis by (rule ri_proc_vin_alpha[OF fr])
qed

text \<open>Aligned constructor equations for actual substitution bodies.
  The first two premises refer to the fresh binders chosen by the first
  derivation; the input equality compares the alpha classes of two
  presentations. Refresh the second derivation to the first one's
  binders before comparing recursive results. These lemmas do not assume
  determinacy of the relation, nor that the original binders agree.\<close>

lemma ri_subst_new_align:
  assumes pair: "ri_subst_pair G T H U g s"
    and src: "a \<notin> dom G" "a' \<notin> dom G"
    and dst: "b \<notin> dom H" "b' \<notin> dom H"
    and same: "RIPNew a K P = RIPNew a' K' P'"
    and r: "ri_proc_subst (G(a' := Some K')) T (H(b' := Some K')) U (g(a' := b')) s P' Q'"
  shows "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P
             ((atom b' \<rightleftharpoons> atom b) \<bullet> Q')"
    and "RIPNew b' K' Q' = RIPNew b K ((atom b' \<rightleftharpoons> atom b) \<bullet> Q')"
proof -
  let ?p = "(atom a' \<rightleftharpoons> atom a)"
  let ?q = "(atom b' \<rightleftharpoons> atom b)"
  have kind: "K' = K" using same by (simp add: ri_proc.eq_iff)
  have wf: "ri_proc_wf (G(a' := Some K')) T P'" by (rule ri_proc_subst_source[OF r])
  have ae: "RIPNew a' K' P' = RIPNew a K' (?p \<bullet> P')"
    by (rule ri_new_typed_alpha[OF wf src(1)])
  have same_binder: "RIPNew a K P = RIPNew a K (?p \<bullet> P')"
    proof -
    have e: "RIPNew a K P = RIPNew a K' (?p \<bullet> P')"
      by (rule trans[OF same ae])
    show ?thesis by (rule e[unfolded kind])
  qed
  have body_eq: "?p \<bullet> P' = P"
    using same_binder by (simp add: ri_proc.eq_iff Abs1_eq)
  have refreshed: "ri_proc_subst (G(a := Some K')) T (H(b := Some K')) U (g(a := b)) s
      (?p \<bullet> P') (?q \<bullet> Q')"
    by (rule ri_proc_subst_name_refresh[OF pair src(2) src(1) dst(2) dst(1) r])
  show "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P (?q \<bullet> Q')"
    by (rule refreshed[unfolded kind body_eq])
  have wf': "ri_proc_wf (H(b' := Some K')) U Q'" by (rule ri_proc_subst_target[OF r])
  have eq: "RIPNew b' K' Q' = RIPNew b K' (?q \<bullet> Q')"
    by (rule ri_new_typed_alpha[OF wf' dst(1)])
  have rhs_eq: "RIPNew b K' (?q \<bullet> Q') = RIPNew b K (?q \<bullet> Q')"
    by (simp only: kind)
  show "RIPNew b' K' Q' = RIPNew b K (?q \<bullet> Q')"
    by (rule trans[OF eq rhs_eq])
qed

lemma ri_subst_nin_align:
  assumes pair: "ri_subst_pair G T H U g s"
    and src: "n \<notin> dom G" "n' \<notin> dom G"
    and dst: "m \<notin> dom H" "m' \<notin> dom H"
    and same: "RIPNIn a n K P = RIPNIn a' n' K' P'"
    and r: "ri_proc_subst (G(n' := Some K')) T (H(m' := Some K')) U (g(n' := m')) s P' Q'"
  shows "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P
              ((atom m' \<rightleftharpoons> atom m) \<bullet> Q')"
    and "RIPNIn (g a') m' K' Q' = RIPNIn (g a) m K ((atom m' \<rightleftharpoons> atom m) \<bullet> Q')"
proof -
  let ?p = "(atom n' \<rightleftharpoons> atom n)"
  let ?q = "(atom m' \<rightleftharpoons> atom m)"
  have kind: "K' = K" using same by (simp add: ri_proc.eq_iff)
  have subject: "a' = a" using same by (simp add: ri_proc.eq_iff)
  have wf: "ri_proc_wf (G(n' := Some K')) T P'" by (rule ri_proc_subst_source[OF r])
  have ae: "RIPNIn a' n' K' P' = RIPNIn a' n K' (?p \<bullet> P')"
    by (rule ri_nin_typed_alpha[OF wf src(1)])
  have sb: "RIPNIn a n K P = RIPNIn a n K (?p \<bullet> P')"
  proof -
    have e: "RIPNIn a n K P = RIPNIn a' n K' (?p \<bullet> P')"
      by (rule trans[OF same ae])
    show ?thesis by (rule e[unfolded kind subject])
  qed
  have body_eq: "?p \<bullet> P' = P" using sb by (simp add: ri_proc.eq_iff Abs1_eq)
  have refreshed: "ri_proc_subst (G(n := Some K')) T (H(m := Some K')) U (g(n := m)) s
      (?p \<bullet> P') (?q \<bullet> Q')"
    by (rule ri_proc_subst_name_refresh[OF pair src(2) src(1) dst(2) dst(1) r])
  show "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P (?q \<bullet> Q')"
    by (rule refreshed[unfolded kind body_eq])
  have wf': "ri_proc_wf (H(m' := Some K')) U Q'" by (rule ri_proc_subst_target[OF r])
  have eq: "RIPNIn (g a') m' K' Q' = RIPNIn (g a') m K' (?q \<bullet> Q')"
    by (rule ri_nin_typed_alpha[OF wf' dst(1)])
  have res: "RIPNIn (g a') m' K' Q' = RIPNIn (g a) m K (?q \<bullet> Q')"
    using eq kind subject by simp
  show "RIPNIn (g a') m' K' Q' = RIPNIn (g a) m K (?q \<bullet> Q')" by (rule res)
qed

lemma ri_subst_vin_align:
  assumes pair: "ri_subst_pair G T H U g s"
    and src: "x \<notin> dom T" "x' \<notin> dom T"
    and dst: "y \<notin> dom U" "y' \<notin> dom U"
    and dim: "ri_input_dim G e D" "ri_input_dim G e' D'"
    and same: "RIPVIn e x P = RIPVIn e' x' P'"
    and r: "ri_proc_subst G (T(x' := Some D')) H (U(y' := Some D')) g (s(x' := RI_X y')) P' Q'"
  shows "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P
              ((atom y' \<rightleftharpoons> atom y) \<bullet> Q')"
    and "RIPVIn (ri_rename g e') y' Q' = RIPVIn (ri_rename g e) y ((atom y' \<rightleftharpoons> atom y) \<bullet> Q')"
proof -
  let ?p = "(atom x' \<rightleftharpoons> atom x)"
  let ?q = "(atom y' \<rightleftharpoons> atom y)"
  have subject: "e' = e" using same by (simp add: ri_proc.eq_iff)
  have dim': "ri_input_dim G e D'" by (rule dim(2)[unfolded subject])
  have de: "D' = D" by (rule ri_input_dim_unique[OF dim' dim(1)])
  have wf: "ri_proc_wf G (T(x' := Some D')) P'" by (rule ri_proc_subst_source[OF r])
  have ae: "RIPVIn e' x' P' = RIPVIn e' x (?p \<bullet> P')"
    by (rule ri_vin_typed_alpha[OF wf src(1)])
  have sb: "RIPVIn e x P = RIPVIn e x (?p \<bullet> P')"
  proof -
    have eq: "RIPVIn e x P = RIPVIn e' x (?p \<bullet> P')" by (rule trans[OF same ae])
    show ?thesis by (rule eq[unfolded subject])
  qed
  have body_eq: "?p \<bullet> P' = P" using sb by (simp add: ri_proc.eq_iff Abs1_eq)
  have refreshed: "ri_proc_subst G (T(x := Some D')) H (U(y := Some D')) g (s(x := RI_X y))
      (?p \<bullet> P') (?q \<bullet> Q')"
    by (rule ri_proc_subst_value_refresh[OF pair src(2) src(1) dst(2) dst(1) r])
  show "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P (?q \<bullet> Q')"
    by (rule refreshed[unfolded de body_eq])
  have wf': "ri_proc_wf H (U(y' := Some D')) Q'" by (rule ri_proc_subst_target[OF r])
  have eq: "RIPVIn (ri_rename g e') y' Q' = RIPVIn (ri_rename g e') y (?q \<bullet> Q')"
    by (rule ri_vin_typed_alpha[OF wf' dst(1)])
  show "RIPVIn (ri_rename g e') y' Q' = RIPVIn (ri_rename g e) y (?q \<bullet> Q')"
    using eq subject by simp
qed


section \<open>Substitution Inversion\<close>

(* Source theory: RI_Substitution_Inversion (v1.1.0). Original body follows. *)

text \<open>Invert an actual substitution derivation. For the three binder
  forms preserve the original alpha equality, rather than silently
  identifying the source binders. The subsequent alignment lemmas are
  responsible for turning it into a recursive judgement at chosen binders.\<close>

lemma ri_subst_zero_inv:
  "ri_proc_subst G T H U g s RIPZero R \<Longrightarrow> R = RIPZero"
  by (erule ri_proc_subst.cases) simp_all

lemma ri_subst_par_inv:
  assumes r: "ri_proc_subst G T H U g s (RIPPar P Q) R"
  obtains A B where "R = RIPPar A B"
    "ri_proc_subst G T H U g s P A" "ri_proc_subst G T H U g s Q B"
  using r by (cases rule: ri_proc_subst.cases) (auto intro: that)

lemma ri_subst_rep_inv:
  assumes r: "ri_proc_subst G T H U g s (RIPRep P) R"
  obtains A where "R = RIPRep A" "ri_proc_subst G T H U g s P A"
  using r by (cases rule: ri_proc_subst.cases) (auto intro: that)

lemma ri_subst_new_witness:
  assumes r: "ri_proc_subst G T H U g s S R"
  shows "(\<exists>a K P. S = RIPNew a K P) \<longrightarrow>
    (\<exists>a b K A B. S = RIPNew a K A \<and>
      R = RIPNew b K B \<and>
      a \<notin> dom G \<and>
      b \<notin> dom H \<and>
      ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s A B)"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case by simp
next
  case PSPar
  show ?case by simp
next
  case PSRep
  show ?case by simp
next
  case (PSNew G T H U g s a b K P P')
  show ?case
    by (rule impI,
        rule exI[where x = a],
        rule exI[where x = b],
        rule exI[where x = K],
        rule exI[where x = P],
        rule exI[where x = P'],
        rule conjI,
        rule refl,
        rule conjI,
        rule refl,
        rule conjI,
        rule PSNew.hyps(2),
        rule conjI,
        rule PSNew.hyps(3),
        rule PSNew.hyps(4))
next
  case PSNIn
  show ?case by simp
next
  case PSNOut
  show ?case by simp
next
  case PSVIn
  show ?case by simp
next
  case PSVOut
  show ?case by simp
next
  case PSNGuard
  show ?case by simp
next
  case PSVGuard
  show ?case by simp
qed

lemma ri_subst_new_raw:
  assumes r: "ri_proc_subst G T H U g s (RIPNew a K P) R"
  obtains a' b' K' A B where "RIPNew a K P = RIPNew a' K' A"
    "R = RIPNew b' K' B" "a' \<notin> dom G" "b' \<notin> dom H"
    "ri_proc_subst (G(a' := Some K')) T (H(b' := Some K')) U (g(a' := b')) s A B"
proof -
  have shape: "\<exists>a0 K0 P0. RIPNew a K P = RIPNew a0 K0 P0"
    by (rule exI[where x = a], rule exI[where x = K], rule exI[where x = P], rule refl)
  have witnesses: "\<exists>a2 b2 K2 A2 B2. RIPNew a K P = RIPNew a2 K2 A2 \<and>
      R = RIPNew b2 K2 B2 \<and>
      a2 \<notin> dom G \<and>
      b2 \<notin> dom H \<and>
      ri_proc_subst (G(a2 := Some K2)) T (H(b2 := Some K2)) U (g(a2 := b2)) s A2 B2"
    by (rule mp, rule ri_subst_new_witness, rule r, rule shape)
  from witnesses show thesis
    by (elim exE conjE) (rule that; assumption)
qed

lemma ri_subst_nin_witness:
  assumes r: "ri_proc_subst G T H U g s S R"
  shows "(\<exists>a n K P. S = RIPNIn a n K P) \<longrightarrow>
    (\<exists>a n m K A B. S = RIPNIn a n K A \<and>
      R = RIPNIn (g a) m K B \<and>
      n \<notin> dom G \<and>
      m \<notin> dom H \<and>
      ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s A B)"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case by simp
next
  case PSPar
  show ?case by simp
next
  case PSRep
  show ?case by simp
next
  case PSNew
  show ?case by simp
next
  case (PSNIn G T H U g s a n m K P P')
  show ?case
    by (rule impI,
        rule exI[where x = a],
        rule exI[where x = n],
        rule exI[where x = m],
        rule exI[where x = K],
        rule exI[where x = P],
        rule exI[where x = P'],
        rule conjI,
        rule refl,
        rule conjI,
        rule refl,
        rule conjI,
        rule PSNIn.hyps(3),
        rule conjI,
        rule PSNIn.hyps(4),
        rule PSNIn.hyps(5))
next
  case PSNOut
  show ?case by simp
next
  case PSVIn
  show ?case by simp
next
  case PSVOut
  show ?case by simp
next
  case PSNGuard
  show ?case by simp
next
  case PSVGuard
  show ?case by simp
qed

lemma ri_subst_nin_raw:
  assumes r: "ri_proc_subst G T H U g s (RIPNIn a n K P) R"
  obtains a' n' m' K' A B where "RIPNIn a n K P = RIPNIn a' n' K' A"
    "R = RIPNIn (g a') m' K' B" "n' \<notin> dom G" "m' \<notin> dom H"
    "ri_proc_subst (G(n' := Some K')) T (H(m' := Some K')) U (g(n' := m')) s A B"
proof -
  have shape: "\<exists>a0 n0 K0 P0. RIPNIn a n K P = RIPNIn a0 n0 K0 P0"
    by (rule exI[where x = a], rule exI[where x = n], rule exI[where x = K], rule exI[where x = P], rule refl)
  have witnesses: "\<exists>a2 n2 m2 K2 A2 B2. RIPNIn a n K P = RIPNIn a2 n2 K2 A2 \<and>
      R = RIPNIn (g a2) m2 K2 B2 \<and>
      n2 \<notin> dom G \<and>
      m2 \<notin> dom H \<and>
      ri_proc_subst (G(n2 := Some K2)) T (H(m2 := Some K2)) U (g(n2 := m2)) s A2 B2"
    by (rule mp, rule ri_subst_nin_witness, rule r, rule shape)
  from witnesses show thesis
    by (elim exE conjE) (rule that; assumption)
qed

lemma ri_subst_nout_inv:
  "ri_proc_subst G T H U g s (RIPNOut a n) R \<Longrightarrow> R = RIPNOut (g a) (g n)"
  by (erule ri_proc_subst.cases) simp_all

lemma ri_subst_vin_witness:
  assumes r: "ri_proc_subst G T H U g s S R"
  shows "(\<exists>e x P. S = RIPVIn e x P) \<longrightarrow>
    (\<exists>e x y D A B. S = RIPVIn e x A \<and>
      R = RIPVIn (ri_rename g e) y B \<and>
      ri_input_dim G e D \<and>
      x \<notin> dom T \<and>
      y \<notin> dom U \<and>
      ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) A B)"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case by simp
next
  case PSPar
  show ?case by simp
next
  case PSRep
  show ?case by simp
next
  case PSNew
  show ?case by simp
next
  case PSNIn
  show ?case by simp
next
  case PSNOut
  show ?case by simp
next
  case (PSVIn G T H U g s e D x y P P')
  show ?case
    by (rule impI,
        rule exI[where x = e],
        rule exI[where x = x],
        rule exI[where x = y],
        rule exI[where x = D],
        rule exI[where x = P],
        rule exI[where x = P'],
        rule conjI,
        rule refl,
        rule conjI,
        rule refl,
        rule conjI,
        rule PSVIn.hyps(2),
        rule conjI,
        rule PSVIn.hyps(3),
        rule conjI,
        rule PSVIn.hyps(4),
        rule PSVIn.hyps(5))
next
  case PSVOut
  show ?case by simp
next
  case PSNGuard
  show ?case by simp
next
  case PSVGuard
  show ?case by simp
qed

lemma ri_subst_vin_raw:
  assumes r: "ri_proc_subst G T H U g s (RIPVIn e x P) R"
  obtains e' x' y' D' A B where "RIPVIn e x P = RIPVIn e' x' A"
    "R = RIPVIn (ri_rename g e') y' B" "ri_input_dim G e' D'"
    "x' \<notin> dom T" "y' \<notin> dom U"
    "ri_proc_subst G (T(x' := Some D')) H (U(y' := Some D')) g (s(x' := RI_X y')) A B"
proof -
  have shape: "\<exists>e0 x0 P0. RIPVIn e x P = RIPVIn e0 x0 P0"
    by (rule exI[where x = e], rule exI[where x = x], rule exI[where x = P], rule refl)
  have witnesses: "\<exists>e2 x2 y2 D2 A2 B2. RIPVIn e x P = RIPVIn e2 x2 A2 \<and>
      R = RIPVIn (ri_rename g e2) y2 B2 \<and>
      ri_input_dim G e2 D2 \<and>
      x2 \<notin> dom T \<and>
      y2 \<notin> dom U \<and>
      ri_proc_subst G (T(x2 := Some D2)) H (U(y2 := Some D2)) g (s(x2 := RI_X y2)) A2 B2"
    by (rule mp, rule ri_subst_vin_witness, rule r, rule shape)
  from witnesses show thesis
    by (elim exE conjE) (rule that; assumption)
qed

lemma ri_subst_vout_inv:
  "ri_proc_subst G T H U g s (RIPVOut a v) R \<Longrightarrow> R = RIPVOut (g a) (ri_subst_expr s id v)"
  by (erule ri_proc_subst.cases) simp_all

lemma ri_subst_ng_inv:
  assumes r: "ri_proc_subst G T H U g s (RIPNGuard c P) R"
  obtains A where "R = RIPNGuard (ri_ncond_rename g c) A" "ri_proc_subst G T H U g s P A"
  using r by (cases rule: ri_proc_subst.cases) (auto intro: that)

lemma ri_subst_vg_inv:
  assumes r: "ri_proc_subst G T H U g s (RIPVGuard c P) R"
  obtains A where "R = RIPVGuard (ri_vcond_subst s c) A" "ri_proc_subst G T H U g s P A"
  using r by (cases rule: ri_proc_subst.cases) (auto intro: that)


section \<open>Substitution Functionality\<close>

(* Source theory: RI_Substitution_Functionality (v1.1.0). Original body follows. *)

text \<open>Functionality is proved by induction on the first actual graph
  derivation. In binder cases the second derivation is inverted, its two
  binders independently refreshed to the first derivation's binders, and
  the resulting recursive judgement used as the induction-hypothesis
  challenge. No structural congruence or polynomial quotient is used in
  the conclusion: it is HOL equality of nominal process classes.\<close>

lemma ri_proc_subst_unique:
  assumes first: "ri_proc_subst G T H U g s P Q"
      and second: "ri_proc_subst G T H U g s P R"
  shows "Q = R"
  using first second
proof (induction arbitrary: R rule: ri_proc_subst.induct)
  case PSZero
  have "R = RIPZero" by (rule ri_subst_zero_inv[OF PSZero.prems])
  then show ?case by (rule sym)
next
  case (PSPar G T H U g s P P' Q Q')
  obtain A B where shape: "R = RIPPar A B"
    and a: "ri_proc_subst G T H U g s P A" and b: "ri_proc_subst G T H U g s Q B"
    using PSPar.prems by (elim ri_subst_par_inv)
  have ea: "P' = A" by (rule PSPar.IH(1)[OF a])
  have eb: "Q' = B" by (rule PSPar.IH(2)[OF b])
  show ?case by (simp only: shape ea eb)
next
  case (PSRep G T H U g s P P')
  obtain A where shape: "R = RIPRep A" and a: "ri_proc_subst G T H U g s P A"
    using PSRep.prems by (elim ri_subst_rep_inv)
  have ea: "P' = A" by (rule PSRep.IH[OF a])
  show ?case by (simp only: shape ea)
next
  case (PSNew G T H U g s a b K P P')
  obtain a2 b2 K2 A B where same: "RIPNew a K P = RIPNew a2 K2 A"
    and shape: "R = RIPNew b2 K2 B" and src: "a2 \<notin> dom G" and dst: "b2 \<notin> dom H"
    and r2: "ri_proc_subst (G(a2 := Some K2)) T (H(b2 := Some K2)) U (g(a2 := b2)) s A B"
    using PSNew.prems by (elim ri_subst_new_raw)
  let ?B = "(atom b2 \<rightleftharpoons> atom b) \<bullet> B"
  have aligned: "ri_proc_subst (G(a := Some K)) T (H(b := Some K)) U (g(a := b)) s P ?B"
    by (rule ri_subst_new_align(1)[OF PSNew.hyps(1,2) src PSNew.hyps(3) dst same r2])
  have eq: "RIPNew b2 K2 B = RIPNew b K ?B"
    by (rule ri_subst_new_align(2)[OF PSNew.hyps(1,2) src PSNew.hyps(3) dst same r2])
  have rec: "P' = ?B" by (rule PSNew.IH[OF aligned])
  show ?case by (simp only: shape eq rec)
next
  case (PSNIn G T H U g s a n m K P P')
  obtain a2 n2 m2 K2 A B where same: "RIPNIn a n K P = RIPNIn a2 n2 K2 A"
    and shape: "R = RIPNIn (g a2) m2 K2 B" and src: "n2 \<notin> dom G" and dst: "m2 \<notin> dom H"
    and r2: "ri_proc_subst (G(n2 := Some K2)) T (H(m2 := Some K2)) U (g(n2 := m2)) s A B"
    using PSNIn.prems by (elim ri_subst_nin_raw)
  let ?B = "(atom m2 \<rightleftharpoons> atom m) \<bullet> B"
  have aligned: "ri_proc_subst (G(n := Some K)) T (H(m := Some K)) U (g(n := m)) s P ?B"
    by (rule ri_subst_nin_align(1)[OF PSNIn.hyps(1,3) src PSNIn.hyps(4) dst same r2])
  have eq: "RIPNIn (g a2) m2 K2 B = RIPNIn (g a) m K ?B"
    by (rule ri_subst_nin_align(2)[OF PSNIn.hyps(1,3) src PSNIn.hyps(4) dst same r2])
  have rec: "P' = ?B" by (rule PSNIn.IH[OF aligned])
  show ?case by (simp only: shape eq rec)
next
  case PSNOut
  show ?case by (rule sym, rule ri_subst_nout_inv[OF PSNOut.prems])
next
  case (PSVIn G T H U g s e D x y P P')
  obtain e2 x2 y2 D2 A B where same: "RIPVIn e x P = RIPVIn e2 x2 A"
    and shape: "R = RIPVIn (ri_rename g e2) y2 B" and dim: "ri_input_dim G e2 D2"
    and src: "x2 \<notin> dom T" and dst: "y2 \<notin> dom U"
    and r2: "ri_proc_subst G (T(x2 := Some D2)) H (U(y2 := Some D2)) g (s(x2 := RI_X y2)) A B"
    using PSVIn.prems by (elim ri_subst_vin_raw)
  let ?B = "(atom y2 \<rightleftharpoons> atom y) \<bullet> B"
  have aligned: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P ?B"
    by (rule ri_subst_vin_align(1)[OF PSVIn.hyps(1,3) src PSVIn.hyps(4) dst PSVIn.hyps(2) dim same r2])
  have eq: "RIPVIn (ri_rename g e2) y2 B = RIPVIn (ri_rename g e) y ?B"
    by (rule ri_subst_vin_align(2)[OF PSVIn.hyps(1,3) src PSVIn.hyps(4) dst PSVIn.hyps(2) dim same r2])
  have rec: "P' = ?B" by (rule PSVIn.IH[OF aligned])
  show ?case by (simp only: shape eq rec)
next
  case PSVOut
  show ?case by (rule sym, rule ri_subst_vout_inv[OF PSVOut.prems])
next
  case (PSNGuard G T H U g s c P P')
  obtain A where shape: "R = RIPNGuard (ri_ncond_rename g c) A" and r2: "ri_proc_subst G T H U g s P A"
    using PSNGuard.prems by (elim ri_subst_ng_inv)
  have eq: "P' = A" by (rule PSNGuard.IH[OF r2])
  show ?case by (simp only: shape eq)
next
  case (PSVGuard G T H U g s c P P')
  obtain A where shape: "R = RIPVGuard (ri_vcond_subst s c) A" and r2: "ri_proc_subst G T H U g s P A"
    using PSVGuard.prems by (elim ri_subst_vg_inv)
  have eq: "P' = A" by (rule PSVGuard.IH[OF r2])
  show ?case by (simp only: shape eq)
qed

lemma ri_proc_subst_ex1:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "\<exists>!Q. ri_proc_subst G T H U g s P Q"
proof -
  obtain Q where r: "ri_proc_subst G T H U g s P Q"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Q])
    show "ri_proc_subst G T H U g s P Q" by (rule r)
  next
    fix R assume r': "ri_proc_subst G T H U g s P R"
    show "R = Q" by (rule ri_proc_subst_unique[OF r' r])
  qed
qed

text \<open>Comparison with different total-map representatives is now
  a consequence of agreement plus functionality. This does not yet assert
  independence under extending the *contexts*, or a composition law.\<close>
lemma ri_proc_subst_unique_agree:
  assumes first: "ri_proc_subst G T H U g s P Q"
    and second: "ri_proc_subst G T H U h t P R"
    and ag: "ri_maps_agree G T g s h t"
  shows "Q = R"
proof -
  have first': "ri_proc_subst G T H U h t P Q" by (rule ri_proc_subst_agree[OF first ag])
  show ?thesis by (rule ri_proc_subst_unique[OF first' second])
qed

end
