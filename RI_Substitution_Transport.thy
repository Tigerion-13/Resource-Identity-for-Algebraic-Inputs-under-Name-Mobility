theory RI_Substitution_Transport
  imports RI_Substitution_Agreement
begin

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

end
