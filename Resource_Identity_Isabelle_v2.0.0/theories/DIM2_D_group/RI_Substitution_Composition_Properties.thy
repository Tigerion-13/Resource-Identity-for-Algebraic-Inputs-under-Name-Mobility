theory RI_Substitution_Composition_Properties
  imports RI_Substitution_Properties
begin

section \<open>Substitution Composition Maps\<close>

(* Source theory: RI_Substitution_Composition_Maps (v1.1.0). Original body follows. *)

text \<open>Composition is syntactic, including zero-coefficient variables.
The lifted maps need only agree on declared source domains, not as total
HOL functions. In particular a noninjective name map is permitted.\<close>

definition ri_vmap_comp :: "(ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> (ri_vvar \<Rightarrow> ri_value_expression) \<Rightarrow> ri_vvar \<Rightarrow> ri_value_expression" where
  "ri_vmap_comp t s x = ri_subst_expr t id (s x)"

lemma ri_subst_pair_comp:
  assumes p: "ri_subst_pair G T H U g s" and q: "ri_subst_pair H U J W h t"
  shows "ri_subst_pair G T J W (h \<circ> g) (ri_vmap_comp t s)"
proof -
  have n: "ri_typed_map G J (h \<circ> g)"
    by (rule ri_typed_map_comp, rule ri_subst_pair_name[OF p], rule ri_subst_pair_name[OF q])
  have v: "ri_typed_vsubst T W (ri_vmap_comp t s)"
    unfolding ri_vmap_comp_def
    by (rule ri_typed_vsubst_comp, rule ri_subst_pair_value[OF p], rule ri_subst_pair_value[OF q])
  show ?thesis unfolding ri_subst_pair_def by (rule conjI[OF n v])
qed

lemma ri_subst_expr_comp_value:
  "ri_subst_expr t id (ri_subst_expr s id v) = ri_subst_expr (ri_vmap_comp t s) id v"
  unfolding ri_vmap_comp_def by (simp only: ri_subst_comp id_comp)

lemma ri_vmap_comp_assoc:
  "ri_vmap_comp u (ri_vmap_comp t s) = ri_vmap_comp (ri_vmap_comp u t) s"
proof (rule ext)
  fix x
  have eq: "ri_subst_expr u id (ri_subst_expr t id (s x)) =
      ri_subst_expr (ri_vmap_comp u t) id (s x)"
    by (rule ri_subst_expr_comp_value)
  have lhs: "ri_vmap_comp u (ri_vmap_comp t s) x =
      ri_subst_expr u id (ri_subst_expr t id (s x))"
    by (simp only: ri_vmap_comp_def)
  have rhs: "ri_vmap_comp (ri_vmap_comp u t) s x =
      ri_subst_expr (ri_vmap_comp u t) id (s x)"
    by (rule ri_vmap_comp_def)
  have mid: "ri_vmap_comp u (ri_vmap_comp t s) x =
      ri_subst_expr (ri_vmap_comp u t) id (s x)"
    by (rule trans[OF lhs eq])
  show "ri_vmap_comp u (ri_vmap_comp t s) x = ri_vmap_comp (ri_vmap_comp u t) s x"
    by (rule trans[OF mid rhs[symmetric]])
qed

lemma ri_ncond_rename_comp:
  "ri_ncond_rename h (ri_ncond_rename g c) = ri_ncond_rename (h \<circ> g) c"
  unfolding ri_ncond_rename_def by (induction c) (auto split: prod.splits)

lemma ri_vcond_subst_comp:
  "ri_vcond_subst t (ri_vcond_subst s c) = ri_vcond_subst (ri_vmap_comp t s) c"
  unfolding ri_vcond_subst_def
  by (induction c) (auto simp: ri_subst_expr_comp_value split: prod.splits)

lemma ri_name_comp_lift_agree:
  assumes p: "ri_subst_pair G T H U g s" and b: "b \<notin> dom H"
  shows "ri_maps_agree (G(a := Some K)) T
    ((h(b := c)) \<circ> (g(a := b))) (ri_vmap_comp t s)
    ((h \<circ> g)(a := c)) (ri_vmap_comp t s)"
proof (unfold ri_maps_agree_def, intro conjI ballI)
  fix x assume mem: "x \<in> dom (G(a := Some K))"
  show "((h(b := c)) \<circ> (g(a := b))) x = ((h \<circ> g)(a := c)) x"
  proof (cases "x = a")
    case True show ?thesis unfolding True by simp
  next
    case False
    have x: "x \<in> dom G" using mem False unfolding ri_scope_dom_update by simp
    obtain L where d: "G x = Some L" using x by (auto simp: dom_def)
    have dx: "H (g x) = Some L" by (rule ri_typed_map_kind, rule ri_subst_pair_name[OF p], rule d)
    have ne: "g x \<noteq> b" using dx b by (auto simp: dom_def)
    show ?thesis using False ne by simp
  qed
next
  fix x assume "x \<in> dom T"
  show "ri_vmap_comp t s x = ri_vmap_comp t s x" by (rule refl)
qed

lemma ri_value_comp_lift_agree:
  assumes p: "ri_subst_pair G T H U g s" and y: "y \<notin> dom U"
  shows "ri_maps_agree G (T(x := Some D))
    (h \<circ> g) (ri_vmap_comp (t(y := RI_X z)) (s(x := RI_X y)))
    (h \<circ> g) ((ri_vmap_comp t s)(x := RI_X z))"
proof (unfold ri_maps_agree_def, intro conjI ballI)
  fix a assume "a \<in> dom G"
  show "(h \<circ> g) a = (h \<circ> g) a" by (rule refl)
next
  fix v assume mem: "v \<in> dom (T(x := Some D))"
  show "ri_vmap_comp (t(y := RI_X z)) (s(x := RI_X y)) v = ((ri_vmap_comp t s)(x := RI_X z)) v"
  proof (cases "v = x")
    case True show ?thesis unfolding True ri_vmap_comp_def by simp
  next
    case False
    have v: "v \<in> dom T" using mem False unfolding ri_scope_dom_update by simp
    obtain E where d: "T v = Some E" using v by (auto simp: dom_def)
    have adm: "ri_value_adm U (s v) E"
      by (rule ri_typed_vsubst_at, rule ri_subst_pair_value[OF p], rule d)
    have sub: "ri_expr_vars (s v) \<subseteq> dom U" by (rule ri_value_vars_declared[OF adm])
    have eq: "ri_subst_expr (t(y := RI_X z)) id (s v) = ri_subst_expr t id (s v)"
    proof (rule ri_subst_expr_agree)
      fix a assume a: "a \<in> ri_expr_vars (s v)"
      have ad: "a \<in> dom U" by (rule subsetD[OF sub a])
      have ne: "a \<noteq> y" using ad y by auto
      show "(t(y := RI_X z)) a = t a" using ne by simp
    qed
    show ?thesis unfolding ri_vmap_comp_def using False eq by simp
  qed
qed


section \<open>Substitution Composition\<close>

(* Source theory: RI_Substitution_Composition (v1.1.0). Original body follows. *)

text \<open>Composition on actual derivations. In each binder case the
second derivation is inverted and aligned to the first derivation's
intermediate binder; its final binder is retained. The recursive
composition is then transported by declared-domain agreement.\<close>

lemma ri_proc_subst_comp:
  assumes r: "ri_proc_subst G T H U g s P Q"
      and r': "ri_proc_subst H U J W h t Q R"
  shows "ri_proc_subst G T J W (h \<circ> g) (ri_vmap_comp t s) P R"
  using r r'
proof (induction arbitrary: J W h t R rule: ri_proc_subst.induct)
  case PSZero
  have shape: "R = RIPZero" by (rule ri_subst_zero_inv[OF PSZero.prems])
  show ?case unfolding shape
    by (rule ri_proc_subst.PSZero, rule ri_subst_pair_comp,
        rule PSZero.hyps, rule ri_proc_subst_pair[OF PSZero.prems])
next
  case (PSPar G T H U g s P P' Q Q')
  obtain A B where shape: "R = RIPPar A B"
    and a: "ri_proc_subst H U J W h t P' A"
    and b: "ri_proc_subst H U J W h t Q' B"
    using PSPar.prems by (elim ri_subst_par_inv)
  show ?case unfolding shape
    by (rule ri_proc_subst.PSPar, rule ri_subst_pair_comp,
        rule PSPar.hyps(1), rule ri_proc_subst_pair[OF PSPar.prems],
        rule PSPar.IH(1), rule a, rule PSPar.IH(2), rule b)
next
  case (PSRep G T H U g s P P')
  obtain A where shape: "R = RIPRep A" and a: "ri_proc_subst H U J W h t P' A"
    using PSRep.prems by (elim ri_subst_rep_inv)
  show ?case unfolding shape
    by (rule ri_proc_subst.PSRep, rule ri_subst_pair_comp,
        rule PSRep.hyps(1), rule ri_proc_subst_pair[OF PSRep.prems], rule PSRep.IH, rule a)
next
  case (PSNew G T H U g s a b K P P')
  have pair2: "ri_subst_pair H U J W h t" by (rule ri_proc_subst_pair[OF PSNew.prems])
  obtain b2 c K2 A B where same: "RIPNew b K P' = RIPNew b2 K2 A"
    and shape: "R = RIPNew c K2 B" and src: "b2 \<notin> dom H" and dst: "c \<notin> dom J"
    and body: "ri_proc_subst (H(b2 := Some K2)) U (J(c := Some K2)) W (h(b2 := c)) t A B"
    using PSNew.prems by (elim ri_subst_new_raw)
  have aligned0: "ri_proc_subst (H(b := Some K)) U (J(c := Some K)) W (h(b := c)) t P'
      ((atom c \<rightleftharpoons> atom c) \<bullet> B)"
    by (rule ri_subst_new_align(1)[OF pair2 PSNew.hyps(3) src dst dst same body])
  have aligned: "ri_proc_subst (H(b := Some K)) U (J(c := Some K)) W (h(b := c)) t P' B"
    by (rule aligned0[unfolded swap_self permute_zero])
  have shape0: "RIPNew c K2 B = RIPNew c K ((atom c \<rightleftharpoons> atom c) \<bullet> B)"
    by (rule ri_subst_new_align(2)[OF pair2 PSNew.hyps(3) src dst dst same body])
  have shape0': "RIPNew c K2 B = RIPNew c K B"
    by (rule shape0[unfolded swap_self permute_zero])
  have shape1: "R = RIPNew c K B" by (rule trans[OF shape shape0'])
  have rec: "ri_proc_subst (G(a := Some K)) T (J(c := Some K)) W
      ((h(b := c)) \<circ> (g(a := b))) (ri_vmap_comp t s) P B"
    by (rule PSNew.IH, rule aligned)
  have ag: "ri_maps_agree (G(a := Some K)) T
      ((h(b := c)) \<circ> (g(a := b))) (ri_vmap_comp t s)
      ((h \<circ> g)(a := c)) (ri_vmap_comp t s)"
    by (rule ri_name_comp_lift_agree[OF PSNew.hyps(1,3)])
  have rec': "ri_proc_subst (G(a := Some K)) T (J(c := Some K)) W
      ((h \<circ> g)(a := c)) (ri_vmap_comp t s) P B"
    by (rule ri_proc_subst_agree[OF rec ag])
  show ?case unfolding shape1
    by (rule ri_proc_subst.PSNew, rule ri_subst_pair_comp[OF PSNew.hyps(1) pair2],
        rule PSNew.hyps(2), rule dst, rule rec')
next
  case (PSNIn G T H U g s a n m K P P')
  have pair2: "ri_subst_pair H U J W h t" by (rule ri_proc_subst_pair[OF PSNIn.prems])
  obtain a2 m2 c K2 A B where same: "RIPNIn (g a) m K P' = RIPNIn a2 m2 K2 A"
    and shape: "R = RIPNIn (h a2) c K2 B" and src: "m2 \<notin> dom H" and dst: "c \<notin> dom J"
    and body: "ri_proc_subst (H(m2 := Some K2)) U (J(c := Some K2)) W (h(m2 := c)) t A B"
    using PSNIn.prems by (elim ri_subst_nin_raw)
  have aligned0: "ri_proc_subst (H(m := Some K)) U (J(c := Some K)) W (h(m := c)) t P'
      ((atom c \<rightleftharpoons> atom c) \<bullet> B)"
    by (rule ri_subst_nin_align(1)[OF pair2 PSNIn.hyps(4) src dst dst same body])
  have aligned: "ri_proc_subst (H(m := Some K)) U (J(c := Some K)) W (h(m := c)) t P' B"
    by (rule aligned0[unfolded swap_self permute_zero])
  have shape0: "RIPNIn (h a2) c K2 B = RIPNIn (h (g a)) c K ((atom c \<rightleftharpoons> atom c) \<bullet> B)"
    by (rule ri_subst_nin_align(2)[OF pair2 PSNIn.hyps(4) src dst dst same body])
  have shape0': "RIPNIn (h a2) c K2 B = RIPNIn (h (g a)) c K B"
    by (rule shape0[unfolded swap_self permute_zero])
  have shape1: "R = RIPNIn ((h \<circ> g) a) c K B" unfolding comp_apply
    by (rule trans[OF shape shape0'])
  have rec: "ri_proc_subst (G(n := Some K)) T (J(c := Some K)) W
      ((h(m := c)) \<circ> (g(n := m))) (ri_vmap_comp t s) P B"
    by (rule PSNIn.IH, rule aligned)
  have ag: "ri_maps_agree (G(n := Some K)) T
      ((h(m := c)) \<circ> (g(n := m))) (ri_vmap_comp t s)
      ((h \<circ> g)(n := c)) (ri_vmap_comp t s)"
    by (rule ri_name_comp_lift_agree[OF PSNIn.hyps(1,4)])
  have rec': "ri_proc_subst (G(n := Some K)) T (J(c := Some K)) W
      ((h \<circ> g)(n := c)) (ri_vmap_comp t s) P B"
    by (rule ri_proc_subst_agree[OF rec ag])
  show ?case unfolding shape1
    by (rule ri_proc_subst.PSNIn, rule ri_subst_pair_comp[OF PSNIn.hyps(1) pair2],
        rule PSNIn.hyps(2), rule PSNIn.hyps(3), rule dst, rule rec')
next
  case (PSNOut G T H U g s a n K)
  have shape: "R = RIPNOut (h (g a)) (h (g n))" by (rule ri_subst_nout_inv[OF PSNOut.prems])
  have r0: "ri_proc_subst G T J W (h \<circ> g) (ri_vmap_comp t s) (RIPNOut a n)
      (RIPNOut ((h \<circ> g) a) ((h \<circ> g) n))"
    by (rule ri_proc_subst.PSNOut, rule ri_subst_pair_comp,
        rule PSNOut.hyps(1), rule ri_proc_subst_pair[OF PSNOut.prems],
        rule PSNOut.hyps(2), rule PSNOut.hyps(3))
  have shape1: "R = RIPNOut ((h \<circ> g) a) ((h \<circ> g) n)"
    by (simp only: shape comp_apply)
  show ?case using r0 by (simp only: shape1)
next
  case (PSVIn G T H U g s e D x y P P')
  have pair2: "ri_subst_pair H U J W h t" by (rule ri_proc_subst_pair[OF PSVIn.prems])
  have dim: "ri_input_dim H (ri_rename g e) D"
    by (rule ri_input_dim_rename, rule PSVIn.hyps(2), rule ri_subst_pair_name[OF PSVIn.hyps(1)])
  obtain e2 y2 z D2 A B where same: "RIPVIn (ri_rename g e) y P' = RIPVIn e2 y2 A"
    and shape: "R = RIPVIn (ri_rename h e2) z B" and dim2: "ri_input_dim H e2 D2"
    and src: "y2 \<notin> dom U" and dst: "z \<notin> dom W"
    and body: "ri_proc_subst H (U(y2 := Some D2)) J (W(z := Some D2)) h (t(y2 := RI_X z)) A B"
    using PSVIn.prems by (elim ri_subst_vin_raw)
  have aligned0: "ri_proc_subst H (U(y := Some D)) J (W(z := Some D)) h (t(y := RI_X z)) P'
      ((atom z \<rightleftharpoons> atom z) \<bullet> B)"
    by (rule ri_subst_vin_align(1)[OF pair2 PSVIn.hyps(4) src dst dst dim dim2 same body])
  have aligned: "ri_proc_subst H (U(y := Some D)) J (W(z := Some D)) h (t(y := RI_X z)) P' B"
    by (rule aligned0[unfolded swap_self permute_zero])
  have shape0: "RIPVIn (ri_rename h e2) z B = RIPVIn (ri_rename h (ri_rename g e)) z
      ((atom z \<rightleftharpoons> atom z) \<bullet> B)"
    by (rule ri_subst_vin_align(2)[OF pair2 PSVIn.hyps(4) src dst dst dim dim2 same body])
  have shape1: "R = RIPVIn (ri_rename (h \<circ> g) e) z B"
  proof -
    have shape0': "RIPVIn (ri_rename h e2) z B = RIPVIn (ri_rename h (ri_rename g e)) z B"
      by (rule shape0[unfolded swap_self permute_zero])
    have eq: "R = RIPVIn (ri_rename h (ri_rename g e)) z B" by (rule trans[OF shape shape0'])
    show ?thesis unfolding ri_rename_comp by (rule eq)
  qed
  have rec: "ri_proc_subst G (T(x := Some D)) J (W(z := Some D)) (h \<circ> g)
      (ri_vmap_comp (t(y := RI_X z)) (s(x := RI_X y))) P B"
    by (rule PSVIn.IH, rule aligned)
  have ag: "ri_maps_agree G (T(x := Some D)) (h \<circ> g)
      (ri_vmap_comp (t(y := RI_X z)) (s(x := RI_X y)))
      (h \<circ> g) ((ri_vmap_comp t s)(x := RI_X z))"
    by (rule ri_value_comp_lift_agree[OF PSVIn.hyps(1,4)])
  have rec': "ri_proc_subst G (T(x := Some D)) J (W(z := Some D)) (h \<circ> g)
      ((ri_vmap_comp t s)(x := RI_X z)) P B"
    by (rule ri_proc_subst_agree[OF rec ag])
  show ?case unfolding shape1
    by (rule ri_proc_subst.PSVIn, rule ri_subst_pair_comp[OF PSVIn.hyps(1) pair2],
        rule PSVIn.hyps(2), rule PSVIn.hyps(3), rule dst, rule rec')
next
  case (PSVOut G T H U g s a D v)
  have shape: "R = RIPVOut (h (g a)) (ri_subst_expr t id (ri_subst_expr s id v))"
    by (rule ri_subst_vout_inv[OF PSVOut.prems])
  have r0: "ri_proc_subst G T J W (h \<circ> g) (ri_vmap_comp t s) (RIPVOut a v)
      (RIPVOut ((h \<circ> g) a) (ri_subst_expr (ri_vmap_comp t s) id v))"
    by (rule ri_proc_subst.PSVOut, rule ri_subst_pair_comp,
        rule PSVOut.hyps(1), rule ri_proc_subst_pair[OF PSVOut.prems],
        rule PSVOut.hyps(2), rule PSVOut.hyps(3))
  have shape1: "R = RIPVOut ((h \<circ> g) a) (ri_subst_expr (ri_vmap_comp t s) id v)"
    by (simp only: shape comp_apply ri_subst_expr_comp_value)
  show ?case using r0 by (simp only: shape1)
next
  case (PSNGuard G T H U g s c P P')
  obtain A where shape: "R = RIPNGuard (ri_ncond_rename h (ri_ncond_rename g c)) A"
    and body: "ri_proc_subst H U J W h t P' A" using PSNGuard.prems by (elim ri_subst_ng_inv)
  show ?case unfolding shape ri_ncond_rename_comp
    by (rule ri_proc_subst.PSNGuard, rule ri_subst_pair_comp,
        rule PSNGuard.hyps(1), rule ri_proc_subst_pair[OF PSNGuard.prems],
        rule PSNGuard.hyps(2), rule PSNGuard.IH, rule body)
next
  case (PSVGuard G T H U g s c P P')
  obtain A where shape: "R = RIPVGuard (ri_vcond_subst t (ri_vcond_subst s c)) A"
    and body: "ri_proc_subst H U J W h t P' A" using PSVGuard.prems by (elim ri_subst_vg_inv)
  show ?case unfolding shape ri_vcond_subst_comp
    by (rule ri_proc_subst.PSVGuard, rule ri_subst_pair_comp,
        rule PSVGuard.hyps(1), rule ri_proc_subst_pair[OF PSVGuard.prems],
        rule PSVGuard.hyps(2), rule PSVGuard.IH, rule body)
qed


section \<open>Substitution Permutation\<close>

(* Source theory: RI_Substitution_Permutation (v1.1.0). Original body follows. *)

text \<open>When a typed map pair agrees on its declared domains with a
permutation, any actual substitution has that permutation's result.
The target context may contain additional declarations. The binder proof
changes the comparing permutation, rather than assuming the target binder
is identical to the source binder.\<close>

lemma ri_perm_name_image:
  assumes pair: "ri_subst_pair G T H U g s"
    and ag: "ri_maps_agree G T g s (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
  shows "(\<lambda>a. p \<bullet> a) ` dom G \<subseteq> dom H"
proof -
  have sub: "(\<lambda>a. p \<bullet> a) ` dom G \<subseteq> dom H"
  proof (rule subsetI)
    fix b assume b: "b \<in> (\<lambda>a. p \<bullet> a) ` dom G"
    obtain a where a: "a \<in> dom G" and eq: "b = p \<bullet> a" using b by auto
    obtain K where decl: "G a = Some K" using a by (auto simp: dom_def)
    have dest: "H (g a) = Some K" by (rule ri_typed_map_kind, rule ri_subst_pair_name[OF pair], rule decl)
    have map_eq: "g a = p \<bullet> a" by (rule ri_maps_agree_name[OF ag a])
    show "b \<in> dom H" using dest unfolding map_eq eq by (simp add: dom_def)
  qed
  show ?thesis by (rule sub)
qed

lemma ri_perm_value_image:
  assumes pair: "ri_subst_pair G T H U g s"
    and ag: "ri_maps_agree G T g s (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
  shows "(\<lambda>x. p \<bullet> x) ` dom T \<subseteq> dom U"
proof -
  have sub: "(\<lambda>x. p \<bullet> x) ` dom T \<subseteq> dom U"
  proof (rule subsetI)
    fix y assume y: "y \<in> (\<lambda>x. p \<bullet> x) ` dom T"
    obtain x where x: "x \<in> dom T" and eq: "y = p \<bullet> x" using y by auto
    obtain D where decl: "T x = Some D" using x by (auto simp: dom_def)
    have adm: "ri_value_adm U (s x) D" by (rule ri_typed_vsubst_at, rule ri_subst_pair_value[OF pair], rule decl)
    have map_eq: "s x = RI_X (p \<bullet> x)" by (rule ri_maps_agree_value[OF ag x])
    have bound: "ri_expr_vars (s x) \<subseteq> dom U"
      by (rule ri_value_vars_declared[OF adm])
    have mem: "p \<bullet> x \<in> ri_expr_vars (s x)"
      unfolding map_eq ri_expr_vars.simps by (rule singletonI)
    have decl_y: "p \<bullet> x \<in> dom U"
      by (rule subsetD[OF bound mem])
    show "y \<in> dom U" unfolding eq by (rule decl_y)
  qed
  show ?thesis by (rule sub)
qed

lemma ri_swap_fix_atom:
  fixes x :: "'a::at_base"
  assumes "A \<noteq> atom x" "B \<noteq> atom x"
  shows "(A \<rightleftharpoons> B) \<bullet> x = x"
proof -
  have fa: "A \<sharp> x" using assms(1) by (simp add: fresh_def supp_at_base)
  have fb: "B \<sharp> x" using assms(2) by (simp add: fresh_def supp_at_base)
  show ?thesis by (rule swap_fresh_fresh[OF fa fb])
qed

lemma ri_name_perm_lift_agree:
  assumes pair: "ri_subst_pair G T H U g s"
    and ag: "ri_maps_agree G T g s (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
    and a: "a \<notin> dom G" and b: "b \<notin> dom H"
  shows "ri_maps_agree (G(a := Some K)) T (g(a := b)) s
      (\<lambda>n. ((atom (p \<bullet> a) \<rightleftharpoons> atom b) + p) \<bullet> n) (\<lambda>x. RI_X (((atom (p \<bullet> a) \<rightleftharpoons> atom b) + p) \<bullet> x))"
proof (unfold ri_maps_agree_def, intro conjI ballI)
  fix x assume mem: "x \<in> dom (G(a := Some K))"
  show "(g(a := b)) x = ((atom (p \<bullet> a) \<rightleftharpoons> atom b) + p) \<bullet> x"
  proof (cases "x = a")
    case True
    have moved: "(atom (p \<bullet> a) \<rightleftharpoons> atom b) \<bullet> (p \<bullet> a) = b"
      by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    show ?thesis unfolding True by (simp only: fun_upd_same permute_plus moved)
  next
    case False
    have x: "x \<in> dom G" using mem False unfolding ri_scope_dom_update by simp
    have gx: "g x = p \<bullet> x" by (rule ri_maps_agree_name[OF ag x])
    have sub: "(\<lambda>a. p \<bullet> a) ` dom G \<subseteq> dom H" by (rule ri_perm_name_image[OF pair ag])
    have px: "p \<bullet> x \<in> dom H" using sub x by auto
    have ne1: "atom (p \<bullet> a) \<noteq> atom (p \<bullet> x)" using False by simp
    have ne2: "atom b \<noteq> atom (p \<bullet> x)" using b px by auto
    have fixed: "(atom (p \<bullet> a) \<rightleftharpoons> atom b) \<bullet> (p \<bullet> x) = p \<bullet> x"
      by (rule ri_swap_fix_atom[OF ne1 ne2])
    show ?thesis unfolding permute_plus using False gx fixed by simp
  qed
next
  fix x assume mem: "x \<in> dom T"
  have sx: "s x = RI_X (p \<bullet> x)" by (rule ri_maps_agree_value[OF ag mem])
  have fixed: "(atom (p \<bullet> a) \<rightleftharpoons> atom b) \<bullet> (p \<bullet> x) = p \<bullet> x"
    by (rule ri_swap_fix_atom) simp_all
  show "s x = RI_X (((atom (p \<bullet> a) \<rightleftharpoons> atom b) + p) \<bullet> x)" unfolding permute_plus by (simp only: sx fixed)
qed

lemma ri_value_perm_lift_agree:
  assumes pair: "ri_subst_pair G T H U g s"
    and ag: "ri_maps_agree G T g s (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
    and x: "x \<notin> dom T" and y: "y \<notin> dom U"
  shows "ri_maps_agree G (T(x := Some D)) g (s(x := RI_X y))
      (\<lambda>a. ((atom (p \<bullet> x) \<rightleftharpoons> atom y) + p) \<bullet> a) (\<lambda>v. RI_X (((atom (p \<bullet> x) \<rightleftharpoons> atom y) + p) \<bullet> v))"
proof (unfold ri_maps_agree_def, intro conjI ballI)
  fix a assume mem: "a \<in> dom G"
  have ga: "g a = p \<bullet> a" by (rule ri_maps_agree_name[OF ag mem])
  have fixed: "(atom (p \<bullet> x) \<rightleftharpoons> atom y) \<bullet> (p \<bullet> a) = p \<bullet> a"
    by (rule ri_swap_fix_atom) simp_all
  show "g a = ((atom (p \<bullet> x) \<rightleftharpoons> atom y) + p) \<bullet> a" unfolding permute_plus by (simp only: ga fixed)
next
  fix v assume mem: "v \<in> dom (T(x := Some D))"
  show "(s(x := RI_X y)) v = RI_X (((atom (p \<bullet> x) \<rightleftharpoons> atom y) + p) \<bullet> v)"
  proof (cases "v = x")
    case True
    have moved: "(atom (p \<bullet> x) \<rightleftharpoons> atom y) \<bullet> (p \<bullet> x) = y"
      by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    show ?thesis unfolding True by (simp only: fun_upd_same permute_plus moved)
  next
    case False
    have v: "v \<in> dom T" using mem False unfolding ri_scope_dom_update by simp
    have sv: "s v = RI_X (p \<bullet> v)" by (rule ri_maps_agree_value[OF ag v])
    have sub: "(\<lambda>x. p \<bullet> x) ` dom T \<subseteq> dom U" by (rule ri_perm_value_image[OF pair ag])
    have pv: "p \<bullet> v \<in> dom U" using sub v by auto
    have ne1: "atom (p \<bullet> x) \<noteq> atom (p \<bullet> v)" using False by simp
    have ne2: "atom y \<noteq> atom (p \<bullet> v)" using y pv by auto
    have fixed: "(atom (p \<bullet> x) \<rightleftharpoons> atom y) \<bullet> (p \<bullet> v) = p \<bullet> v"
      by (rule ri_swap_fix_atom[OF ne1 ne2])
    show ?thesis unfolding permute_plus using False sv fixed by simp
  qed
qed

lemma ri_typed_proc_swap_fixed:
  assumes wf: "ri_proc_wf G T P"
    and a: "A \<notin> atom ` dom G" "A \<notin> atom ` dom T"
    and b: "B \<notin> atom ` dom G" "B \<notin> atom ` dom T"
  shows "(A \<rightleftharpoons> B) \<bullet> P = P"
proof -
  have sub: "supp P \<subseteq> atom ` dom G \<union> atom ` dom T" by (rule ri_proc_wf_support[OF wf])
  have fa: "A \<sharp> P" using sub a unfolding fresh_def by auto
  have fb: "B \<sharp> P" using sub b unfolding fresh_def by auto
  show ?thesis by (rule swap_fresh_fresh[OF fa fb])
qed

lemma ri_name_perm_outer_fixed:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
    and ag: "ri_maps_agree G T g s (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
    and a: "a \<notin> dom G" and b: "b \<notin> dom H"
  shows "((atom (p \<bullet> a) \<rightleftharpoons> atom b) + p) \<bullet> P = p \<bullet> P"
proof -
  have wf': "ri_proc_wf (p \<bullet> G) (p \<bullet> T) (p \<bullet> P)" by (rule ri_proc_wf_perm_forward[OF wf])
  have aa: "p \<bullet> a \<notin> dom (p \<bullet> G)" by (rule ri_ctx_absent_perm[OF a])
  have sub: "dom (p \<bullet> G) \<subseteq> dom H"
    using ri_perm_name_image[OF pair ag] by (simp only: ri_ctx_perm_dom)
  have bb: "b \<notin> dom (p \<bullet> G)" using sub b by auto
  have a1: "atom (p \<bullet> a) \<notin> atom ` dom (p \<bullet> G)" using aa by auto
  have b1: "atom b \<notin> atom ` dom (p \<bullet> G)" using bb by auto
  have a2: "atom (p \<bullet> a) \<notin> atom ` dom (p \<bullet> T)" by auto
  have b2: "atom b \<notin> atom ` dom (p \<bullet> T)" by auto
  show ?thesis unfolding permute_plus by (rule ri_typed_proc_swap_fixed[OF wf' a1 a2 b1 b2])
qed

lemma ri_value_perm_outer_fixed:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
    and ag: "ri_maps_agree G T g s (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
    and x: "x \<notin> dom T" and y: "y \<notin> dom U"
  shows "((atom (p \<bullet> x) \<rightleftharpoons> atom y) + p) \<bullet> P = p \<bullet> P"
proof -
  have wf': "ri_proc_wf (p \<bullet> G) (p \<bullet> T) (p \<bullet> P)" by (rule ri_proc_wf_perm_forward[OF wf])
  have xx: "p \<bullet> x \<notin> dom (p \<bullet> T)" by (rule ri_ctx_absent_perm[OF x])
  have sub: "dom (p \<bullet> T) \<subseteq> dom U"
    using ri_perm_value_image[OF pair ag] by (simp only: ri_ctx_perm_dom)
  have yy: "y \<notin> dom (p \<bullet> T)" using sub y by auto
  have a1: "atom (p \<bullet> x) \<notin> atom ` dom (p \<bullet> G)" by auto
  have b1: "atom y \<notin> atom ` dom (p \<bullet> G)" by auto
  have a2: "atom (p \<bullet> x) \<notin> atom ` dom (p \<bullet> T)" using xx by auto
  have b2: "atom y \<notin> atom ` dom (p \<bullet> T)" using yy by auto
  show ?thesis unfolding permute_plus by (rule ri_typed_proc_swap_fixed[OF wf' a1 a2 b1 b2])
qed

lemma ri_proc_subst_perm_result:
  assumes r: "ri_proc_subst G T H U g s P Q"
    and ag: "ri_maps_agree G T g s (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
  shows "Q = p \<bullet> P"
  using r ag
proof (induction arbitrary: p rule: ri_proc_subst.induct)
  case PSZero
  show ?case by (simp only: ri_proc.perm_simps)
next
  case PSPar
  note a = PSPar.IH(1)[OF PSPar.prems]
  note b = PSPar.IH(2)[OF PSPar.prems]
  show ?case by (simp only: ri_proc.perm_simps a b)
next
  case PSRep
  note a = PSRep.IH[OF PSRep.prems]
  show ?case by (simp only: ri_proc.perm_simps a)
next
  case (PSNew G T H U g s a b K P P')
  let ?q = "(atom (p \<bullet> a) \<rightleftharpoons> atom b) + p"
  have ag': "ri_maps_agree (G(a := Some K)) T (g(a := b)) s
      (\<lambda>n. ?q \<bullet> n) (\<lambda>x. RI_X (?q \<bullet> x))"
    by (rule ri_name_perm_lift_agree[OF PSNew.hyps(1) PSNew.prems PSNew.hyps(2,3)])
  have rec: "P' = ?q \<bullet> P" by (rule PSNew.IH[OF ag'])
  have moved: "?q \<bullet> a = b"
    unfolding permute_plus by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have outer: "ri_proc_subst G T H U g s (RIPNew a K P) (RIPNew b K P')"
    by (rule ri_proc_subst.PSNew[OF PSNew.hyps])
  have wf: "ri_proc_wf G T (RIPNew a K P)" by (rule ri_proc_subst_source[OF outer])
  have fixed: "?q \<bullet> RIPNew a K P = p \<bullet> RIPNew a K P"
    by (rule ri_name_perm_outer_fixed[OF wf PSNew.hyps(1) PSNew.prems PSNew.hyps(2,3)])
  have eq: "?q \<bullet> RIPNew a K P = RIPNew b K P'"
    by (simp only: ri_proc.perm_simps permute_pure moved rec[symmetric])
  show ?case by (rule trans[OF eq[symmetric] fixed])
next
  case (PSNIn G T H U g s a n m K P P')
  let ?q = "(atom (p \<bullet> n) \<rightleftharpoons> atom m) + p"
  have ag': "ri_maps_agree (G(n := Some K)) T (g(n := m)) s
      (\<lambda>n. ?q \<bullet> n) (\<lambda>x. RI_X (?q \<bullet> x))"
    by (rule ri_name_perm_lift_agree[OF PSNIn.hyps(1) PSNIn.prems PSNIn.hyps(3,4)])
  have rec: "P' = ?q \<bullet> P" by (rule PSNIn.IH[OF ag'])
  have moved: "?q \<bullet> n = m"
    unfolding permute_plus by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have am: "a \<in> dom G" using PSNIn.hyps(2) by (simp add: dom_def)
  have ne: "a \<noteq> n" using am PSNIn.hyps(3) by auto
  have am': "a \<in> dom (G(n := Some K))" unfolding ri_scope_dom_update using am by simp
  have subject0: "(g(n := m)) a = ?q \<bullet> a" by (rule ri_maps_agree_name[OF ag' am'])
  have subject: "g a = ?q \<bullet> a" using subject0 ne by simp
  have outer: "ri_proc_subst G T H U g s (RIPNIn a n K P) (RIPNIn (g a) m K P')"
    by (rule ri_proc_subst.PSNIn[OF PSNIn.hyps])
  have wf: "ri_proc_wf G T (RIPNIn a n K P)" by (rule ri_proc_subst_source[OF outer])
  have fixed: "?q \<bullet> RIPNIn a n K P = p \<bullet> RIPNIn a n K P"
    by (rule ri_name_perm_outer_fixed[OF wf PSNIn.hyps(1) PSNIn.prems PSNIn.hyps(3,4)])
  have eq: "?q \<bullet> RIPNIn a n K P = RIPNIn (g a) m K P'"
    by (simp only: ri_proc.perm_simps permute_pure moved subject[symmetric] rec[symmetric])
  show ?case by (rule trans[OF eq[symmetric] fixed])
next
  case (PSNOut G T H U g s a n K)
  have am: "a \<in> dom G" using PSNOut.hyps(2) by (simp add: dom_def)
  have nm: "n \<in> dom G" using PSNOut.hyps(3) by (simp add: dom_def)
  have ae: "g a = p \<bullet> a" by (rule ri_maps_agree_name[OF PSNOut.prems am])
  have ne: "g n = p \<bullet> n" by (rule ri_maps_agree_name[OF PSNOut.prems nm])
  show ?case by (simp only: ri_proc.perm_simps ae ne)
next
  case (PSVIn G T H U g s e D x y P P')
  let ?q = "(atom (p \<bullet> x) \<rightleftharpoons> atom y) + p"
  have ag': "ri_maps_agree G (T(x := Some D)) g (s(x := RI_X y))
      (\<lambda>n. ?q \<bullet> n) (\<lambda>v. RI_X (?q \<bullet> v))"
    by (rule ri_value_perm_lift_agree[OF PSVIn.hyps(1) PSVIn.prems PSVIn.hyps(3,4)])
  have rec: "P' = ?q \<bullet> P" by (rule PSVIn.IH[OF ag'])
  have moved: "?q \<bullet> x = y"
    unfolding permute_plus by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have subject0: "ri_rename g e = ri_rename (\<lambda>a. ?q \<bullet> a) e"
    by (rule ri_rename_agree_dim, rule PSVIn.hyps(2), rule ri_maps_agree_name, rule ag', assumption)
  have subject: "ri_rename g e = ?q \<bullet> e" by (rule subject0[unfolded ri_rename_permutation])
  have outer: "ri_proc_subst G T H U g s (RIPVIn e x P) (RIPVIn (ri_rename g e) y P')"
    by (rule ri_proc_subst.PSVIn[OF PSVIn.hyps])
  have wf: "ri_proc_wf G T (RIPVIn e x P)" by (rule ri_proc_subst_source[OF outer])
  have fixed: "?q \<bullet> RIPVIn e x P = p \<bullet> RIPVIn e x P"
    by (rule ri_value_perm_outer_fixed[OF wf PSVIn.hyps(1) PSVIn.prems PSVIn.hyps(3,4)])
  have eq: "?q \<bullet> RIPVIn e x P = RIPVIn (ri_rename g e) y P'"
    by (simp only: ri_proc.perm_simps moved subject[symmetric] rec[symmetric])
  show ?case by (rule trans[OF eq[symmetric] fixed])
next
  case (PSVOut G T H U g s a D v)
  have am: "a \<in> dom G" using PSVOut.hyps(2) by (simp add: dom_def)
  have ae: "g a = p \<bullet> a" by (rule ri_maps_agree_name[OF PSVOut.prems am])
  have sub: "ri_expr_vars v \<subseteq> dom T" by (rule ri_value_vars_declared[OF PSVOut.hyps(3)])
  have ve: "ri_subst_expr s id v = ri_subst_expr (\<lambda>x. RI_X (p \<bullet> x)) id v"
    by (rule ri_subst_expr_agree, rule ri_maps_agree_value, rule PSVOut.prems, rule subsetD[OF sub], assumption)
  show ?case by (simp only: ri_proc.perm_simps ae ve ri_value_subst_perm)
next
  case (PSNGuard G T H U g s c P P')
  have sub: "ri_ncond_names c \<subseteq> dom G" by (rule ri_ncond_wf_names[OF PSNGuard.hyps(2)])
  have ce: "ri_ncond_rename g c = ri_ncond_rename (\<lambda>a. p \<bullet> a) c"
    by (rule ri_ncond_rename_agree, rule ri_maps_agree_name, rule PSNGuard.prems, rule subsetD[OF sub], assumption)
  have rec: "P' = p \<bullet> P" by (rule PSNGuard.IH[OF PSNGuard.prems])
  show ?case by (simp only: ri_proc.perm_simps ce ri_ncond_rename_perm rec)
next
  case (PSVGuard G T H U g s c P P')
  have sub: "ri_vcond_vars c \<subseteq> dom T" by (rule ri_vcond_wf_vars[OF PSVGuard.hyps(2)])
  have ce: "ri_vcond_subst s c = ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c"
    by (rule ri_vcond_subst_agree, rule ri_maps_agree_value, rule PSVGuard.prems, rule subsetD[OF sub], assumption)
  have rec: "P' = p \<bullet> P" by (rule PSVGuard.IH[OF PSVGuard.prems])
  show ?case by (simp only: ri_proc.perm_simps ce ri_vcond_subst_perm rec)
qed

lemma ri_proc_subst_id_result:
  assumes r: "ri_proc_subst G T H U id RI_X P Q"
  shows "Q = P"
proof -
  have ag: "ri_maps_agree G T id RI_X (\<lambda>a. (0::perm) \<bullet> a) (\<lambda>x. RI_X ((0::perm) \<bullet> x))"
    unfolding ri_maps_agree_def by simp
  have eq: "Q = (0::perm) \<bullet> P" by (rule ri_proc_subst_perm_result[OF r ag])
  show ?thesis by (rule eq[unfolded permute_zero])
qed


section \<open>Substitution Context\<close>

(* Source theory: RI_Substitution_Context (v1.1.0). Original body follows. *)

text \<open>Identity maps on context inclusions are genuine identity
substitutions even if new declarations collide with an old binder
representative. The permutation-result theorem handles that collision.
Composition and functionality then establish context independence.\<close>

lemma ri_subst_pair_extension:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and ng: "ri_ctx_extends G H" and vt: "ri_ctx_extends T U"
  shows "ri_subst_pair G T H U id RI_X"
proof -
  have n: "ri_typed_map G H id" by (rule ri_typed_map_extension[OF fg fh ng])
  have v: "ri_typed_vsubst T U RI_X" by (rule ri_typed_vsubst_extension[OF ft fu vt])
  show ?thesis unfolding ri_subst_pair_def by (rule conjI[OF n v])
qed

lemma ri_proc_subst_extension_id:
  assumes wf: "ri_proc_wf G T P"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and ng: "ri_ctx_extends G H" and vt: "ri_ctx_extends T U"
  shows "ri_proc_subst G T H U id RI_X P P"
proof -
  have fin: "finite (dom G) \<and> finite (dom T)" by (rule ri_proc_wf_finite[OF wf])
  have pair: "ri_subst_pair G T H U id RI_X"
    by (rule ri_subst_pair_extension[OF fin[THEN conjunct1] fin[THEN conjunct2] fh fu ng vt])
  obtain Q where r: "ri_proc_subst G T H U id RI_X P Q"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  have eq: "Q = P" by (rule ri_proc_subst_id_result[OF r])
  show ?thesis by (rule r[unfolded eq])
qed

lemma ri_proc_wf_weaken:
  assumes wf: "ri_proc_wf G T P"
    and fh: "finite (dom H)" and fu: "finite (dom U)"
    and ng: "ri_ctx_extends G H" and vt: "ri_ctx_extends T U"
  shows "ri_proc_wf H U P"
  by (rule ri_proc_subst_target[OF ri_proc_subst_extension_id[OF wf fh fu ng vt]])

lemma ri_proc_subst_identity:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_proc_subst G T G T id RI_X P P"
proof -
  have fin: "finite (dom G) \<and> finite (dom T)" by (rule ri_proc_wf_finite[OF wf])
  have ge: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have te: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?thesis by (rule ri_proc_subst_extension_id[OF wf fin[THEN conjunct1] fin[THEN conjunct2] ge te])
qed

lemma ri_vmap_comp_left_id:
  fixes s :: "ri_vvar \<Rightarrow> ri_value_expression"
  shows "ri_vmap_comp RI_X s = s"
  by (rule ext) (simp add: ri_vmap_comp_def)

lemma ri_vmap_comp_right_id:
  fixes s :: "ri_vvar \<Rightarrow> ri_value_expression"
  shows "ri_vmap_comp s RI_X = s"
  by (rule ext) (simp add: ri_vmap_comp_def)

lemma ri_proc_subst_context_extension:
  assumes r: "ri_proc_subst G T H U g s P Q"
    and pair: "ri_subst_pair G' T' H' U' h t"
    and eg: "ri_ctx_extends G G'" and et: "ri_ctx_extends T T'"
    and eh: "ri_ctx_extends H H'" and eu: "ri_ctx_extends U U'"
    and ag: "ri_maps_agree G T g s h t"
  shows "ri_proc_subst G' T' H' U' h t P Q"
proof -
  have src: "ri_proc_wf G T P" by (rule ri_proc_subst_source[OF r])
  have dst: "ri_proc_wf H U Q" by (rule ri_proc_subst_target[OF r])
  note fin = ri_subst_pair_finite[OF pair]
  have src_id: "ri_proc_subst G T G' T' id RI_X P P"
    by (rule ri_proc_subst_extension_id[OF src fin(1,2) eg et])
  have dst_id: "ri_proc_subst H U H' U' id RI_X Q Q"
    by (rule ri_proc_subst_extension_id[OF dst fin(3,4) eh eu])
  have wf': "ri_proc_wf G' T' P" by (rule ri_proc_subst_target[OF src_id])
  obtain R where r': "ri_proc_subst G' T' H' U' h t P R"
    using ri_proc_subst_total[OF wf' pair] by (elim exE)
  have lhs0: "ri_proc_subst G T H' U' (id \<circ> g) (ri_vmap_comp RI_X s) P Q"
    by (rule ri_proc_subst_comp[OF r dst_id])
  have lhs: "ri_proc_subst G T H' U' g s P Q"
    using lhs0 by (simp only: id_comp ri_vmap_comp_left_id)
  have rhs0: "ri_proc_subst G T H' U' (h \<circ> id) (ri_vmap_comp t RI_X) P R"
    by (rule ri_proc_subst_comp[OF src_id r'])
  have rhs: "ri_proc_subst G T H' U' h t P R"
    using rhs0 by (simp only: comp_id ri_vmap_comp_right_id)
  have eq: "R = Q" by (rule sym, rule ri_proc_subst_unique_agree[OF lhs rhs ag])
  show ?thesis by (rule r'[unfolded eq])
qed

text \<open>Converse on a common admissible source: a larger-world
derivation has the same result as the smaller-world derivation. This
is not unrestricted typing strengthening; the small typing and typed
maps are necessary and are explicit.\<close>
lemma ri_proc_subst_context_restriction:
  assumes r: "ri_proc_subst G' T' H' U' h t P Q"
    and wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
    and eg: "ri_ctx_extends G G'" and et: "ri_ctx_extends T T'"
    and eh: "ri_ctx_extends H H'" and eu: "ri_ctx_extends U U'"
    and ag: "ri_maps_agree G T g s h t"
  shows "ri_proc_subst G T H U g s P Q"
proof -
  obtain R where small: "ri_proc_subst G T H U g s P R"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  have large_pair: "ri_subst_pair G' T' H' U' h t" by (rule ri_proc_subst_pair[OF r])
  have large: "ri_proc_subst G' T' H' U' h t P R"
    by (rule ri_proc_subst_context_extension[OF small large_pair eg et eh eu ag])
  have eq: "R = Q" by (rule ri_proc_subst_unique[OF large r])
  show ?thesis by (rule small[unfolded eq])
qed


section \<open>Substitution Function\<close>

(* Source theory: RI_Substitution_Function (v1.1.0). Original body follows. *)

text \<open>Only now introduce the function, using the proven existence
and uniqueness of the graph. Outside the well-typed domain the HOL
function has no specified semantics. All evaluation laws below carry
the original formation premises (or a graph witness).\<close>

definition ri_psubst where
  "ri_psubst G T H U g s P = (THE Q. ri_proc_subst G T H U g s P Q)"

lemma ri_psubst_eq:
  assumes r: "ri_proc_subst G T H U g s P Q"
  shows "ri_psubst G T H U g s P = Q"
  unfolding ri_psubst_def
proof (rule the_equality)
  show "ri_proc_subst G T H U g s P Q" by (rule r)
next
  fix R assume r': "ri_proc_subst G T H U g s P R"
  show "R = Q" by (rule ri_proc_subst_unique[OF r' r])
qed

lemma ri_psubst_graph:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "ri_proc_subst G T H U g s P (ri_psubst G T H U g s P)"
proof -
  obtain Q where r: "ri_proc_subst G T H U g s P Q"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  have eq: "ri_psubst G T H U g s P = Q" by (rule ri_psubst_eq[OF r])
  show ?thesis unfolding eq by (rule r)
qed

lemma ri_psubst_wf:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "ri_proc_wf H U (ri_psubst G T H U g s P)"
  by (rule ri_proc_subst_target[OF ri_psubst_graph[OF wf pair]])

lemma ri_psubst_graph_iff:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "ri_proc_subst G T H U g s P Q \<longleftrightarrow> ri_psubst G T H U g s P = Q"
proof (rule iffI)
  assume r: "ri_proc_subst G T H U g s P Q"
  show "ri_psubst G T H U g s P = Q" by (rule ri_psubst_eq[OF r])
next
  assume eq: "ri_psubst G T H U g s P = Q"
  show "ri_proc_subst G T H U g s P Q" by (rule ri_psubst_graph[OF wf pair, unfolded eq])
qed

lemma ri_psubst_identity:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_psubst G T G T id RI_X P = P"
  by (rule ri_psubst_eq[OF ri_proc_subst_identity[OF wf]])

lemma ri_psubst_comp:
  assumes wf: "ri_proc_wf G T P" and p: "ri_subst_pair G T H U g s"
    and q: "ri_subst_pair H U J W h t"
  shows "ri_psubst H U J W h t (ri_psubst G T H U g s P) =
         ri_psubst G T J W (h \<circ> g) (ri_vmap_comp t s) P"
proof -
  have r: "ri_proc_subst G T H U g s P (ri_psubst G T H U g s P)"
    by (rule ri_psubst_graph[OF wf p])
  have w: "ri_proc_wf H U (ri_psubst G T H U g s P)" by (rule ri_proc_subst_target[OF r])
  have r': "ri_proc_subst H U J W h t (ri_psubst G T H U g s P)
       (ri_psubst H U J W h t (ri_psubst G T H U g s P))"
    by (rule ri_psubst_graph[OF w q])
  show ?thesis by (rule sym, rule ri_psubst_eq[OF ri_proc_subst_comp[OF r r']])
qed

lemma ri_psubst_agree:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
    and ag: "ri_maps_agree G T g s h t"
  shows "ri_psubst G T H U h t P = ri_psubst G T H U g s P"
  by (rule ri_psubst_eq, rule ri_proc_subst_agree[OF ri_psubst_graph[OF wf pair] ag])

lemma ri_psubst_context_extension:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
    and pair': "ri_subst_pair G' T' H' U' h t"
    and eg: "ri_ctx_extends G G'" and et: "ri_ctx_extends T T'"
    and eh: "ri_ctx_extends H H'" and eu: "ri_ctx_extends U U'"
    and ag: "ri_maps_agree G T g s h t"
  shows "ri_psubst G' T' H' U' h t P = ri_psubst G T H U g s P"
  by (rule ri_psubst_eq, rule ri_proc_subst_context_extension[OF ri_psubst_graph[OF wf pair] pair' eg et eh eu ag])

lemma ri_psubst_bimap:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "ri_psubst (p \<bullet> G) (p \<bullet> T) (q \<bullet> H) (q \<bullet> U)
           (ri_bimap p q g) (ri_bimap p q s) (p \<bullet> P) =
         q \<bullet> ri_psubst G T H U g s P"
  by (rule ri_psubst_eq, rule ri_proc_subst_bimap[OF ri_psubst_graph[OF wf pair]])

end
