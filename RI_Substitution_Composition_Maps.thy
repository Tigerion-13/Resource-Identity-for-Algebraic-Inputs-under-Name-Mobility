theory RI_Substitution_Composition_Maps
  imports RI_Substitution_Functionality
begin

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

end
