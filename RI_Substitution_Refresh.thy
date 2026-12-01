theory RI_Substitution_Refresh
  imports RI_Substitution_Transport
begin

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

end
