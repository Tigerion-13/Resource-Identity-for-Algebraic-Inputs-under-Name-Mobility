theory RI_Substitution_Permutation
  imports RI_Substitution_Composition
begin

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

end
