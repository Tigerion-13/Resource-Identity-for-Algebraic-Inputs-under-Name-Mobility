theory RI_Demand_Joint_Transport
  imports RI_Demand_Binder_Alignment
begin

text \<open>A witness moves chart representatives and value binders jointly.
The reference correspondence is pointwise, so equal kinds or payloads
never license a change of subject. The point equation includes undeclared
binders, making inversion and composition exact.\<close>
definition ri_demand_joint_move :: "'d ri_nctx \<Rightarrow> 'd ri_hctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> ri_chart \<Rightarrow> ri_sem_demand \<Rightarrow> perm \<Rightarrow> bool" where
  "ri_demand_joint_move G H T c d b e p \<longleftrightarrow>
    p \<bullet> ri_chart_env G H c = ri_chart_env G H b \<and>
    (\<forall>x\<in>dom T. p \<bullet> x = x) \<and>
    (\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u) \<and>
    (\<forall>z. e (p \<bullet> z) = d z)"

lemma ri_demand_joint_parts:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "p \<bullet> ri_chart_env G H c = ri_chart_env G H b"
    and "\<forall>x\<in>dom T. p \<bullet> x = x"
    and "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
    and "\<forall>z. e (p \<bullet> z) = d z"
proof -
  show "p \<bullet> ri_chart_env G H c = ri_chart_env G H b" by (fact m[unfolded ri_demand_joint_move_def, THEN conjunct1])
  show "\<forall>x\<in>dom T. p \<bullet> x = x" by (fact m[unfolded ri_demand_joint_move_def, THEN conjunct2, THEN conjunct1])
  show "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (fact m[unfolded ri_demand_joint_move_def, THEN conjunct2, THEN conjunct2, THEN conjunct1])
  show "\<forall>z. e (p \<bullet> z) = d z" by (fact m[unfolded ri_demand_joint_move_def, THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

lemma ri_demand_joint_base_values:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "p \<bullet> T = T"
  by (rule ri_boundary_ctx_fixed, rule ri_demand_joint_parts(2), fact m)

lemma ri_demand_joint_zero:
  "ri_demand_joint_move G H T c d c d 0"
  unfolding ri_demand_joint_move_def by (simp add: permute_zero)

lemma ri_demand_joint_inverse:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "ri_demand_joint_move G H T b e c d (-p)"
proof -
  note env = ri_demand_joint_parts(1)[OF m]
  have env_inv: "(-p) \<bullet> ri_chart_env G H b = ri_chart_env G H c"
    unfolding env[symmetric] by (rule permute_minus_cancel)
  have vars: "\<forall>x\<in>dom T. (-p) \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar assume x: "x \<in> dom T"
    have eq: "p \<bullet> x = x" by (rule bspec, rule ri_demand_joint_parts(2), fact m, fact x)
    show "(-p) \<bullet> x = x" by (rule ri_boundary_inverse_fixed, fact eq)
  qed
  have refs: "\<forall>u\<in>ri_refs G H. (-p) \<bullet> ri_realize_ref b u = ri_realize_ref c u"
  proof (rule ballI)
    fix u :: ri_reference assume u: "u \<in> ri_refs G H"
    have eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule bspec, rule ri_demand_joint_parts(3), fact m, fact u)
    show "(-p) \<bullet> ri_realize_ref b u = ri_realize_ref c u" unfolding eq[symmetric] by (rule permute_minus_cancel)
  qed
  have rows: "\<forall>z. d ((-p) \<bullet> z) = e z"
  proof (rule allI)
    fix z :: ri_vvar
    have eq: "e (p \<bullet> ((-p) \<bullet> z)) = d ((-p) \<bullet> z)"
      by (rule spec, rule ri_demand_joint_parts(4), fact m)
    have coord: "p \<bullet> ((-p) \<bullet> z) = z" by simp
    show "d ((-p) \<bullet> z) = e z" by (rule sym, fact eq[unfolded coord])
  qed
  show ?thesis unfolding ri_demand_joint_move_def by (rule conjI, fact env_inv, rule conjI, fact vars, rule conjI, fact refs, fact rows)
qed

lemma ri_demand_joint_plus:
  assumes m: "ri_demand_joint_move G H T c d b e p" and n: "ri_demand_joint_move G H T b e a f q"
  shows "ri_demand_joint_move G H T c d a f (q + p)"
proof -
  note p = ri_demand_joint_parts[OF m]
  note q = ri_demand_joint_parts[OF n]
  have env: "(q + p) \<bullet> ri_chart_env G H c = ri_chart_env G H a"
    by (simp only: permute_plus p(1) q(1))
  have vars: "\<forall>x\<in>dom T. (q + p) \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar assume x: "x \<in> dom T"
    have px: "p \<bullet> x = x" by (rule bspec, fact p(2), fact x)
    have qx: "q \<bullet> x = x" by (rule bspec, fact q(2), fact x)
    show "(q + p) \<bullet> x = x" by (simp only: permute_plus px qx)
  qed
  have refs: "\<forall>u\<in>ri_refs G H. (q + p) \<bullet> ri_realize_ref c u = ri_realize_ref a u"
  proof (rule ballI)
    fix u :: ri_reference assume u: "u \<in> ri_refs G H"
    have pu: "p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule bspec, fact p(3), fact u)
    have qu: "q \<bullet> ri_realize_ref b u = ri_realize_ref a u" by (rule bspec, fact q(3), fact u)
    show "(q + p) \<bullet> ri_realize_ref c u = ri_realize_ref a u" by (simp only: permute_plus pu qu)
  qed
  have rows: "\<forall>z. f ((q + p) \<bullet> z) = d z"
  proof (rule allI)
    fix z :: ri_vvar
    have pz: "e (p \<bullet> z) = d z" by (rule spec, fact p(4))
    have qz: "f (q \<bullet> (p \<bullet> z)) = e (p \<bullet> z)" by (rule spec, fact q(4))
    show "f ((q + p) \<bullet> z) = d z" by (simp only: permute_plus qz pz)
  qed
  show ?thesis unfolding ri_demand_joint_move_def by (rule conjI, fact env, rule conjI, fact vars, rule conjI, fact refs, fact rows)
qed

lemma ri_demand_joint_chart_refresh:
  fixes G :: "'d ri_nctx" and U :: "'d ri_vctx"
  assumes r: "ri_chart_refresh G H T c b p" and c: "ri_chart_ok G H c" and b: "ri_chart_ok G H b"
  shows "ri_demand_joint_move G H U c d b d p"
proof -
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H b" by (rule ri_chart_refresh_env, fact r, fact c, fact b)
  have vars: "\<forall>x\<in>dom U. p \<bullet> x = x"
  proof (rule ballI)
    fix x :: ri_vvar
    assume x_dom: "x \<in> dom U"
    show "p \<bullet> x = x"
      by (rule ri_chart_refresh_value_fixed[OF r])
  qed
  have refs: "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
  proof (rule ballI)
    fix u :: ri_reference
    assume u_ref: "u \<in> ri_refs G H"
    show "p \<bullet> ri_realize_ref c u = ri_realize_ref b u"
      by (rule ri_chart_refresh_ref[OF r], fact u_ref)
  qed
  have rows: "\<forall>z. d (p \<bullet> z) = d z"
  proof (rule allI)
    fix z :: ri_vvar
    have eq: "p \<bullet> z = z" by (rule ri_chart_refresh_value_fixed, fact r)
    show "d (p \<bullet> z) = d z" unfolding eq by (rule refl)
  qed
  show ?thesis unfolding ri_demand_joint_move_def by (rule conjI, fact env, rule conjI, fact vars, rule conjI, fact refs, fact rows)
qed

lemma ri_demand_joint_realize:
  assumes m: "ri_demand_joint_move G H T c d b e p" and ok: "ri_sem_demand_ok G H T d"
  shows "ri_demand_move p (ri_realize_demand c d) = ri_realize_demand b e"
proof (rule ri_boundary_perm_ext[where p=p])
  fix z :: ri_vvar
  have row: "e (p \<bullet> z) = d z" by (rule spec, rule ri_demand_joint_parts(4), fact m)
  show "ri_demand_move p (ri_realize_demand c d) (p \<bullet> z) = ri_realize_demand b e (p \<bullet> z)"
  proof (cases "d z")
    case None
    show ?thesis unfolding ri_demand_move_at ri_realize_demand_def row None by simp
  next
    case (Some u)
    have mem: "u \<in> ri_refs G H" by (rule ri_sem_demand_ref, fact ok, fact Some)
    have eq: "p \<bullet> ri_realize_ref c u = ri_realize_ref b u" by (rule bspec, rule ri_demand_joint_parts(3), fact m, fact mem)
    show ?thesis unfolding ri_demand_move_at ri_realize_demand_def row Some by (simp add: eq)
  qed
qed

lemma ri_demand_joint_target:
  assumes m: "ri_demand_joint_move G H T c d b e p" and c: "ri_chart_ok G H c" and b: "ri_chart_ok G H b"
    and d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
  shows "p \<bullet> ri_sem_demand_target G H T d = ri_sem_demand_target G H T e"
proof -
  have eq: "ri_demand_target (p \<bullet> ri_chart_env G H c) (p \<bullet> T) (ri_demand_move p (ri_realize_demand c d)) = p \<bullet> ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d)"
    by (rule ri_demand_target_move)
  have rc: "ri_demand_target (ri_chart_env G H c) T (ri_realize_demand c d) = ri_sem_demand_target G H T d" by (rule ri_sem_demand_target_realize, fact c, fact d)
  have rb: "ri_demand_target (ri_chart_env G H b) T (ri_realize_demand b e) = ri_sem_demand_target G H T e" by (rule ri_sem_demand_target_realize, fact b, fact e)
  show ?thesis by (fact eq[symmetric, unfolded ri_demand_joint_parts(1)[OF m] ri_demand_joint_base_values[OF m] ri_demand_joint_realize[OF m d] rc rb])
qed

lemma ri_demand_joint_bijection:
  assumes m: "ri_demand_joint_move G H T c d b e p"
  shows "bij_betw (\<lambda>z::ri_vvar. p \<bullet> z) (dom d) (dom e)"
proof -
  have row: "\<And>z. e (p \<bullet> z) = d z"
  proof -
    fix z :: ri_vvar
    show "e (p \<bullet> z) = d z" by (rule spec, rule ri_demand_joint_parts(4), fact m)
  qed
  have im: "(\<lambda>z::ri_vvar. p \<bullet> z) ` dom d = dom e"
  proof (rule set_eqI)
    fix y :: ri_vvar
    let ?z = "(-p) \<bullet> y"
    have eq: "p \<bullet> ?z = y" by simp
    have mem: "(p \<bullet> ?z \<in> (\<lambda>z::ri_vvar. p \<bullet> z) ` dom d) \<longleftrightarrow> ?z \<in> dom d" by (rule ri_boundary_perm_mem)
    have row_at: "e (p \<bullet> ?z) = d ?z" by (rule row)
    have de: "(?z \<in> dom d) = (p \<bullet> ?z \<in> dom e)"
      by (simp only: dom_def mem_Collect_eq row_at)
    have both: "(p \<bullet> ?z \<in> (\<lambda>z::ri_vvar. p \<bullet> z) ` dom d) = (p \<bullet> ?z \<in> dom e)"
      by (rule trans, fact mem, fact de)
    show "(y \<in> (\<lambda>z::ri_vvar. p \<bullet> z) ` dom d) = (y \<in> dom e)"
      by (fact both[unfolded eq])
  qed
  have inj: "inj_on (\<lambda>z::ri_vvar. p \<bullet> z) (dom d)"
    by (rule inj_onI, simp only: ri_boundary_perm_eq)
  show ?thesis unfolding bij_betw_def by (rule conjI, fact inj, fact im)
qed

text \<open>Every prescribed subject-preserving binder bijection is realized.
The finite alignment lemma does not require disjoint binder ranges.\<close>
lemma ri_demand_joint_prescribed:
  fixes r :: "ri_vvar \<Rightarrow> ri_vvar"
  assumes d: "ri_sem_demand_ok G H T d" and e: "ri_sem_demand_ok G H T e"
    and bij: "bij_betw r (dom d) (dom e)"
    and rows: "\<And>z. z \<in> dom d \<Longrightarrow> e (r z) = d z"
  shows "\<exists>p. ri_demand_joint_move G H T c d c e p \<and> ri_value_only_perm p \<and> (\<forall>z\<in>dom d. p \<bullet> z = r z)"
proof -
  have fin: "finite (dom d)" by (fact d[unfolded ri_sem_demand_ok_def, THEN conjunct1])
  have inj_id: "inj_on id (dom d)" by (rule inj_onI, simp)
  have inj_r: "inj_on r (dom d)" by (fact bij[unfolded bij_betw_def, THEN conjunct1])
  have im: "r ` dom d = dom e" by (fact bij[unfolded bij_betw_def, THEN conjunct2])
  have raw_dis: "dom d \<inter> dom T = {}" by (fact d[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have idim: "id ` dom d = dom d"
    by (rule set_eqI, simp add: id_def)
  have dis: "id ` dom d \<inter> dom T = {}" unfolding idim by (fact raw_dis)
  have dis_r: "r ` dom d \<inter> dom T = {}" unfolding im by (fact e[unfolded ri_sem_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have ex: "\<exists>p. ri_base_fixes p G T \<and> (\<forall>z\<in>dom d. p \<bullet> id z = r z) \<and> ri_value_only_perm p"
    by (rule ri_binder_align_finite, fact fin, fact inj_id, fact inj_r, fact dis, fact dis_r)
  from ex obtain p where fixed: "ri_base_fixes p G T" and at_id: "\<forall>z\<in>dom d. p \<bullet> id z = r z" and value_only: "ri_value_only_perm p"
    by (elim exE conjE)
  have at: "\<forall>z\<in>dom d. p \<bullet> z = r z" by (fact at_id[unfolded id_apply])
  have names: "\<forall>a::ri_name. p \<bullet> a = a" by (fact value_only[unfolded ri_value_only_perm_def, THEN conjunct1])
  have fixed_names: "\<forall>a\<in>dom (ri_chart_env G H c). p \<bullet> a = a"
  proof (rule ballI)
    fix a :: ri_name
    assume a_dom: "a \<in> dom (ri_chart_env G H c)"
    show "p \<bullet> a = a"
      by (rule spec[where x=a], fact names)
  qed
  have env: "p \<bullet> ri_chart_env G H c = ri_chart_env G H c"
    by (rule ri_boundary_ctx_fixed, fact fixed_names)
  have refs: "\<forall>u\<in>ri_refs G H. p \<bullet> ri_realize_ref c u = ri_realize_ref c u"
  proof (rule ballI)
    fix u :: ri_reference
    assume u_ref: "u \<in> ri_refs G H"
    show "p \<bullet> ri_realize_ref c u = ri_realize_ref c u"
      by (rule spec[where x="ri_realize_ref c u"], fact names)
  qed
  have im_p: "(\<lambda>z::ri_vvar. p \<bullet> z) ` dom d = dom e"
  proof -
    have eq: "(\<lambda>z::ri_vvar. p \<bullet> z) ` dom d = r ` dom d"
    proof (rule image_cong, rule refl)
      fix z :: ri_vvar
      assume z_dom: "z \<in> dom d"
      show "p \<bullet> z = r z"
        by (rule bspec, fact at, fact z_dom)
    qed
    show ?thesis by (rule trans, fact eq, fact im)
  qed
  have every: "\<forall>z. e (p \<bullet> z) = d z"
  proof (rule allI)
    fix z :: ri_vvar
    show "e (p \<bullet> z) = d z"
    proof (cases "z \<in> dom d")
      case True
      have eq: "p \<bullet> z = r z" by (rule bspec, fact at, fact True)
      show ?thesis unfolding eq by (rule rows, fact True)
    next
      case False
      have absent: "p \<bullet> z \<notin> dom e" unfolding im_p[symmetric] ri_boundary_perm_mem by (fact False)
      have a: "d z = None" using False unfolding dom_def by (cases "d z") auto
      have b: "e (p \<bullet> z) = None" using absent unfolding dom_def by (cases "e (p \<bullet> z)") auto
      show ?thesis unfolding a b by (rule refl)
    qed
  qed
  have m: "ri_demand_joint_move G H T c d c e p" unfolding ri_demand_joint_move_def
    by (rule conjI, fact env, rule conjI, fact fixed[unfolded ri_base_fixes_def, THEN conjunct2], rule conjI, fact refs, fact every)
  show ?thesis by (rule exI[where x=p], rule conjI, fact m, rule conjI, fact value_only, fact at)
qed

end
