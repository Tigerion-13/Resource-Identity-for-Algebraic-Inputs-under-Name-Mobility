theory RI_Canonical_Demand_Equivariance
  imports RI_Demand_Equivariance
begin

lemma ri_canonical_binder_move_inj:
  fixes z :: "ri_role set \<Rightarrow> ri_vvar"
  assumes inj: "inj_on z (ri_resources k e)"
  shows "inj_on (\<lambda>r. p \<bullet> z r) (ri_resources k (p \<bullet> e))"
  unfolding ri_resources_perm_input
proof (rule inj_onI)
  fix r t assume r: "r \<in> ri_resources k e" and t: "t \<in> ri_resources k e"
    and eq: "p \<bullet> z r = p \<bullet> z t"
  have eq': "z r = z t" by (rule ri_boundary_perm_eq[THEN iffD1], rule eq)
  show "r = t" by (rule inj_onD, rule inj, rule eq', rule r, rule t)
qed

lemma ri_canonical_binder_move_image:
  fixes z :: "ri_role set \<Rightarrow> ri_vvar"
  shows "(\<lambda>r. p \<bullet> z r) ` ri_resources k (p \<bullet> e) = (\<lambda>x. p \<bullet> x) ` (z ` ri_resources k e)"
  unfolding ri_resources_perm_input by blast

lemma ri_canonical_binder_move_fresh:
  fixes x :: ri_vvar and T :: "'d ri_vctx"
  assumes fr: "z ` ri_resources k e \<inter> insert x (dom T) = {}"
  shows "(\<lambda>r. p \<bullet> z r) ` ri_resources k (p \<bullet> e) \<inter> insert (p \<bullet> x) (dom (p \<bullet> T)) = {}"
proof -
  have eq: "(\<lambda>y. p \<bullet> y) ` insert x (dom T) = insert (p \<bullet> x) (dom (p \<bullet> T))"
    unfolding ri_ctx_perm_dom image_insert by (rule refl)
  have dis: "((\<lambda>y. p \<bullet> y) ` (z ` ri_resources k e)) \<inter> ((\<lambda>y. p \<bullet> y) ` insert x (dom T)) = {}"
    by (rule ri_boundary_perm_disjoint[THEN iffD2], rule fr)
  show ?thesis unfolding ri_canonical_binder_move_image by (fact dis[unfolded eq])
qed

lemma ri_canonical_demand_move:
  assumes inj: "inj_on z (ri_resources k e)"
  shows "ri_canonical_demand k (p \<bullet> e) (\<lambda>r. p \<bullet> z r) = ri_demand_move p (ri_canonical_demand k e z)"
proof (rule ri_boundary_perm_ext[where p=p])
  fix x :: ri_vvar
  let ?d = "ri_canonical_demand k e z"
  let ?d' = "ri_canonical_demand k (p \<bullet> e) (\<lambda>r. p \<bullet> z r)"
  show "?d' (p \<bullet> x) = ri_demand_move p ?d (p \<bullet> x)"
  proof (cases "x \<in> dom ?d")
    case True
    obtain r where r: "r \<in> ri_resources k e" and x: "x = z r"
      using True unfolding ri_canonical_demand_dom by (elim imageE) auto
    have r': "r \<in> ri_resources k (p \<bullet> e)" unfolding ri_resources_perm_input by (rule r)
    have d: "?d (z r) = Some (ri_rho e r)" by (rule ri_canonical_demand_at, rule inj, rule r)
    have d': "?d' (p \<bullet> z r) = Some (ri_rho (p \<bullet> e) r)"
      by (rule ri_canonical_demand_at, rule ri_canonical_binder_move_inj, rule inj, rule r')
    have rho: "ri_rho (p \<bullet> e) r = p \<bullet> ri_rho e r" by (rule ri_rho_perm_input, rule r)
    show ?thesis unfolding x ri_demand_move_at d d' rho by simp
  next
    case False
    have im: "dom ?d' = (\<lambda>y. p \<bullet> y) ` dom ?d"
      unfolding ri_canonical_demand_dom by (rule ri_canonical_binder_move_image)
    have no: "p \<bullet> x \<notin> dom ?d'" unfolding im using False by simp
    have none: "?d x = None" using False unfolding dom_def by (cases "?d x") auto
    have none': "?d' (p \<bullet> x) = None" using no unfolding dom_def by (cases "?d' (p \<bullet> x)") auto
    show ?thesis unfolding none' ri_demand_move_at none by simp
  qed
qed

lemma ri_canonical_aggregate_move:
  "ri_aggregate k (p \<bullet> e) (RI_X \<circ> (\<lambda>r. p \<bullet> z r)) = p \<bullet> ri_aggregate k e (RI_X \<circ> z)"
proof -
  have eq: "(RI_X \<circ> (\<lambda>r. p \<bullet> z r)) = (\<lambda>r. p \<bullet> ((RI_X \<circ> z) r))"
    by (rule ext) (simp add: ri_expr_perm)
  show ?thesis unfolding eq by (rule ri_aggregate_perm)
qed

lemma ri_canonical_receive_move:
  assumes inj: "inj_on z (ri_resources k e)"
    and r: "ri_proc_subst G (T(x := Some D)) G (ri_demand_target G T (ri_canonical_demand k e z)) id
          (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) P Q"
  shows "ri_proc_subst (p \<bullet> G) ((p \<bullet> T)(p \<bullet> x := Some D)) (p \<bullet> G)
      (ri_demand_target (p \<bullet> G) (p \<bullet> T) (ri_canonical_demand k (p \<bullet> e) (\<lambda>r. p \<bullet> z r))) id
      (RI_X(p \<bullet> x := ri_aggregate k (p \<bullet> e) (RI_X \<circ> (\<lambda>r. p \<bullet> z r)))) (p \<bullet> P) (p \<bullet> Q)"
proof -
  have moved: "ri_proc_subst (p \<bullet> G) (p \<bullet> (T(x := Some D))) (p \<bullet> G)
    (p \<bullet> ri_demand_target G T (ri_canonical_demand k e z)) (ri_bimap p p id)
    (ri_bimap p p (RI_X(x := ri_aggregate k e (RI_X \<circ> z)))) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_proc_subst_bimap, rule r)
  have deq: "ri_canonical_demand k (p \<bullet> e) (\<lambda>r. p \<bullet> z r) = ri_demand_move p (ri_canonical_demand k e z)"
    by (rule ri_canonical_demand_move, rule inj)
  have target_eq: "ri_demand_target (p \<bullet> G) (p \<bullet> T)
      (ri_canonical_demand k (p \<bullet> e) (\<lambda>r. p \<bullet> z r)) =
      p \<bullet> ri_demand_target G T (ri_canonical_demand k e z)"
    by (subst deq, rule ri_demand_target_move)
  have agg_eq: "ri_aggregate k (p \<bullet> e) (RI_X \<circ> (\<lambda>r. p \<bullet> z r)) =
      p \<bullet> ri_aggregate k e (RI_X \<circ> z)"
    by (rule ri_canonical_aggregate_move)
  have map_eq: "ri_bimap p p (RI_X(x := ri_aggregate k e (RI_X \<circ> z))) =
       RI_X(p \<bullet> x := p \<bullet> ri_aggregate k e (RI_X \<circ> z))"
    by (subst ri_bimap_update, subst ri_bimap_diag_X, rule refl)
  show ?thesis
    by (subst target_eq, subst agg_eq,
        fact moved[unfolded ri_ctx_update_perm ri_bimap_diag_id map_eq])
qed

end
