theory RI_Residual_World_Extension
  imports RI_Promotion_Extension_Naturality
begin

text \<open>Extend a declaration-preserving map on its actual domain, not
on the entire atom sort. The new source and target coordinates are fresh
only in the respective base contexts.\<close>
lemma ri_res_update_bij:
  assumes bij: "bij_betw f A B" and a: "a \<notin> A" and b: "b \<notin> B"
  shows "bij_betw (f(a := b)) (insert a A) (insert b B)"
proof -
  have im: "f ` A = B" by (fact bij[unfolded bij_betw_def, THEN conjunct2])
  have inj: "inj_on f A" by (fact bij[unfolded bij_betw_def, THEN conjunct1])
  have old: "(f(a := b)) ` A = f ` A"
  proof (rule image_cong, rule refl)
    fix x assume x: "x \<in> A"
    have ne: "x \<noteq> a" using x a by auto
    show "(f(a := b)) x = f x" using ne by simp
  qed
  have old_image: "\<And>x. x \<in> A \<Longrightarrow> f x \<in> B"
  proof -
    fix x assume xA: "x \<in> A"
    have xm: "f x \<in> f ` A" by (rule imageI, fact xA)
    show "f x \<in> B" by (fact xm[unfolded im])
  qed
  have new_inj: "inj_on (f(a := b)) (insert a A)"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> insert a A" and y: "y \<in> insert a A"
      and eq: "(f(a := b)) x = (f(a := b)) y"
    show "x = y"
    proof (cases "x = a")
      case True
      note xa = True
      show ?thesis
      proof (cases "y = a")
        case True
        show ?thesis unfolding xa True by (rule refl)
      next
        case False
        have ym: "y \<in> A" using y False by auto
        have fy: "f y \<in> B" by (rule old_image, fact ym)
        have same: "b = f y" using eq xa False by simp
        have bad: "b \<in> B" by (fact fy[unfolded same[symmetric]])
        from b bad show ?thesis by contradiction
      qed
    next
      case False
      note xa = False
      have xm: "x \<in> A" using x xa by auto
      show ?thesis
      proof (cases "y = a")
        case True
        have fx: "f x \<in> B" by (rule old_image, fact xm)
        have same: "f x = b" using eq xa True by simp
        have bad: "b \<in> B" by (fact fx[unfolded same])
        from b bad show ?thesis by contradiction
      next
        case False
        have ym: "y \<in> A" using y False by auto
        have same: "f x = f y" using eq xa False by simp
        show ?thesis by (rule inj_onD, fact inj, fact same, fact xm, fact ym)
      qed
    qed
  qed
  show ?thesis unfolding bij_betw_def
    by (rule conjI, fact new_inj, simp only: image_insert fun_upd_same old im)
qed

lemma ri_res_update_decls:
  assumes bij: "bij_betw f (dom C) (dom E)"
    and decl: "\<forall>x\<in>dom C. E (f x) = C x"
    and a: "a \<notin> dom C" and b: "b \<notin> dom E"
  shows "\<forall>x\<in>dom (C(a := Some K)). (E(b := Some K)) ((f(a := b)) x) = (C(a := Some K)) x"
  unfolding ri_scope_dom_update
proof (rule ballI)
  fix x assume x: "x \<in> insert a (dom C)"
  show "(E(b := Some K)) ((f(a := b)) x) = (C(a := Some K)) x"
  proof (cases "x = a")
    case True
    show ?thesis unfolding True by (simp only: fun_upd_same)
  next
    case False
    have xd: "x \<in> dom C" using x False by auto
    have im: "f ` dom C = dom E" by (fact bij[unfolded bij_betw_def, THEN conjunct2])
    have fx_image: "f x \<in> f ` dom C" by (rule imageI, fact xd)
    have fx: "f x \<in> dom E" by (fact fx_image[unfolded im])
    have ne: "f x \<noteq> b" using fx b by auto
    have row: "E (f x) = C x" by (rule bspec, fact decl, fact xd)
    show ?thesis using False ne row by simp
  qed
qed

lemma ri_world_iso_public_update:
  assumes iso: "ri_world_iso G H J L f g" and a: "a \<notin> dom G" and b: "b \<notin> dom J"
  shows "ri_world_iso (G(a := Some K)) H (J(b := Some K)) L (f(a := b)) g"
  unfolding ri_world_iso_def
proof (intro conjI)
  show "bij_betw (f(a := b)) (dom (G(a := Some K))) (dom (J(b := Some K)))"
    unfolding ri_scope_dom_update by (rule ri_res_update_bij, rule ri_world_iso_parts(1), fact iso, fact a, fact b)
  show "bij_betw g (dom H) (dom L)" by (rule ri_world_iso_parts(2), fact iso)
  show "\<forall>x\<in>dom (G(a := Some K)). (J(b := Some K)) ((f(a := b)) x) = (G(a := Some K)) x"
    by (rule ri_res_update_decls, rule ri_world_iso_parts(1), fact iso, rule ri_world_iso_parts(3), fact iso, fact a, fact b)
  show "\<forall>x\<in>dom H. L (g x) = H x" by (rule ri_world_iso_parts(4), fact iso)
qed

lemma ri_world_iso_handle_update:
  assumes iso: "ri_world_iso G H J L f g" and a: "a \<notin> dom H" and b: "b \<notin> dom L"
  shows "ri_world_iso G (H(a := Some K)) J (L(b := Some K)) f (g(a := b))"
  unfolding ri_world_iso_def
proof (intro conjI)
  show "bij_betw f (dom G) (dom J)" by (rule ri_world_iso_parts(1), fact iso)
  show "bij_betw (g(a := b)) (dom (H(a := Some K))) (dom (L(b := Some K)))"
    unfolding ri_scope_dom_update by (rule ri_res_update_bij, rule ri_world_iso_parts(2), fact iso, fact a, fact b)
  show "\<forall>x\<in>dom G. J (f x) = G x" by (rule ri_world_iso_parts(3), fact iso)
  show "\<forall>x\<in>dom (H(a := Some K)). (L(b := Some K)) ((g(a := b)) x) = (H(a := Some K)) x"
    by (rule ri_res_update_decls, rule ri_world_iso_parts(2), fact iso, rule ri_world_iso_parts(4), fact iso, fact a, fact b)
qed

lemma ri_res_update_square:
  assumes im: "f ` A = B" and aa: "a \<notin> A" and aa': "a' \<notin> A"
    and bb: "b \<notin> B" and bb': "b' \<notin> B" and xx: "x \<in> insert a' A"
  shows "(ri_single_move b b' \<circ> ((f(a := b)) \<circ> ri_single_move a' a)) x = (f(a' := b')) x"
proof (cases "x = a'")
  case True
  show ?thesis unfolding True by (simp only: comp_apply ri_single_move_at fun_upd_same)
next
  case False
  have xA: "x \<in> A" using xx False by auto
  have ne: "x \<noteq> a" using xA aa by auto
  have fx: "f x \<in> B" using xA im by auto
  have fb: "f x \<noteq> b" using fx bb by auto
  show ?thesis using False ne fb by (simp add: ri_single_move_def)
qed

lemma ri_world_action_source:
  assumes act: "ri_world_action G H T J L f g X Y"
  shows "X \<in> ri_config_carrier G H T"
proof -
  have rev_act: "ri_world_action J L T G H (inv_into (dom G) f) (inv_into (dom H) g) Y X"
    by (rule ri_world_action_inverse, fact act)
  show ?thesis by (rule ri_world_action_target, fact rev_act)
qed

lemma ri_config_carrier_world:
  assumes mem: "X \<in> ri_config_carrier G H T"
  shows "ri_world_wf G H T"
proof -
  from mem obtain c P where cp: "ri_config_rep G H T c P"
    unfolding ri_config_carrier_def mem_Collect_eq by (elim exE conjE)
  show ?thesis by (rule ri_config_rep_world, fact cp)
qed


lemma ri_res_update_inverse_on:
  assumes bij: "bij_betw f A B" and a: "a \<notin> A" and b: "b \<notin> B"
    and x: "x \<in> insert b B"
  shows "inv_into (insert a A) (f(a := b)) x = ((inv_into A f)(b := a)) x"
proof -
  have new_bij: "bij_betw (f(a := b)) (insert a A) (insert b B)"
    by (rule ri_res_update_bij, fact bij, fact a, fact b)
  have new_inj: "inj_on (f(a := b)) (insert a A)" by (fact new_bij[unfolded bij_betw_def, THEN conjunct1])
  show ?thesis
  proof (cases "x = b")
    case True
    have at: "inv_into (insert a A) (f(a := b)) ((f(a := b)) a) = a"
      by (rule inv_into_f_f, fact new_inj, rule insertI1)
    show ?thesis unfolding True fun_upd_same by (fact at[unfolded fun_upd_same])
  next
    case False
    have xb: "x \<in> B" using x False by auto
    have im: "f ` A = B" by (fact bij[unfolded bij_betw_def, THEN conjunct2])
    have inj: "inj_on f A" by (fact bij[unfolded bij_betw_def, THEN conjunct1])
    have xim: "x \<in> f ` A" by (fact xb[unfolded im[symmetric]])
    from xim obtain y where y: "y \<in> A" and xy: "x = f y" by (elim imageE)
    have ya: "y \<noteq> a" using y a by auto
    have upd: "(f(a := b)) y = f y" using ya by simp
    have at: "inv_into (insert a A) (f(a := b)) ((f(a := b)) y) = y"
      by (rule inv_into_f_f, fact new_inj, rule insertI2, fact y)
    have lhs: "inv_into (insert a A) (f(a := b)) x = y"
      unfolding xy by (fact at[unfolded upd])
    have rhs0: "inv_into A f (f y) = y" by (rule inv_into_f_f, fact inj, fact y)
    have rhs_base: "inv_into A f x = y" unfolding xy by (fact rhs0)
    have rhs: "((inv_into A f)(b := a)) x = y" using False rhs_base by simp
    show ?thesis by (rule trans, fact lhs, fact rhs[symmetric])
  qed
qed

end
