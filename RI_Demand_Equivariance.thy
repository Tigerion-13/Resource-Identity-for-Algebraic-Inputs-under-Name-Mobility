theory RI_Demand_Equivariance
  imports RI_Demand_Composition RI_Reduction_Equivariance
begin

text \<open>Explicit simultaneous transport of indices and subjects. In
contrast to the pure-context action, the range of a demand contains
names, and must therefore be transported as well.\<close>

lemma ri_boundary_perm_eq:
  "(p \<bullet> a = p \<bullet> b) \<longleftrightarrow> (a = b)"
  for a b :: "'a::pt"
proof (rule iffI)
  assume eq: "p \<bullet> a = p \<bullet> b"
  have "(-p) \<bullet> (p \<bullet> a) = (-p) \<bullet> (p \<bullet> b)" by (simp only: eq)
  then show "a = b" by (simp only: permute_minus_cancel)
next
  assume eq: "a = b"
  show "p \<bullet> a = p \<bullet> b" by (simp only: eq)
qed

lemma ri_boundary_perm_ext:
  fixes f g :: "'a::pt \<Rightarrow> 'b"
  assumes at: "\<And>x. f (p \<bullet> x) = g (p \<bullet> x)"
  shows "f = g"
proof (rule ext)
  fix y :: 'a
  have eq: "f (p \<bullet> ((-p) \<bullet> y)) = g (p \<bullet> ((-p) \<bullet> y))" by (rule at)
  show "f y = g y" using eq by simp
qed

lemma ri_boundary_perm_mem [simp]:
  "(p \<bullet> x \<in> (\<lambda>a. p \<bullet> a) ` S) \<longleftrightarrow> x \<in> S"
  for x :: "'a::pt"
  by (auto simp: ri_boundary_perm_eq)

lemma ri_boundary_perm_disjoint:
  "((\<lambda>x::'a::pt. p \<bullet> x) ` A) \<inter> ((\<lambda>x. p \<bullet> x) ` B) = {} \<longleftrightarrow> A \<inter> B = {}"
  by (auto simp: ri_boundary_perm_eq)

lemma ri_boundary_perm_diff:
  "(\<lambda>x::'a::pt. p \<bullet> x) ` (A - B) = ((\<lambda>x. p \<bullet> x) ` A) - ((\<lambda>x. p \<bullet> x) ` B)"
  by (auto simp: ri_boundary_perm_eq)

lemma ri_boundary_perm_proper:
  assumes sub: "A \<subset> B"
  shows "(\<lambda>x::'a::pt. p \<bullet> x) ` A \<subset> (\<lambda>x. p \<bullet> x) ` B"
proof -
  have incl: "(\<lambda>x::'a. p \<bullet> x) ` A \<subseteq> (\<lambda>x. p \<bullet> x) ` B" using sub by blast
  obtain x where x: "x \<in> B" "x \<notin> A" using sub by blast
  have mem: "p \<bullet> x \<in> (\<lambda>x. p \<bullet> x) ` B" by (rule imageI, rule x(1))
  have no: "p \<bullet> x \<notin> (\<lambda>x. p \<bullet> x) ` A" using x(2) by simp
  show ?thesis using incl mem no by blast
qed

lemma ri_boundary_perm_distinct:
  assumes d: "distinct xs"
  shows "distinct (map (\<lambda>x::'a::pt. p \<bullet> x) xs)"
  using d by (induction xs) (auto simp: ri_boundary_perm_eq)

definition ri_demand_move :: "perm \<Rightarrow> ri_demand \<Rightarrow> ri_demand" where
  "ri_demand_move p d = (\<lambda>z. map_option (\<lambda>a. p \<bullet> a) (d ((-p) \<bullet> z)))"

lemma ri_demand_move_at [simp]:
  "ri_demand_move p d (p \<bullet> z) = map_option (\<lambda>a. p \<bullet> a) (d z)"
  unfolding ri_demand_move_def by (simp only: permute_minus_cancel)

lemma ri_demand_move_zero [simp]: "ri_demand_move 0 d = d"
  proof (rule ext)
  fix z :: ri_vvar
  show "ri_demand_move 0 d z = d z"
    unfolding ri_demand_move_def by (cases "d z") (simp_all add: permute_zero)
qed

lemma ri_demand_move_plus:
  "ri_demand_move p (ri_demand_move q d) = ri_demand_move (p + q) d"
proof (rule ri_boundary_perm_ext[where p="p + q"])
  fix z :: ri_vvar
  have coord: "(p + q) \<bullet> z = p \<bullet> (q \<bullet> z)"
    unfolding permute_plus by (rule refl)
  have outer: "ri_demand_move p (ri_demand_move q d) (p \<bullet> (q \<bullet> z)) =
    map_option (\<lambda>a. p \<bullet> a) (ri_demand_move q d (q \<bullet> z))"
    by (rule ri_demand_move_at)
  have inner: "ri_demand_move q d (q \<bullet> z) = map_option (\<lambda>a. q \<bullet> a) (d z)"
    by (rule ri_demand_move_at)
  have rhs: "ri_demand_move (p + q) d ((p + q) \<bullet> z) = map_option (\<lambda>a. (p + q) \<bullet> a) (d z)"
    by (rule ri_demand_move_at)
  have maps: "map_option (\<lambda>a. p \<bullet> a) (map_option (\<lambda>a. q \<bullet> a) (d z)) =
      map_option (\<lambda>a. (p + q) \<bullet> a) (d z)"
    by (cases "d z") (simp_all add: permute_plus)
  have lhs: "ri_demand_move p (ri_demand_move q d) ((p + q) \<bullet> z) =
          ri_demand_move p (ri_demand_move q d) (p \<bullet> (q \<bullet> z))"
    by (subst coord, rule refl)
  have inner_map: "map_option (\<lambda>a. p \<bullet> a) (ri_demand_move q d (q \<bullet> z)) =
      map_option (\<lambda>a. p \<bullet> a) (map_option (\<lambda>a. q \<bullet> a) (d z))"
    by (subst inner, rule refl)
  show "ri_demand_move p (ri_demand_move q d) ((p + q) \<bullet> z) = ri_demand_move (p + q) d ((p + q) \<bullet> z)"
    by (rule trans, rule lhs, rule trans, rule outer, rule trans, rule inner_map,
        rule trans, rule maps, rule sym, rule rhs)
qed

lemma ri_demand_move_inverse:
  "ri_demand_move (-p) (ri_demand_move p d) = d"
  by (simp add: ri_demand_move_plus)

lemma ri_demand_move_dom:
  "dom (ri_demand_move p d) = (\<lambda>x. p \<bullet> x) ` dom d"
proof (rule set_eqI)
  fix y :: ri_vvar
  let ?z = "(-p) \<bullet> y"
  have coord: "p \<bullet> ?z = y" by simp
  have mv: "ri_demand_move p d y = map_option (\<lambda>a. p \<bullet> a) (d ?z)"
    unfolding ri_demand_move_def by (rule refl)
  have lhs: "(y \<in> dom (ri_demand_move p d)) = (?z \<in> dom d)"
    by (cases "d ?z") (simp_all add: dom_def mv)
  have rhs0: "(p \<bullet> ?z \<in> (\<lambda>x. p \<bullet> x) ` dom d) = (?z \<in> dom d)"
    by (rule ri_boundary_perm_mem)
  have rhs: "(y \<in> (\<lambda>x. p \<bullet> x) ` dom d) = (?z \<in> dom d)"
    by (fact rhs0[unfolded coord])
  show "(y \<in> dom (ri_demand_move p d)) = (y \<in> (\<lambda>x. p \<bullet> x) ` dom d)"
    by (rule trans, rule lhs, rule sym, rule rhs)
qed

lemma ri_demand_move_subjects:
  "ri_demand_subjects (ri_demand_move p d) = (\<lambda>a. p \<bullet> a) ` ri_demand_subjects d"
proof (rule set_eqI)
  fix b
  show "(b \<in> ri_demand_subjects (ri_demand_move p d)) = (b \<in> (\<lambda>a. p \<bullet> a) ` ri_demand_subjects d)"
  proof
    assume h: "b \<in> ri_demand_subjects (ri_demand_move p d)"
    obtain y where at: "ri_demand_move p d y = Some b" using h unfolding ri_demand_subjects_def by blast
    let ?z = "(-p) \<bullet> y"
    have y: "y = p \<bullet> ?z" by simp
    have at': "map_option (\<lambda>a. p \<bullet> a) (d ?z) = Some b" proof -
      have at0: "ri_demand_move p d (p \<bullet> ?z) = Some b" proof (rule trans)
        show "ri_demand_move p d (p \<bullet> ?z) = ri_demand_move p d y" by (rule arg_cong, rule y[symmetric])
        show "ri_demand_move p d y = Some b" by (rule at)
      qed
      show ?thesis by (fact at0[unfolded ri_demand_move_at])
    qed
    obtain a where a: "d ?z = Some a" and b: "b = p \<bullet> a" using at' by (cases "d ?z") auto
    have mem: "a \<in> ri_demand_subjects d" unfolding ri_demand_subjects_def using a by blast
    show "b \<in> (\<lambda>a. p \<bullet> a) ` ri_demand_subjects d" unfolding b by (rule imageI, rule mem)
  next
    assume h: "b \<in> (\<lambda>a. p \<bullet> a) ` ri_demand_subjects d"
    obtain a where a: "a \<in> ri_demand_subjects d" and b: "b = p \<bullet> a" using h by (elim imageE) auto
    obtain z where at: "d z = Some a" using a unfolding ri_demand_subjects_def by blast
    have sel: "ri_demand_move p d (p \<bullet> z) = Some b" unfolding b ri_demand_move_at at by simp
    show "b \<in> ri_demand_subjects (ri_demand_move p d)" unfolding ri_demand_subjects_def using sel by blast
  qed
qed

lemma ri_demand_move_restrict:
  "ri_demand_move p (ri_demand_restrict d J) = ri_demand_restrict (ri_demand_move p d) ((\<lambda>x. p \<bullet> x) ` J)"
proof (rule ri_boundary_perm_ext[where p=p])
  fix z
  show "ri_demand_move p (ri_demand_restrict d J) (p \<bullet> z) =
    ri_demand_restrict (ri_demand_move p d) ((\<lambda>x. p \<bullet> x) ` J) (p \<bullet> z)"
    unfolding ri_demand_move_at ri_demand_restrict_def by (cases "z \<in> J") simp_all
qed

lemma ri_demand_move_remainder:
  "ri_demand_move p (ri_demand_restrict d (dom d - J)) =
   ri_demand_restrict (ri_demand_move p d) (dom (ri_demand_move p d) - (\<lambda>x. p \<bullet> x) ` J)"
  by (simp only: ri_demand_move_restrict ri_boundary_perm_diff ri_demand_move_dom)

lemma ri_demand_target_move:
  fixes G :: "'d ri_nctx" and T :: "'d ri_vctx"
  shows "ri_demand_target (p \<bullet> G) (p \<bullet> T) (ri_demand_move p d) = p \<bullet> ri_demand_target G T d"
proof (rule ri_boundary_perm_ext[where p=p])
  fix z :: ri_vvar
  have rhs: "(p \<bullet> ri_demand_target G T d) (p \<bullet> z) = ri_demand_target G T d z"
    by (rule ri_ctx_perm_at)
  have old: "(p \<bullet> T) (p \<bullet> z) = T z" by (rule ri_ctx_perm_at)
  have mv: "ri_demand_move p d (p \<bullet> z) = map_option (\<lambda>a. p \<bullet> a) (d z)"
    by (rule ri_demand_move_at)
  have point: "ri_demand_target (p \<bullet> G) (p \<bullet> T) (ri_demand_move p d) (p \<bullet> z) = ri_demand_target G T d z"
  proof (cases "d z")
    case None
    have mn: "ri_demand_move p d (p \<bullet> z) = None" using mv unfolding None by simp
    show ?thesis unfolding ri_demand_target_def mn None old by simp
  next
    case (Some a)
    have ms: "ri_demand_move p d (p \<bullet> z) = Some (p \<bullet> a)" using mv unfolding Some by simp
    have dim: "ri_value_dim_at (p \<bullet> G) (p \<bullet> a) = ri_value_dim_at G a"
      unfolding ri_value_dim_at_def ri_ctx_perm_at by (rule refl)
    show ?thesis
      by (simp only: ri_demand_target_def ms Some option.case dim)
  qed
  show "ri_demand_target (p \<bullet> G) (p \<bullet> T) (ri_demand_move p d) (p \<bullet> z) =
    (p \<bullet> ri_demand_target G T d) (p \<bullet> z)"
    by (rule trans, rule point, rule sym, rule rhs)
qed

lemma ri_demand_ok_move:
  assumes ok: "ri_demand_ok G T d"
  shows "ri_demand_ok (p \<bullet> G) (p \<bullet> T) (ri_demand_move p d)"
proof -
  have f: "finite (dom d)" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct1])
  have dis: "dom d \<inter> dom T = {}" by (rule ok[unfolded ri_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have fin: "finite (dom (ri_demand_move p d))" unfolding ri_demand_move_dom by (rule finite_imageI, rule f)
  have dis': "dom (ri_demand_move p d) \<inter> dom (p \<bullet> T) = {}"
    unfolding ri_demand_move_dom ri_ctx_perm_dom by (rule ri_boundary_perm_disjoint[THEN iffD2], rule dis)
  have decl: "\<forall>y b. ri_demand_move p d y = Some b \<longrightarrow> (\<exists>D. (p \<bullet> G) b = Some (RIValueKind D))"
  proof (intro allI impI)
    fix y b assume at: "ri_demand_move p d y = Some b"
    let ?z = "(-p) \<bullet> y"
    have y: "p \<bullet> ?z = y" by simp
    have at': "ri_demand_move p d (p \<bullet> ?z) = Some b" proof (rule trans)
      show "ri_demand_move p d (p \<bullet> ?z) = ri_demand_move p d y" by (rule arg_cong, rule y)
      show "ri_demand_move p d y = Some b" by (rule at)
    qed
    obtain a where a: "d ?z = Some a" and b: "b = p \<bullet> a" using at' unfolding ri_demand_move_at by (cases "d ?z") auto
    obtain D where dec: "G a = Some (RIValueKind D)" using ok a unfolding ri_demand_ok_def by blast
    show "\<exists>D. (p \<bullet> G) b = Some (RIValueKind D)" unfolding b by (rule exI[where x=D], rule ri_ctx_decl_perm, rule dec)
  qed
  show ?thesis unfolding ri_demand_ok_def by (rule conjI, rule fin, rule conjI, rule dis', rule decl)
qed

lemma ri_demand_assignment_move:
  assumes pay: "ri_demand_assignment G T d u" and ft: "finite (dom T)"
  shows "ri_demand_assignment (p \<bullet> G) (p \<bullet> T) (ri_demand_move p d) (ri_bimap p p u)"
proof (unfold ri_demand_assignment_def, intro allI impI)
  fix y b assume at: "ri_demand_move p d y = Some b"
  let ?z = "(-p) \<bullet> y"
  have y: "p \<bullet> ?z = y" by simp
  have at': "ri_demand_move p d (p \<bullet> ?z) = Some b" proof (rule trans)
      show "ri_demand_move p d (p \<bullet> ?z) = ri_demand_move p d y" by (rule arg_cong, rule y)
      show "ri_demand_move p d y = Some b" by (rule at)
    qed
  obtain a where a: "d ?z = Some a" and b: "b = p \<bullet> a" using at' unfolding ri_demand_move_at by (cases "d ?z") auto
  obtain D where dec: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T (u ?z) D" using pay a unfolding ri_demand_assignment_def by blast
  have dec': "(p \<bullet> G) b = Some (RIValueKind D)" unfolding b by (rule ri_ctx_decl_perm, rule dec)
  have adm': "ri_value_adm (p \<bullet> T) (p \<bullet> u ?z) D" by (rule ri_value_adm_perm_forward, rule ft, rule adm)
  have u_eq: "ri_bimap p p u y = p \<bullet> u ?z" unfolding ri_bimap_def by (rule refl)
  show "\<exists>D. (p \<bullet> G) b = Some (RIValueKind D) \<and> ri_value_adm (p \<bullet> T) (ri_bimap p p u y) D"
    by (rule exI[where x=D], rule conjI, rule dec', subst u_eq, rule adm')
qed

lemma ri_demand_subst_move:
  "ri_bimap p p (ri_demand_subst J u) = ri_demand_subst ((\<lambda>x. p \<bullet> x) ` J) (ri_bimap p p u)"
proof (rule ri_boundary_perm_ext[where p=p])
  fix z
  show "ri_bimap p p (ri_demand_subst J u) (p \<bullet> z) =
    ri_demand_subst ((\<lambda>x. p \<bullet> x) ` J) (ri_bimap p p u) (p \<bullet> z)"
    by (cases "z \<in> J") (simp_all add: ri_demand_subst_def)
qed

lemma ri_demand_providers_move:
  assumes sub: "set zs \<subseteq> dom d"
  shows "ri_demand_providers (ri_demand_move p d) (ri_bimap p p u) (map (\<lambda>x. p \<bullet> x) zs) =
    p \<bullet> (ri_demand_providers d u zs :: 'd::fs ri_proc)"
  using sub unfolding ri_demand_providers_def
proof (induction zs)
  case Nil show ?case by (simp add: ri_test_list.simps ri_proc.perm_simps)
next
  case (Cons z zs)
  have mem: "z \<in> dom d" using Cons.prems by simp
  obtain a where at: "d z = Some a" using mem unfolding dom_def by blast
  have sel: "ri_demand_move p d (p \<bullet> z) = Some (p \<bullet> a)" unfolding ri_demand_move_at at by simp
  have sub: "set zs \<subseteq> dom d" using Cons.prems by simp
  have tail: "ri_test_list (\<lambda>x. RIPVOut (the (ri_demand_move p d x)) (ri_bimap p p u x)) (map (\<lambda>x. p \<bullet> x) zs) =
    p \<bullet> (ri_test_list (\<lambda>x. RIPVOut (the (d x)) (u x)) zs :: 'd ri_proc)" by (rule Cons.IH, rule sub)
  have ml: "map (\<lambda>x. p \<bullet> x) (z # zs) = (p \<bullet> z) # map (\<lambda>x. p \<bullet> x) zs" by simp
  show ?case unfolding ml ri_test_list.simps ri_proc.perm_simps
    by (simp add: at sel ri_bimap_at tail)
qed

end
