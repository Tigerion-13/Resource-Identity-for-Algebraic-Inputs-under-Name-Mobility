theory RI_Process_Residual_Alpha
  imports RI_LTS_Introduction
begin

section \<open>Demand Composition\<close>

(* Source theory: RI_Demand_Composition (v1.1.0). Original body follows. *)

text \<open>Repeated discharge at the same original environment. Payloads
are admissible before any action binder is introduced. Thus discharge of
another index cannot capture or alter a payload already supplied.\<close>

lemma ri_demand_restrict_twice:
  "ri_demand_restrict (ri_demand_restrict d J) E = ri_demand_restrict d (J \<inter> E)"
  unfolding ri_demand_restrict_def by (rule ext) auto

lemma ri_demand_restrict_all:
  "ri_demand_restrict d (dom d) = d"
proof (rule ext)
  fix z
  show "ri_demand_restrict d (dom d) z = d z"
    unfolding ri_demand_restrict_def dom_def by (cases "d z") auto
qed

lemma ri_demand_target_empty [simp]:
  "ri_demand_target G T (ri_demand_restrict d {}) = T"
  unfolding ri_demand_target_def ri_demand_restrict_def by (rule ext) simp

lemma ri_demand_restrict_remainder:
  assumes sub: "J \<subseteq> dom d"
  shows "dom (ri_demand_restrict d (dom d - J)) = dom d - J"
  unfolding ri_demand_restrict_dom by blast

lemma ri_demand_remainder_twice:
  "ri_demand_restrict (ri_demand_restrict d (dom d - J))
     (dom (ri_demand_restrict d (dom d - J)) - E) =
   ri_demand_restrict d (dom d - (J \<union> E))"
proof -
  have dom_eq: "dom (ri_demand_restrict d (dom d - J)) = dom d - J"
    unfolding ri_demand_restrict_dom by blast
  have meet: "(dom d - J) \<inter> ((dom d - J) - E) = dom d - (J \<union> E)"
    by blast
  show ?thesis by (subst dom_eq, subst ri_demand_restrict_twice, subst meet, rule refl)
qed

lemma ri_demand_payload_untouched:
  assumes ok: "ri_demand_ok G T d" and sub: "E \<subseteq> dom d"
    and adm: "ri_value_adm T v D"
  shows "ri_subst_expr (ri_demand_subst E u) id v = v"
proof -
  have dis: "dom d \<inter> dom T = {}"
    by (rule ok[unfolded ri_demand_ok_def, THEN conjunct2, THEN conjunct1])
  have vars: "ri_expr_vars v \<subseteq> dom T" by (rule ri_value_vars_declared, rule adm)
  have eq: "ri_subst_expr (ri_demand_subst E u) id v = ri_subst_expr RI_X id v"
  proof (rule ri_subst_expr_agree)
    fix x assume x: "x \<in> ri_expr_vars v"
    have no: "x \<notin> E" using x vars sub dis by blast
    show "ri_demand_subst E u x = RI_X x" unfolding ri_demand_subst_def by (simp only: no if_False)
  qed
  show ?thesis by (rule trans, rule eq, rule ri_value_subst_identity)
qed

lemma ri_demand_subst_comp:
  assumes ok: "ri_demand_ok G T d" and j: "J \<subseteq> dom d" and e: "E \<subseteq> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d J) u"
  shows "ri_vmap_comp (ri_demand_subst E u) (ri_demand_subst J u) = ri_demand_subst (J \<union> E) u"
proof (rule ext)
  fix x
  show "ri_vmap_comp (ri_demand_subst E u) (ri_demand_subst J u) x = ri_demand_subst (J \<union> E) u x"
  proof (cases "x \<in> J")
    case True
    have mem: "x \<in> dom d" by (rule subsetD, rule j, rule True)
    obtain a where at: "d x = Some a" using mem unfolding dom_def by blast
    have sel: "ri_demand_restrict d J x = Some a" by (rule trans, rule ri_demand_restrict_at, rule True, rule at)
    obtain D where adm: "ri_value_adm T (u x) D"
      using pay sel unfolding ri_demand_assignment_def by blast
    have eq: "ri_subst_expr (ri_demand_subst E u) id (u x) = u x"
      by (rule ri_demand_payload_untouched, rule ok, rule e, rule adm)
    have left: "ri_demand_subst J u x = u x" unfolding ri_demand_subst_def by (simp only: True if_True)
    have right: "ri_demand_subst (J \<union> E) u x = u x" unfolding ri_demand_subst_def using True by simp
    show ?thesis unfolding ri_vmap_comp_def left right by (rule eq)
  next
    case False
    show ?thesis unfolding ri_vmap_comp_def ri_demand_subst_def using False by (cases "x \<in> E") simp_all
  qed
qed

lemma ri_demand_fill_graph_comp:
  assumes ok: "ri_demand_ok G T d" and j: "J \<subseteq> dom d" and e: "E \<subseteq> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d J) u"
    and first: "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - J))) id (ri_demand_subst J u) P Q"
    and second: "ri_proc_subst G (ri_demand_target G T (ri_demand_restrict d (dom d - J))) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - (J \<union> E)))) id (ri_demand_subst E u) Q R"
  shows "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - (J \<union> E)))) id (ri_demand_subst (J \<union> E) u) P R"
proof -
  have comp: "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - (J \<union> E)))) (id \<circ> id)
       (ri_vmap_comp (ri_demand_subst E u) (ri_demand_subst J u)) P R"
    by (rule ri_proc_subst_comp, rule first, rule second)
  have eq: "ri_vmap_comp (ri_demand_subst E u) (ri_demand_subst J u) = ri_demand_subst (J \<union> E) u"
    by (rule ri_demand_subst_comp, rule ok, rule j, rule e, rule pay)
  show ?thesis by (fact comp[unfolded id_comp eq])
qed

text \<open>The second graph can be the actual graph from a second
V-Fill, whose context is indexed by the current remainder. No new
substitution witness is chosen.\<close>
lemma ri_demand_fill_nested_graph:
  assumes ok: "ri_demand_ok G T d" and j: "J \<subseteq> dom d"
    and e: "E \<subseteq> dom (ri_demand_restrict d (dom d - J))"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d J) u"
    and first: "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - J))) id (ri_demand_subst J u) P Q"
    and second: "ri_proc_subst G (ri_demand_target G T (ri_demand_restrict d (dom d - J))) G
       (ri_demand_target G T (ri_demand_restrict (ri_demand_restrict d (dom d - J))
          (dom (ri_demand_restrict d (dom d - J)) - E))) id (ri_demand_subst E u) Q R"
  shows "ri_proc_subst G (ri_demand_target G T d) G
       (ri_demand_target G T (ri_demand_restrict d (dom d - (J \<union> E)))) id (ri_demand_subst (J \<union> E) u) P R"
proof -
  have es: "E \<subseteq> dom d" using e unfolding ri_demand_restrict_dom by blast
  have eq: "ri_demand_restrict (ri_demand_restrict d (dom d - J))
          (dom (ri_demand_restrict d (dom d - J)) - E) = ri_demand_restrict d (dom d - (J \<union> E))"
    by (rule ri_demand_remainder_twice)
  show ?thesis by (rule ri_demand_fill_graph_comp, rule ok, rule j, rule es, rule pay, rule first, rule second[unfolded eq])
qed


section \<open>Demand Equivariance\<close>

(* Source theory: RI_Demand_Equivariance (v1.1.0). Original body follows. *)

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


section \<open>Canonical Demand Equivariance\<close>

(* Source theory: RI_Canonical_Demand_Equivariance (v1.1.0). Original body follows. *)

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


section \<open>Action Equivariance\<close>

(* Source theory: RI_Action_Equivariance (v1.1.0). Original body follows. *)

fun ri_action_move :: "perm \<Rightarrow> 'd ri_action \<Rightarrow> 'd ri_action" where
  "ri_action_move p RITau = RITau"
| "ri_action_move p (RIANIn a n K) = RIANIn (p \<bullet> a) (p \<bullet> n) K"
| "ri_action_move p (RIADemand d) = RIADemand (ri_demand_move p d)"
| "ri_action_move p (RIAVOut a v) = RIAVOut (p \<bullet> a) (p \<bullet> v)"
| "ri_action_move p (RIANOut a b) = RIANOut (p \<bullet> a) (p \<bullet> b)"
| "ri_action_move p (RIABOut a b K) = RIABOut (p \<bullet> a) (p \<bullet> b) K"

lemma ri_action_move_zero [simp]: "ri_action_move 0 l = l"
  by (cases l) (simp_all add: permute_zero)
lemma ri_action_move_plus:
  "ri_action_move p (ri_action_move q l) = ri_action_move (p + q) l"
  by (cases l) (simp_all add: permute_plus ri_demand_move_plus)
lemma ri_action_move_inverse:
  "ri_action_move (-p) (ri_action_move p l) = l"
  by (cases l) (simp_all add: ri_demand_move_inverse permute_minus_cancel)

lemma ri_action_names_move:
  "ri_action_names (ri_action_move p l) = (\<lambda>a. p \<bullet> a) ` ri_action_names l"
  by (cases l) (simp_all add: ri_demand_move_subjects image_insert image_empty)
lemma ri_action_bn_move:
  "ri_action_bn (ri_action_move p l) = (\<lambda>a. p \<bullet> a) ` ri_action_bn l"
  by (cases l) (simp_all add: image_insert image_empty)
lemma ri_action_bv_move:
  "ri_action_bv (ri_action_move p l) = (\<lambda>x. p \<bullet> x) ` ri_action_bv l"
  by (cases l) (simp_all add: ri_demand_move_dom image_empty)

lemma ri_action_nctx_move:
  "ri_action_nctx (p \<bullet> G) (ri_action_move p l) = p \<bullet> ri_action_nctx G l"
  by (cases l) (simp_all only: ri_action_move.simps ri_action_nctx.simps ri_ctx_update_perm)
lemma ri_action_vctx_move:
  "ri_action_vctx (p \<bullet> G) (p \<bullet> T) (ri_action_move p l) = p \<bullet> ri_action_vctx G T l"
  by (cases l) (simp_all only: ri_action_move.simps ri_action_vctx.simps ri_demand_target_move)

lemma ri_action_wf_move:
  assumes w: "ri_action_wf G T l" and ft: "finite (dom T)"
  shows "ri_action_wf (p \<bullet> G) (p \<bullet> T) (ri_action_move p l)"
  using w
proof (cases l)
  case RITau show ?thesis unfolding RITau ri_action_move.simps ri_action_wf.simps by (rule TrueI)
next
  case (RIANIn a n K)
  have dec: "G a = Some RINameKind" and fr: "n \<notin> dom G"
    using w unfolding RIANIn ri_action_wf.simps by auto
  show ?thesis unfolding RIANIn ri_action_move.simps ri_action_wf.simps
    by (rule conjI, rule ri_ctx_decl_perm, rule dec, rule ri_ctx_absent_perm, rule fr)
next
  case (RIADemand d)
  have ok: "ri_demand_ok G T d" and ne: "dom d \<noteq> {}" using w unfolding RIADemand ri_action_wf.simps by auto
  have ne': "dom (ri_demand_move p d) \<noteq> {}" unfolding ri_demand_move_dom using ne by auto
  show ?thesis unfolding RIADemand ri_action_move.simps ri_action_wf.simps
    by (rule conjI, rule ri_demand_ok_move, rule ok, rule ne')
next
  case (RIAVOut a v)
  obtain D where dec: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T v D"
    using w unfolding RIAVOut ri_action_wf.simps by (elim exE conjE)
  show ?thesis unfolding RIAVOut ri_action_move.simps ri_action_wf.simps
    by (rule exI[where x=D], rule conjI, rule ri_ctx_decl_perm, rule dec,
        rule ri_value_adm_perm_forward, rule ft, rule adm)
next
  case (RIANOut a b)
  have dec: "G a = Some RINameKind" and mem: "b \<in> dom G" using w unfolding RIANOut ri_action_wf.simps by auto
  have mem': "p \<bullet> b \<in> dom (p \<bullet> G)" unfolding ri_ctx_perm_dom by (rule imageI, rule mem)
  show ?thesis unfolding RIANOut ri_action_move.simps ri_action_wf.simps
    by (rule conjI, rule ri_ctx_decl_perm, rule dec, rule mem')
next
  case (RIABOut a b K)
  have dec: "G a = Some RINameKind" and fr: "b \<notin> dom G" using w unfolding RIABOut ri_action_wf.simps by auto
  show ?thesis unfolding RIABOut ri_action_move.simps ri_action_wf.simps
    by (rule conjI, rule ri_ctx_decl_perm, rule dec, rule ri_ctx_absent_perm, rule fr)
qed

lemma ri_lts_ok_move:
  assumes ok: "ri_lts_ok G T P l Q"
  shows "ri_lts_ok (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
proof -
  have src: "ri_proc_wf G T P" by (rule ri_lts_ok_source, rule ok)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule src)
  have lab: "ri_action_wf G T l" by (rule ri_lts_ok_label, rule ok)
  have dst: "ri_proc_wf (ri_action_nctx G l) (ri_action_vctx G T l) Q" by (rule ri_lts_ok_target, rule ok)
  show ?thesis unfolding ri_lts_ok_def ri_action_nctx_move ri_action_vctx_move
    by (rule conjI, rule ri_proc_wf_perm_forward, rule src,
        rule conjI, rule ri_action_wf_move, rule lab, rule ft, rule ri_proc_wf_perm_forward, rule dst)
qed


section \<open>LTS Equivariance\<close>

(* Source theory: RI_LTS_Equivariance (v1.1.0). Original body follows. *)

text \<open>Transport the actual V-Fill substitution, selected enumeration,
provider decomposition and remainder together. The induction hypothesis
is the transported actual premise transition.\<close>
lemma ri_lts_vfill_move:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes s: "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (RIADemand (ri_demand_move p d)) (p \<bullet> P')"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and sub: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) P' R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
  shows "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> RIPPar P Q)
      (RIADemand (ri_demand_move p (ri_demand_restrict d (dom d - set js)))) (p \<bullet> RIPPar R Q')"
proof -
  let ?G = "p \<bullet> G" let ?T = "p \<bullet> T"
  let ?d = "ri_demand_move p d" let ?u = "ri_bimap p p u"
  let ?js = "map (\<lambda>x. p \<bullet> x) js"
  let ?J = "set ?js"
  let ?r = "ri_demand_restrict d (dom d - set js)"
  let ?r' = "ri_demand_restrict ?d (dom ?d - ?J)"
  have set_eq: "?J = (\<lambda>x. p \<bullet> x) ` set js" by simp
  have sel_eq: "ri_demand_move p (ri_demand_restrict d (set js)) = ri_demand_restrict ?d ?J"
    by (subst set_eq, rule ri_demand_move_restrict)
  have rem_eq: "ri_demand_move p ?r = ?r'"
    by (subst set_eq, rule ri_demand_move_remainder)
  have dist': "distinct ?js" by (rule ri_boundary_perm_distinct, rule dist)
  have ne': "?J \<noteq> {}" unfolding set_eq using ne by auto
  have proper': "?J \<subset> dom ?d" unfolding set_eq ri_demand_move_dom
    by (rule ri_boundary_perm_proper, rule proper)
  have wf: "ri_proc_wf G T (RIPPar P Q)" by (rule ri_lts_ok_source, rule form)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule wf)
  have pay0: "ri_demand_assignment ?G ?T (ri_demand_move p (ri_demand_restrict d (set js))) ?u"
    by (rule ri_demand_assignment_move, rule pay, rule ft)
  have pay': "ri_demand_assignment ?G ?T (ri_demand_restrict ?d ?J) ?u"
    by (fact pay0[unfolded sel_eq])
  have incl: "set js \<subseteq> dom (ri_demand_restrict d (set js))"
    unfolding ri_demand_restrict_dom using proper by blast
  have prov0: "ri_demand_providers (ri_demand_move p (ri_demand_restrict d (set js))) ?u ?js =
      p \<bullet> (ri_demand_providers (ri_demand_restrict d (set js)) u js :: 'd ri_proc)"
    by (rule ri_demand_providers_move, rule incl)
  have prov: "ri_demand_providers (ri_demand_restrict ?d ?J) ?u ?js =
      p \<bullet> (ri_demand_providers (ri_demand_restrict d (set js)) u js :: 'd ri_proc)"
    by (fact prov0[unfolded sel_eq])
  have sc0: "ri_sc ?G ?T (p \<bullet> Q) (p \<bullet> RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    by (rule ri_sc_perm_forward, rule sc)
  have sc': "ri_sc ?G ?T (p \<bullet> Q) (RIPPar (ri_demand_providers (ri_demand_restrict ?d ?J) ?u ?js) (p \<bullet> Q'))"
    by (subst prov, fact sc0[unfolded ri_proc.perm_simps])
  have sub0: "ri_proc_subst ?G (p \<bullet> ri_demand_target G T d) ?G (p \<bullet> ri_demand_target G T ?r)
       (ri_bimap p p id) (ri_bimap p p (ri_demand_subst (set js) u)) (p \<bullet> P') (p \<bullet> R)"
    by (rule ri_proc_subst_bimap, rule sub)
  have sub': "ri_proc_subst ?G (ri_demand_target ?G ?T ?d) ?G (ri_demand_target ?G ?T ?r')
       id (ri_demand_subst ?J ?u) (p \<bullet> P') (p \<bullet> R)"
  proof -
    have ctx_eq: "ri_demand_target ?G ?T ?r' = p \<bullet> ri_demand_target G T ?r"
      by (subst rem_eq[symmetric], rule ri_demand_target_move)
    have map_eq: "ri_bimap p p (ri_demand_subst (set js) u) = ri_demand_subst ?J ?u"
      by (subst set_eq, rule ri_demand_subst_move)
    show ?thesis
      by (subst ctx_eq, subst ri_demand_target_move,
          fact sub0[unfolded ri_bimap_diag_id map_eq])
  qed
  have form0: "ri_lts_ok ?G ?T (p \<bullet> RIPPar P Q) (ri_action_move p (RIADemand ?r)) (p \<bullet> RIPPar R Q')"
    by (rule ri_lts_ok_move, rule form)
  have form': "ri_lts_ok ?G ?T (RIPPar (p \<bullet> P) (p \<bullet> Q)) (RIADemand ?r') (RIPPar (p \<bullet> R) (p \<bullet> Q'))"
    by (fact form0[unfolded ri_proc.perm_simps ri_action_move.simps rem_eq])
  show ?thesis unfolding ri_proc.perm_simps rem_eq
    by (rule ri_lts.LVFill, rule s, rule dist', rule ne', rule proper', rule pay', rule sc', rule sub', rule form')
qed

lemma ri_lts_move_forward:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes step: "ri_lts k G T P l Q"
  shows "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
  using step
proof (induction rule: ri_lts.induct)
  case LNIn
  note form = ri_lts_ok_move[where p=p, OF LNIn.hyps(3)]
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps permute_pure
    by (rule ri_lts.LNIn, rule ri_ctx_decl_perm, rule LNIn.hyps(1),
        rule ri_ctx_absent_perm, rule LNIn.hyps(2),
        rule form[unfolded ri_proc.perm_simps ri_action_move.simps permute_pure])
next
  case (LVIn G0 e D x T0 z k0 P0 Q0)
  have wf: "ri_proc_wf G0 T0 (RIPVIn e x P0)" by (rule ri_lts_ok_source, rule LVIn.hyps(6))
  have fg: "finite (dom G0)" by (rule ri_proc_wf_finite[THEN conjunct1], rule wf)
  have deq: "ri_canonical_demand k0 (p \<bullet> e) (\<lambda>r. p \<bullet> z r) = ri_demand_move p (ri_canonical_demand k0 e z)"
    by (rule ri_canonical_demand_move, rule LVIn.hyps(3))
  have ok0: "ri_lts_ok (p \<bullet> G0) (p \<bullet> T0) (p \<bullet> RIPVIn e x P0)
       (ri_action_move p (RIADemand (ri_canonical_demand k0 e z))) (p \<bullet> Q0)"
    by (rule ri_lts_ok_move, rule LVIn.hyps(6))
  have ok: "ri_lts_ok (p \<bullet> G0) (p \<bullet> T0) (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P0))
       (RIADemand (ri_canonical_demand k0 (p \<bullet> e) (\<lambda>r. p \<bullet> z r))) (p \<bullet> Q0)"
    unfolding deq by (fact ok0[unfolded ri_proc.perm_simps ri_action_move.simps])
  have st: "ri_lts k0 (p \<bullet> G0) (p \<bullet> T0) (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P0))
       (RIADemand (ri_canonical_demand k0 (p \<bullet> e) (\<lambda>r. p \<bullet> z r))) (p \<bullet> Q0)"
    by (rule ri_lts.LVIn,
        rule ri_input_dim_perm_forward, rule fg, rule LVIn.hyps(1),
        rule ri_ctx_absent_perm, rule LVIn.hyps(2),
        rule ri_canonical_binder_move_inj, rule LVIn.hyps(3),
        rule ri_canonical_binder_move_fresh, rule LVIn.hyps(4),
        rule ri_canonical_receive_move, rule LVIn.hyps(3), rule LVIn.hyps(5), rule ok)
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps by (fact st[unfolded deq])
next
  case (LVOut G0 a D T0 v k0)
  note form = ri_lts_ok_move[where p=p, OF LVOut.hyps(3)]
  have wf: "ri_proc_wf G0 T0 (RIPVOut a v :: 'd ri_proc)" by (rule ri_lts_ok_source, rule LVOut.hyps(3))
  have ft: "finite (dom T0)" by (rule ri_proc_wf_finite[THEN conjunct2], rule wf)
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps
    by (rule ri_lts.LVOut, rule ri_ctx_decl_perm, rule LVOut.hyps(1),
        rule ri_value_adm_perm_forward, rule ft, rule LVOut.hyps(2),
        rule form[unfolded ri_proc.perm_simps ri_action_move.simps])
next
  case LNOut
  note form = ri_lts_ok_move[where p=p, OF LNOut.hyps(3)]
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps
    by (rule ri_lts.LNOut, rule ri_ctx_decl_perm, rule LNOut.hyps(1),
        rule ri_ctx_decl_perm, rule LNOut.hyps(2),
        rule form[unfolded ri_proc.perm_simps ri_action_move.simps])
next
  case LPar
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_lts_par_intro, rule LPar.IH, rule ri_proc_wf_perm_forward, rule LPar.hyps(2))
next
  case (LRes G0 T0 n k0 K P0 l0 P1)
  have no: "p \<bullet> n \<notin> ri_action_names (ri_action_move p l0)"
  proof (rule notI)
    assume mem: "p \<bullet> n \<in> ri_action_names (ri_action_move p l0)"
    have im: "p \<bullet> n \<in> (\<lambda>a. p \<bullet> a) ` ri_action_names l0"
      by (fact mem[unfolded ri_action_names_move])
    have orig: "n \<in> ri_action_names l0"
      by (rule ri_boundary_perm_mem[THEN iffD1], rule im)
    show False by (rule notE, rule LRes.hyps(5), rule orig)
  qed
  have ok: "ri_lts_ok (p \<bullet> G0) (p \<bullet> T0) (p \<bullet> RIPNew n K P0) (ri_action_move p l0) (p \<bullet> RIPNew n K P1)"
    by (rule ri_lts_ok_move, rule LRes.hyps(6))
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_lts.LRes, rule ri_ctx_perm_finite, rule LRes.hyps(1),
        rule ri_ctx_perm_finite, rule LRes.hyps(2), rule ri_ctx_absent_perm, rule LRes.hyps(3),
        rule LRes.IH[unfolded ri_ctx_update_perm], rule no, rule ok[unfolded ri_proc.perm_simps permute_pure])
next
  case (LOpen n G0 a k0 K T0 P0 P1)
  note form = ri_lts_ok_move[where p=p, OF LOpen.hyps(4)]
  have ne: "p \<bullet> a \<noteq> p \<bullet> n"
  proof (rule notI)
    assume eq: "p \<bullet> a = p \<bullet> n"
    have orig: "a = n" by (rule ri_boundary_perm_eq[THEN iffD1], rule eq)
    show False by (rule notE, rule LOpen.hyps(2), rule orig)
  qed
  show ?case unfolding ri_proc.perm_simps ri_action_move.simps permute_pure
    by (rule ri_lts.LOpen, rule ri_ctx_absent_perm, rule LOpen.hyps(1), rule ne,
        rule LOpen.IH[unfolded ri_ctx_update_perm ri_action_move.simps],
        rule form[unfolded ri_proc.perm_simps ri_action_move.simps permute_pure])
next
  case LCong
  show ?case
    by (rule ri_lts.LCong, rule ri_sc_perm_forward, rule LCong.hyps(1), rule LCong.IH,
        unfold ri_action_nctx_move ri_action_vctx_move, rule ri_sc_perm_forward, rule LCong.hyps(3),
        rule ri_lts_ok_move, rule LCong.hyps(4))
next
  case LTau
  show ?case unfolding ri_action_move.simps
    by (rule ri_red_lts_tau, rule ri_red_perm_forward, rule LTau.hyps(1))
next
  case LVFill
  show ?case unfolding ri_action_move.simps
    by (rule ri_lts_vfill_move, rule LVFill.IH[unfolded ri_action_move.simps],
        rule LVFill.hyps(2), rule LVFill.hyps(3), rule LVFill.hyps(4), rule LVFill.hyps(5),
        rule LVFill.hyps(6), rule LVFill.hyps(7), rule LVFill.hyps(8))
qed

lemma ri_lts_move_iff:
  "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q) \<longleftrightarrow> ri_lts k G T P l Q"
proof (rule iffI)
  assume st: "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
  have moved: "ri_lts k ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> P))
       (ri_action_move (-p) (ri_action_move p l)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_lts_move_forward, rule st)
  show "ri_lts k G T P l Q" by (fact moved[unfolded permute_minus_cancel ri_action_move_inverse])
next
  assume st: "ri_lts k G T P l Q"
  show "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, rule st)
qed


section \<open>Process Residual Alpha\<close>

(* Source theory: RI_Process_Residual_Alpha (v1.1.0). Original body follows. *)

text \<open>Alpha is an orbit of the joint action/derivative pair under
permutations fixing every declared source name and value variable. It is
not the quotient of the label alone. This is a process-level carrier;
semantic handle worlds and their charts are not introduced here.\<close>
definition ri_base_fixes :: "perm \<Rightarrow> 'd ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> bool" where
  "ri_base_fixes p G T \<longleftrightarrow> (\<forall>a\<in>dom G. p \<bullet> a = a) \<and> (\<forall>x\<in>dom T. p \<bullet> x = x)"

lemma ri_base_fixes_zero: "ri_base_fixes 0 G T"
  unfolding ri_base_fixes_def by (simp add: permute_zero)

lemma ri_base_fixes_plus:
  assumes p: "ri_base_fixes p G T" and q: "ri_base_fixes q G T"
  shows "ri_base_fixes (p + q) G T"
  using p q unfolding ri_base_fixes_def permute_plus by auto

lemma ri_boundary_inverse_fixed:
  fixes a :: "'a::pt"
  assumes eq: "p \<bullet> a = a"
  shows "(-p) \<bullet> a = a"
proof -
  have h: "(-p) \<bullet> (p \<bullet> a) = (-p) \<bullet> a" by (simp only: eq)
  have h': "a = (-p) \<bullet> a" by (fact h[unfolded permute_minus_cancel])
  show ?thesis by (rule sym, rule h')
qed

lemma ri_base_fixes_inverse:
  assumes p: "ri_base_fixes p G T"
  shows "ri_base_fixes (-p) G T"
  using p unfolding ri_base_fixes_def by (auto intro: ri_boundary_inverse_fixed)

lemma ri_boundary_ctx_fixed:
  fixes C :: "'a::pt \<Rightarrow> 'b::pure option"
  assumes fixed: "\<forall>a\<in>dom C. p \<bullet> a = a"
  shows "p \<bullet> C = C"
proof (rule ri_boundary_perm_ext[where p=p])
  fix a :: 'a
  have old: "(p \<bullet> C) (p \<bullet> a) = C a" by (rule ri_ctx_perm_at)
  have same: "C a = C (p \<bullet> a)"
  proof (cases "a \<in> dom C")
    case True
    have eq: "p \<bullet> a = a" by (rule bspec, rule fixed, rule True)
    show ?thesis unfolding eq by (rule refl)
  next
    case False
    have no: "p \<bullet> a \<notin> dom C"
    proof (rule notI)
      assume mem: "p \<bullet> a \<in> dom C"
      have eq: "p \<bullet> (p \<bullet> a) = p \<bullet> a" by (rule bspec, rule fixed, rule mem)
      have eq': "p \<bullet> a = a" by (rule ri_boundary_perm_eq[THEN iffD1], rule eq)
      have "a \<in> dom C" by (fact mem[unfolded eq'])
      with False show False by contradiction
    qed
    have ca: "C a = None" using False unfolding dom_def by (cases "C a") auto
    have cb: "C (p \<bullet> a) = None" using no unfolding dom_def by (cases "C (p \<bullet> a)") auto
    show ?thesis unfolding ca cb by (rule refl)
  qed
  show "(p \<bullet> C) (p \<bullet> a) = C (p \<bullet> a)" by (rule trans, rule old, rule same)
qed

lemma ri_base_contexts_fixed:
  assumes f: "ri_base_fixes p G T"
  shows "p \<bullet> G = G" and "p \<bullet> T = T"
proof -
  show "p \<bullet> G = G" by (rule ri_boundary_ctx_fixed, rule f[unfolded ri_base_fixes_def, THEN conjunct1])
  show "p \<bullet> T = T" by (rule ri_boundary_ctx_fixed, rule f[unfolded ri_base_fixes_def, THEN conjunct2])
qed

lemma ri_base_proc_fixed:
  assumes f: "ri_base_fixes p G T" and wf: "ri_proc_wf G T P"
  shows "p \<bullet> P = P"
proof -
  have id: "ri_proc_subst G T G T id RI_X P P" by (rule ri_proc_subst_identity, rule wf)
  have ag: "ri_maps_agree G T id RI_X (\<lambda>a. p \<bullet> a) (\<lambda>x. RI_X (p \<bullet> x))"
    using f unfolding ri_maps_agree_def ri_base_fixes_def by auto
  have eq: "P = p \<bullet> P" by (rule ri_proc_subst_perm_result, rule id, rule ag)
  show ?thesis by (rule sym, rule eq)
qed

definition ri_residual_alpha :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_action \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_action \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_residual_alpha G T l Q m R \<longleftrightarrow> (\<exists>p. ri_base_fixes p G T \<and> m = ri_action_move p l \<and> R = p \<bullet> Q)"

lemma ri_residual_alpha_refl: "ri_residual_alpha G T l Q l Q"
  unfolding ri_residual_alpha_def by (rule exI[where x=0]) (simp add: ri_base_fixes_zero permute_zero)

lemma ri_residual_alpha_sym:
  assumes a: "ri_residual_alpha G T l Q m R"
  shows "ri_residual_alpha G T m R l Q"
proof -
  obtain p where f: "ri_base_fixes p G T" and m: "m = ri_action_move p l" and r: "R = p \<bullet> Q"
    using a unfolding ri_residual_alpha_def by (elim exE conjE)
  have f': "ri_base_fixes (-p) G T" by (rule ri_base_fixes_inverse, rule f)
  have l: "l = ri_action_move (-p) m" unfolding m ri_action_move_inverse by (rule refl)
  have q: "Q = (-p) \<bullet> R" unfolding r permute_minus_cancel by (rule refl)
  show ?thesis unfolding ri_residual_alpha_def by (rule exI[where x="-p"], rule conjI, rule f', rule conjI, rule l, rule q)
qed

lemma ri_residual_alpha_trans:
  assumes a: "ri_residual_alpha G T l Q m R" and b: "ri_residual_alpha G T m R n S"
  shows "ri_residual_alpha G T l Q n S"
proof -
  obtain p where p: "ri_base_fixes p G T" and m: "m = ri_action_move p l" and r: "R = p \<bullet> Q"
    using a unfolding ri_residual_alpha_def by (elim exE conjE)
  obtain q where q: "ri_base_fixes q G T" and n: "n = ri_action_move q m" and s: "S = q \<bullet> R"
    using b unfolding ri_residual_alpha_def by (elim exE conjE)
  have f: "ri_base_fixes (q + p) G T" by (rule ri_base_fixes_plus, rule q, rule p)
  have n': "n = ri_action_move (q + p) l" by (fact n[unfolded m ri_action_move_plus])
  have s': "S = (q + p) \<bullet> Q" unfolding permute_plus by (fact s[unfolded r])
  show ?thesis unfolding ri_residual_alpha_def by (rule exI[where x="q + p"], rule conjI, rule f, rule conjI, rule n', rule s')
qed

lemma ri_lts_residual_alpha:
  assumes st: "ri_lts k G T P l Q" and a: "ri_residual_alpha G T l Q m R"
  shows "ri_lts k G T P m R"
proof -
  obtain p where f: "ri_base_fixes p G T" and m: "m = ri_action_move p l" and r: "R = p \<bullet> Q"
    using a unfolding ri_residual_alpha_def by (elim exE conjE)
  have wf: "ri_proc_wf G T P" by (rule ri_lts_source, rule st)
  have pg: "p \<bullet> G = G" by (rule ri_base_contexts_fixed(1), rule f)
  have pt: "p \<bullet> T = T" by (rule ri_base_contexts_fixed(2), rule f)
  have pp: "p \<bullet> P = P" by (rule ri_base_proc_fixed, rule f, rule wf)
  have moved: "ri_lts k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (ri_action_move p l) (p \<bullet> Q)"
    by (rule ri_lts_move_forward, rule st)
  show ?thesis unfolding m r by (fact moved[unfolded pg pt pp])
qed

lemma ri_lts_residual_alpha_iff:
  assumes a: "ri_residual_alpha G T l Q m R"
  shows "ri_lts k G T P l Q \<longleftrightarrow> ri_lts k G T P m R"
proof (rule iffI)
  assume st: "ri_lts k G T P l Q"
  show "ri_lts k G T P m R" by (rule ri_lts_residual_alpha, rule st, rule a)
next
  assume st: "ri_lts k G T P m R"
  show "ri_lts k G T P l Q" by (rule ri_lts_residual_alpha, rule st, rule ri_residual_alpha_sym, rule a)
qed

text \<open>Sets of joint representatives implement the quotient without
choosing canonical binders. Only classes with a typed representative
are used for a given source transition.\<close>
definition ri_residual_class where
  "ri_residual_class G T l Q = {(m,R). ri_residual_alpha G T l Q m R}"

lemma ri_residual_class_eq:
  fixes G :: "'d::fs ri_nctx" and T :: "'d ri_vctx"
  shows "ri_residual_class G T l Q = ri_residual_class G T m R \<longleftrightarrow> ri_residual_alpha G T l Q m R"
proof (rule iffI)
  assume eq: "ri_residual_class G T l Q = ri_residual_class G T m R"
  have mem: "(m,R) \<in> ri_residual_class G T m R"
    unfolding ri_residual_class_def by (simp add: ri_residual_alpha_refl)
  have mem': "(m,R) \<in> ri_residual_class G T l Q" by (subst eq, rule mem)
  show "ri_residual_alpha G T l Q m R" using mem' unfolding ri_residual_class_def by simp
next
  assume a: "ri_residual_alpha G T l Q m R"
  show "ri_residual_class G T l Q = ri_residual_class G T m R"
  proof (rule set_eqI)
    fix z :: "'d ri_action \<times> 'd ri_proc"
    obtain n :: "'d ri_action" and S :: "'d ri_proc" where z: "z = (n,S)"
      by (cases z) auto
    have eq: "ri_residual_alpha G T l Q n S \<longleftrightarrow> ri_residual_alpha G T m R n S"
    proof (rule iffI)
      assume b: "ri_residual_alpha G T l Q n S"
      show "ri_residual_alpha G T m R n S" by (rule ri_residual_alpha_trans, rule ri_residual_alpha_sym, rule a, rule b)
    next
      assume b: "ri_residual_alpha G T m R n S"
      show "ri_residual_alpha G T l Q n S" by (rule ri_residual_alpha_trans, rule a, rule b)
    qed
    show "(z \<in> ri_residual_class G T l Q) = (z \<in> ri_residual_class G T m R)"
      unfolding z ri_residual_class_def by (simp add: eq)
  qed
qed

definition ri_lts_class where
  "ri_lts_class k G T P C \<longleftrightarrow> (\<exists>l Q. ri_lts k G T P l Q \<and> C = ri_residual_class G T l Q)"

lemma ri_lts_class_rep_iff:
  "ri_lts_class k G T P (ri_residual_class G T l Q) \<longleftrightarrow> ri_lts k G T P l Q"
proof (rule iffI)
  assume st: "ri_lts_class k G T P (ri_residual_class G T l Q)"
  obtain m R where raw: "ri_lts k G T P m R" and eq: "ri_residual_class G T l Q = ri_residual_class G T m R"
    using st unfolding ri_lts_class_def by (elim exE conjE)
  have a: "ri_residual_alpha G T l Q m R" by (rule ri_residual_class_eq[THEN iffD1], rule eq)
  show "ri_lts k G T P l Q" by (rule ri_lts_residual_alpha, rule raw, rule ri_residual_alpha_sym, rule a)
next
  assume raw: "ri_lts k G T P l Q"
  show "ri_lts_class k G T P (ri_residual_class G T l Q)" unfolding ri_lts_class_def
    by (rule exI[where x=l], rule exI[where x=Q], rule conjI, rule raw, rule refl)
qed

lemma ri_residual_demand_card:
  fixes G :: "'d::fs ri_nctx" and T :: "'d ri_vctx"
  assumes a: "ri_residual_alpha G T (RIADemand d) Q (RIADemand e) R"
  shows "card (dom d) = card (dom e)"
proof -
  obtain p where fixed: "ri_base_fixes p G T" and eq: "(RIADemand e :: 'd ri_action) = ri_action_move p (RIADemand d)" and der: "R = p \<bullet> Q"
    using a unfolding ri_residual_alpha_def by (elim exE conjE)
  have de: "e = ri_demand_move p d" using eq by simp
  have inj: "inj_on (\<lambda>x::ri_vvar. p \<bullet> x) (dom d)"
    proof (rule inj_onI)
    fix a b :: ri_vvar
    assume "a \<in> dom d" "b \<in> dom d" and eq: "p \<bullet> a = p \<bullet> b"
    show "a = b" by (rule ri_boundary_perm_eq[THEN iffD1], rule eq)
  qed
  show ?thesis unfolding de ri_demand_move_dom by (rule sym, rule card_image, rule inj)
qed

end
