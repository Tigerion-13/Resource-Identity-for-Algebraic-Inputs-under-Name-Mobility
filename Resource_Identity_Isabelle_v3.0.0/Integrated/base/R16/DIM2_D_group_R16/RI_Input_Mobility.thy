theory RI_Input_Mobility
  imports RI_Input_Roles
begin

text \<open>FV157 (A.9), (A.12) and (F.3): replacement of interface
  names is allowed to be noninjective. This input-only operation has no
  binders; capture avoidance for processes is a later layer.\<close>

inductive ri_rename_rel :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> ri_input \<Rightarrow> ri_input \<Rightarrow> bool" where
  Leaf: "ri_rename_rel g (RILeaf a) (RILeaf (g a))"
| Add: "ri_rename_rel g e e' \<Longrightarrow> ri_rename_rel g f f' \<Longrightarrow>
        ri_rename_rel g (RIAdd e f) (RIAdd e' f')"
| Mul: "ri_rename_rel g e e' \<Longrightarrow> ri_rename_rel g f f' \<Longrightarrow>
        ri_rename_rel g (RIMul e f) (RIMul e' f')"
| Neg: "ri_rename_rel g e e' \<Longrightarrow> ri_rename_rel g (RINeg e) (RINeg e')"

lemma ri_rename_exists: "\<exists>e'. ri_rename_rel g e e'"
proof (nominal_induct e rule: ri_input.strong_induct)
  case (RILeaf a)
  show ?case by (rule exI, rule ri_rename_rel.Leaf)
next
  case (RIAdd e f)
  then obtain e' f' where "ri_rename_rel g e e'" "ri_rename_rel g f f'" by blast
  then show ?case by (meson ri_rename_rel.Add)
next
  case (RIMul e f)
  then obtain e' f' where "ri_rename_rel g e e'" "ri_rename_rel g f f'" by blast
  then show ?case by (meson ri_rename_rel.Mul)
next
  case (RINeg e)
  then obtain e' where "ri_rename_rel g e e'" by blast
  then show ?case by (meson ri_rename_rel.Neg)
qed

inductive_cases ri_rename_LeafE: "ri_rename_rel g (RILeaf a) v"
inductive_cases ri_rename_AddE: "ri_rename_rel g (RIAdd e f) v"
inductive_cases ri_rename_MulE: "ri_rename_rel g (RIMul e f) v"
inductive_cases ri_rename_NegE: "ri_rename_rel g (RINeg e) v"

lemma ri_rename_rel_Leaf_iff:
  "ri_rename_rel g (RILeaf a) v \<longleftrightarrow>
    v = RILeaf (g a)"
proof
  assume h: "ri_rename_rel g (RILeaf a) v"
  from h show "v = RILeaf (g a)"
    by (elim ri_rename_LeafE) blast
next
  assume eq: "v = RILeaf (g a)"
  show "ri_rename_rel g (RILeaf a) v" unfolding eq by (rule ri_rename_rel.Leaf)
qed

lemma ri_rename_rel_Add_iff:
  "ri_rename_rel g (RIAdd e f) v \<longleftrightarrow>
    (\<exists>e' f'. ri_rename_rel g e e' \<and> ri_rename_rel g f f' \<and> v = RIAdd e' f')"
proof
  assume h: "ri_rename_rel g (RIAdd e f) v"
  from h show "(\<exists>e' f'. ri_rename_rel g e e' \<and> ri_rename_rel g f f' \<and> v = RIAdd e' f')"
    by (elim ri_rename_AddE) blast
next
  assume h: "(\<exists>e' f'. ri_rename_rel g e e' \<and> ri_rename_rel g f f' \<and> v = RIAdd e' f')"
  from h obtain e' f' where left: "ri_rename_rel g e e'"
    and right: "ri_rename_rel g f f'" and eq: "v = RIAdd e' f'" by blast
  show "ri_rename_rel g (RIAdd e f) v" unfolding eq by (rule ri_rename_rel.Add[OF left right])
qed

lemma ri_rename_rel_Mul_iff:
  "ri_rename_rel g (RIMul e f) v \<longleftrightarrow>
    (\<exists>e' f'. ri_rename_rel g e e' \<and> ri_rename_rel g f f' \<and> v = RIMul e' f')"
proof
  assume h: "ri_rename_rel g (RIMul e f) v"
  from h show "(\<exists>e' f'. ri_rename_rel g e e' \<and> ri_rename_rel g f f' \<and> v = RIMul e' f')"
    by (elim ri_rename_MulE) blast
next
  assume h: "(\<exists>e' f'. ri_rename_rel g e e' \<and> ri_rename_rel g f f' \<and> v = RIMul e' f')"
  from h obtain e' f' where left: "ri_rename_rel g e e'"
    and right: "ri_rename_rel g f f'" and eq: "v = RIMul e' f'" by blast
  show "ri_rename_rel g (RIMul e f) v" unfolding eq by (rule ri_rename_rel.Mul[OF left right])
qed

lemma ri_rename_rel_Neg_iff:
  "ri_rename_rel g (RINeg e) v \<longleftrightarrow>
    (\<exists>e'. ri_rename_rel g e e' \<and> v = RINeg e')"
proof
  assume h: "ri_rename_rel g (RINeg e) v"
  from h show "(\<exists>e'. ri_rename_rel g e e' \<and> v = RINeg e')"
    by (elim ri_rename_NegE) blast
next
  assume h: "(\<exists>e'. ri_rename_rel g e e' \<and> v = RINeg e')"
  from h obtain e' where child: "ri_rename_rel g e e'"
    and eq: "v = RINeg e'" by blast
  show "ri_rename_rel g (RINeg e) v" unfolding eq by (rule ri_rename_rel.Neg[OF child])
qed

lemma ri_rename_unique:
  assumes "ri_rename_rel g e v" "ri_rename_rel g e w"
  shows "v = w"
  using assms
proof (induction arbitrary: w rule: ri_rename_rel.induct)
  case (Leaf g a)
  have eq: "w = RILeaf (g a)" using Leaf.prems
    by (rule ri_rename_rel_Leaf_iff[THEN iffD1])
  show ?case unfolding eq by (rule refl)
next
  case (Add g e ve f vf)
  from Add.prems obtain we wf where we: "ri_rename_rel g e we"
    and wf: "ri_rename_rel g f wf" and eq: "w = RIAdd we wf"
    by (elim ri_rename_AddE) blast
  have left: "ve = we" by (rule Add.IH(1)[OF we])
  have right: "vf = wf" by (rule Add.IH(2)[OF wf])
  show ?case unfolding eq left right by (rule refl)
next
  case (Mul g e ve f vf)
  from Mul.prems obtain we wf where we: "ri_rename_rel g e we"
    and wf: "ri_rename_rel g f wf" and eq: "w = RIMul we wf"
    by (elim ri_rename_MulE) blast
  have left: "ve = we" by (rule Mul.IH(1)[OF we])
  have right: "vf = wf" by (rule Mul.IH(2)[OF wf])
  show ?case unfolding eq left right by (rule refl)
next
  case (Neg g e ve)
  from Neg.prems obtain we where we: "ri_rename_rel g e we"
    and eq: "w = RINeg we" by (elim ri_rename_NegE) blast
  have child: "ve = we" by (rule Neg.IH[OF we])
  show ?case unfolding eq child by (rule refl)
qed

definition ri_rename :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> ri_input \<Rightarrow> ri_input" where
  "ri_rename g e = (THE v. ri_rename_rel g e v)"

lemma ri_rename_eq:
  assumes "ri_rename_rel g e v"
  shows "ri_rename g e = v"
  unfolding ri_rename_def
proof (rule the_equality)
  show "ri_rename_rel g e v" by (rule assms)
next
  fix w assume "ri_rename_rel g e w"
  then show "w = v" using assms by (rule ri_rename_unique)
qed

lemma ri_rename_graph: "ri_rename_rel g e (ri_rename g e)"
proof -
  obtain v where h: "ri_rename_rel g e v" using ri_rename_exists[of g e] by blast
  show ?thesis using h ri_rename_eq[OF h] by simp
qed

lemma ri_rename_Leaf [simp]: "ri_rename g (RILeaf a) = RILeaf (g a)"
  by (rule ri_rename_eq, rule ri_rename_rel.Leaf)
lemma ri_rename_Add [simp]: "ri_rename g (RIAdd e f) = RIAdd (ri_rename g e) (ri_rename g f)"
  by (rule ri_rename_eq, rule ri_rename_rel.Add; rule ri_rename_graph)
lemma ri_rename_Mul [simp]: "ri_rename g (RIMul e f) = RIMul (ri_rename g e) (ri_rename g f)"
  by (rule ri_rename_eq, rule ri_rename_rel.Mul; rule ri_rename_graph)
lemma ri_rename_Neg [simp]: "ri_rename g (RINeg e) = RINeg (ri_rename g e)"
  by (rule ri_rename_eq, rule ri_rename_rel.Neg, rule ri_rename_graph)

lemma ri_rename_id [simp]: "ri_rename id e = e"
  by (nominal_induct e rule: ri_input.strong_induct) simp_all
lemma ri_rename_comp:
  "ri_rename (h \<circ> g) e = ri_rename h (ri_rename g e)"
  by (nominal_induct e rule: ri_input.strong_induct) simp_all

lemma ri_rename_permutation:
  "ri_rename (\<lambda>a. pi \<bullet> a) e = pi \<bullet> e"
  by (nominal_induct e rule: ri_input.strong_induct) (simp_all add: ri_input.perm_simps)

definition ri_map_table :: "(ri_name \<Rightarrow> ri_name) \<Rightarrow> ri_leaf_table \<Rightarrow> ri_leaf_table" where
  "ri_map_table g tab = (\<lambda>(p,a). (p,g a)) ` tab"

lemma ri_map_table_member [simp]:
  "(p,a) \<in> ri_map_table g tab \<longleftrightarrow> (\<exists>b. (p,b) \<in> tab \<and> a = g b)"
  unfolding ri_map_table_def by auto

lemma ri_map_table_prefix:
  "ri_map_table g (ri_prefix b tab) = ri_prefix b (ri_map_table g tab)"
proof (rule set_eqI)
  fix x :: "ri_role \<times> ri_name"
  obtain p a where "x = (p,a)" by (cases x) auto
  then show "(x \<in> ri_map_table g (ri_prefix b tab)) = (x \<in> ri_prefix b (ri_map_table g tab))"
    by auto
qed

lemma ri_map_table_join:
  "ri_map_table g (ri_join t u) = ri_join (ri_map_table g t) (ri_map_table g u)"
proof (rule set_eqI)
  fix x :: "ri_role \<times> ri_name"
  obtain p a where "x = (p,a)" by (cases x) auto
  then show "(x \<in> ri_map_table g (ri_join t u)) = (x \<in> ri_join (ri_map_table g t) (ri_map_table g u))"
    by auto
qed

lemma ri_map_table_singleton [simp]:
  "ri_map_table g {(p,a)} = {(p,g a)}"
  by (simp add: ri_map_table_def)

lemma ri_table_mobility:
  "ri_table (ri_rename g e) = ri_map_table g (ri_table e)"
  by (nominal_induct e rule: ri_input.strong_induct)
     (simp_all add: ri_map_table_join)

lemma ri_map_table_fst_image:
  "fst ` ri_map_table g tab = fst ` tab"
proof -
  have pointwise: "fst ((\<lambda>(p,a). (p,g a)) x) = fst x"
    for x :: "ri_role \<times> ri_name"
    by (cases x) simp
  show ?thesis by (simp only: ri_map_table_def image_image pointwise)
qed

lemma ri_roles_mobility [simp]: "ri_roles (ri_rename g e) = ri_roles e"
  by (simp only: ri_roles_def ri_table_mobility ri_map_table_fst_image)

lemma ri_incidence_mobility:
  assumes "p \<in> ri_roles e"
  shows "ri_incidence (ri_rename g e) p = g (ri_incidence e p)"
proof (rule ri_incidence_eq)
  show "(p,g (ri_incidence e p)) \<in> ri_table (ri_rename g e)"
    unfolding ri_table_mobility using ri_incidence_graph[OF assms] by auto
qed

lemma ri_names_mobility:
  "ri_input_names (ri_rename g e) = g ` ri_input_names e"
proof -
  have eq: "ri_incidence (ri_rename g e) ` ri_roles e =
    (\<lambda>p. g (ri_incidence e p)) ` ri_roles e"
  proof (rule image_cong)
    show "ri_roles e = ri_roles e" by (rule refl)
  next
    fix p assume "p \<in> ri_roles e"
    then show "ri_incidence (ri_rename g e) p = g (ri_incidence e p)"
      by (rule ri_incidence_mobility)
  qed
  show ?thesis by (simp only: ri_input_names_def ri_roles_mobility image_image eq)
qed

lemma ri_current_kernel_reflection:
  assumes "inj_on g (ri_input_names e)" "p \<in> ri_roles e" "q \<in> ri_roles e"
  shows "(ri_incidence (ri_rename g e) p = ri_incidence (ri_rename g e) q)
         \<longleftrightarrow> (ri_incidence e p = ri_incidence e q)"
proof -
  have p: "ri_incidence e p \<in> ri_input_names e"
    unfolding ri_input_names_def using assms(2) by (rule imageI)
  have q: "ri_incidence e q \<in> ri_input_names e"
    unfolding ri_input_names_def using assms(3) by (rule imageI)
  show ?thesis using assms(1) p q
    by (auto simp: ri_incidence_mobility[OF assms(2)] ri_incidence_mobility[OF assms(3)] inj_on_def)
qed

end
