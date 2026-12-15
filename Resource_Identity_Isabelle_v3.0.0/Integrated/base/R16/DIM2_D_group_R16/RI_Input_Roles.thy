theory RI_Input_Roles
  imports RI_Atoms
    RI_Resource_Core
begin

text \<open>FV157 (A.9). False and True encode the two branch indices 1 and 2.
  Negation does not add a branch index. The table keeps every leaf,
  regardless of its later polynomial coefficient.\<close>

type_synonym ri_role = "bool list"
type_synonym ri_leaf_table = "(ri_role \<times> ri_name) set"

definition ri_prefix :: "bool \<Rightarrow> ri_leaf_table \<Rightarrow> ri_leaf_table" where
  "ri_prefix b tab = (\<lambda>(p,a). (b # p,a)) ` tab"

definition ri_join :: "ri_leaf_table \<Rightarrow> ri_leaf_table \<Rightarrow> ri_leaf_table" where
  "ri_join t u = ri_prefix False t \<union> ri_prefix True u"

lemma ri_prefix_member [simp]:
  "(p,a) \<in> ri_prefix b tab \<longleftrightarrow> (\<exists>q. p = b # q \<and> (q,a) \<in> tab)"
  unfolding ri_prefix_def by auto

lemma ri_join_member [simp]:
  "(p,a) \<in> ri_join t u \<longleftrightarrow>
    (\<exists>q. p = False # q \<and> (q,a) \<in> t) \<or>
    (\<exists>q. p = True # q \<and> (q,a) \<in> u)"
  by (simp add: ri_join_def)

lemma ri_join_finite:
  "finite t \<Longrightarrow> finite u \<Longrightarrow> finite (ri_join t u)"
  by (simp add: ri_join_def ri_prefix_def)

lemma ri_join_nonempty:
  "t \<noteq> {} \<Longrightarrow> ri_join t u \<noteq> {}"
  by (auto simp: ri_join_def ri_prefix_def)

definition ri_functional :: "ri_leaf_table \<Rightarrow> bool" where
  "ri_functional tab \<longleftrightarrow> (\<forall>p a b. (p,a) \<in> tab \<longrightarrow> (p,b) \<in> tab \<longrightarrow> a = b)"

lemma ri_join_functional:
  assumes "ri_functional t" "ri_functional u"
  shows "ri_functional (ri_join t u)"
  using assms unfolding ri_functional_def
  by auto

inductive ri_table_rel :: "ri_input \<Rightarrow> ri_leaf_table \<Rightarrow> bool" where
  Leaf: "ri_table_rel (RILeaf a) {([],a)}"
| Add: "ri_table_rel e t \<Longrightarrow> ri_table_rel f u \<Longrightarrow>
         ri_table_rel (RIAdd e f) (ri_join t u)"
| Mul: "ri_table_rel e t \<Longrightarrow> ri_table_rel f u \<Longrightarrow>
         ri_table_rel (RIMul e f) (ri_join t u)"
| Neg: "ri_table_rel e t \<Longrightarrow> ri_table_rel (RINeg e) t"

lemma ri_table_exists: "\<exists>tab. ri_table_rel e tab"
proof (nominal_induct e rule: ri_input.strong_induct)
  case (RILeaf a)
  show ?case by (rule exI, rule ri_table_rel.Leaf)
next
  case (RIAdd e f)
  then obtain t u where "ri_table_rel e t" "ri_table_rel f u" by blast
  then show ?case by (meson ri_table_rel.Add)
next
  case (RIMul e f)
  then obtain t u where "ri_table_rel e t" "ri_table_rel f u" by blast
  then show ?case by (meson ri_table_rel.Mul)
next
  case (RINeg e)
  then obtain t where "ri_table_rel e t" by blast
  then show ?case by (meson ri_table_rel.Neg)
qed

inductive_cases ri_table_LeafE: "ri_table_rel (RILeaf a) tab"
inductive_cases ri_table_AddE: "ri_table_rel (RIAdd e f) tab"
inductive_cases ri_table_MulE: "ri_table_rel (RIMul e f) tab"
inductive_cases ri_table_NegE: "ri_table_rel (RINeg e) tab"

lemma ri_table_rel_Leaf_iff:
  "ri_table_rel (RILeaf a) tab \<longleftrightarrow>
    tab = {([],a)}"
proof
  assume h: "ri_table_rel (RILeaf a) tab"
  from h show "tab = {([],a)}"
    by (elim ri_table_LeafE) blast
next
  assume eq: "tab = {([],a)}"
  show "ri_table_rel (RILeaf a) tab" unfolding eq by (rule ri_table_rel.Leaf)
qed

lemma ri_table_rel_Add_iff:
  "ri_table_rel (RIAdd e f) tab \<longleftrightarrow>
    (\<exists>t u. ri_table_rel e t \<and> ri_table_rel f u \<and> tab = ri_join t u)"
proof
  assume h: "ri_table_rel (RIAdd e f) tab"
  from h show "(\<exists>t u. ri_table_rel e t \<and> ri_table_rel f u \<and> tab = ri_join t u)"
    by (elim ri_table_AddE) blast
next
  assume h: "(\<exists>t u. ri_table_rel e t \<and> ri_table_rel f u \<and> tab = ri_join t u)"
  from h obtain t u where left: "ri_table_rel e t"
    and right: "ri_table_rel f u" and eq: "tab = ri_join t u" by blast
  show "ri_table_rel (RIAdd e f) tab" unfolding eq by (rule ri_table_rel.Add[OF left right])
qed

lemma ri_table_rel_Mul_iff:
  "ri_table_rel (RIMul e f) tab \<longleftrightarrow>
    (\<exists>t u. ri_table_rel e t \<and> ri_table_rel f u \<and> tab = ri_join t u)"
proof
  assume h: "ri_table_rel (RIMul e f) tab"
  from h show "(\<exists>t u. ri_table_rel e t \<and> ri_table_rel f u \<and> tab = ri_join t u)"
    by (elim ri_table_MulE) blast
next
  assume h: "(\<exists>t u. ri_table_rel e t \<and> ri_table_rel f u \<and> tab = ri_join t u)"
  from h obtain t u where left: "ri_table_rel e t"
    and right: "ri_table_rel f u" and eq: "tab = ri_join t u" by blast
  show "ri_table_rel (RIMul e f) tab" unfolding eq by (rule ri_table_rel.Mul[OF left right])
qed

lemma ri_table_rel_Neg_iff:
  "ri_table_rel (RINeg e) tab \<longleftrightarrow>
    ri_table_rel e tab"
proof
  assume h: "ri_table_rel (RINeg e) tab"
  from h show "ri_table_rel e tab"
    by (elim ri_table_NegE) blast
next
  assume h: "ri_table_rel e tab"
  show "ri_table_rel (RINeg e) tab" by (rule ri_table_rel.Neg[OF h])
qed

lemma ri_table_unique:
  assumes "ri_table_rel e t" "ri_table_rel e u"
  shows "t = u"
  using assms
proof (induction arbitrary: u rule: ri_table_rel.induct)
  case (Leaf a)
  have eq: "u = {([],a)}" using Leaf.prems
    by (rule ri_table_rel_Leaf_iff[THEN iffD1])
  show ?case unfolding eq by (rule refl)
next
  case (Add e te f tf)
  from Add.prems obtain ue uf where ue: "ri_table_rel e ue"
    and uf: "ri_table_rel f uf" and eq: "u = ri_join ue uf"
    by (elim ri_table_AddE) blast
  have left: "te = ue" by (rule Add.IH(1)[OF ue])
  have right: "tf = uf" by (rule Add.IH(2)[OF uf])
  show ?case unfolding eq left right by (rule refl)
next
  case (Mul e te f tf)
  from Mul.prems obtain ue uf where ue: "ri_table_rel e ue"
    and uf: "ri_table_rel f uf" and eq: "u = ri_join ue uf"
    by (elim ri_table_MulE) blast
  have left: "te = ue" by (rule Mul.IH(1)[OF ue])
  have right: "tf = uf" by (rule Mul.IH(2)[OF uf])
  show ?case unfolding eq left right by (rule refl)
next
  case (Neg e te)
  have u: "ri_table_rel e u" using Neg.prems
    by (rule ri_table_rel_Neg_iff[THEN iffD1])
  show ?case by (rule Neg.IH[OF u])
qed

definition ri_table :: "ri_input \<Rightarrow> ri_leaf_table" where
  "ri_table e = (THE tab. ri_table_rel e tab)"

lemma ri_table_eq:
  assumes "ri_table_rel e tab"
  shows "ri_table e = tab"
  unfolding ri_table_def
proof (rule the_equality)
  show "ri_table_rel e tab" by (rule assms)
next
  fix u assume "ri_table_rel e u"
  then show "u = tab" using assms by (rule ri_table_unique)
qed

lemma ri_table_graph: "ri_table_rel e (ri_table e)"
proof -
  obtain t where "ri_table_rel e t" using ri_table_exists[of e] by blast
  then have "ri_table e = t" by (rule ri_table_eq)
  then show ?thesis using \<open>ri_table_rel e t\<close> by simp
qed

lemma ri_table_Leaf [simp]: "ri_table (RILeaf a) = {([],a)}"
  by (rule ri_table_eq, rule ri_table_rel.Leaf)
lemma ri_table_Add [simp]: "ri_table (RIAdd e f) = ri_join (ri_table e) (ri_table f)"
  by (rule ri_table_eq, rule ri_table_rel.Add; rule ri_table_graph)
lemma ri_table_Mul [simp]: "ri_table (RIMul e f) = ri_join (ri_table e) (ri_table f)"
  by (rule ri_table_eq, rule ri_table_rel.Mul; rule ri_table_graph)
lemma ri_table_Neg [simp]: "ri_table (RINeg e) = ri_table e"
  by (rule ri_table_eq, rule ri_table_rel.Neg, rule ri_table_graph)

lemma ri_table_rel_properties:
  assumes "ri_table_rel e t"
  shows "finite t \<and> t \<noteq> {} \<and> ri_functional t"
  using assms
proof (induction rule: ri_table_rel.induct)
  case (Leaf a)
  show ?case by (simp add: ri_functional_def)
next
  case (Add e t f u)
  from Add.IH(1) have ft: "finite t" and nt: "t \<noteq> {}"
    and fun_t: "ri_functional t" by blast+
  from Add.IH(2) have fu: "finite u" and fun_u: "ri_functional u"
    by blast+
  have fin: "finite (ri_join t u)" by (rule ri_join_finite[OF ft fu])
  have nonempty: "ri_join t u \<noteq> {}" by (rule ri_join_nonempty[OF nt])
  have functional: "ri_functional (ri_join t u)"
    by (rule ri_join_functional[OF fun_t fun_u])
  show ?case
    by (rule conjI[OF fin conjI[OF nonempty functional]])
next
  case (Mul e t f u)
  from Mul.IH(1) have ft: "finite t" and nt: "t \<noteq> {}"
    and fun_t: "ri_functional t" by blast+
  from Mul.IH(2) have fu: "finite u" and fun_u: "ri_functional u"
    by blast+
  have fin: "finite (ri_join t u)" by (rule ri_join_finite[OF ft fu])
  have nonempty: "ri_join t u \<noteq> {}" by (rule ri_join_nonempty[OF nt])
  have functional: "ri_functional (ri_join t u)"
    by (rule ri_join_functional[OF fun_t fun_u])
  show ?case
    by (rule conjI[OF fin conjI[OF nonempty functional]])
next
  case (Neg e t)
  then show ?case by simp
qed

lemma ri_table_finite: "finite (ri_table e)"
  using ri_table_rel_properties[OF ri_table_graph[of e]] by simp
lemma ri_table_nonempty: "ri_table e \<noteq> {}"
  using ri_table_rel_properties[OF ri_table_graph[of e]] by simp
lemma ri_table_functional: "ri_functional (ri_table e)"
  using ri_table_rel_properties[OF ri_table_graph[of e]] by simp

definition ri_roles :: "ri_input \<Rightarrow> ri_role set" where
  "ri_roles e = fst ` ri_table e"

definition ri_incidence :: "ri_input \<Rightarrow> ri_role \<Rightarrow> ri_name" where
  "ri_incidence e p = (THE a. (p,a) \<in> ri_table e)"

lemma ri_roles_finite: "finite (ri_roles e)"
  by (simp add: ri_roles_def ri_table_finite)
lemma ri_roles_nonempty: "ri_roles e \<noteq> {}"
  using ri_table_nonempty[of e] by (simp add: ri_roles_def)

lemma ri_incidence_eq:
  assumes "(p,a) \<in> ri_table e"
  shows "ri_incidence e p = a"
  unfolding ri_incidence_def
proof (rule the_equality)
  show "(p,a) \<in> ri_table e" by (rule assms)
next
  fix b assume "(p,b) \<in> ri_table e"
  then show "b = a" using assms ri_table_functional[of e]
    unfolding ri_functional_def by blast
qed

lemma ri_incidence_graph:
  assumes "p \<in> ri_roles e"
  shows "(p,ri_incidence e p) \<in> ri_table e"
proof -
  from assms obtain a where h: "(p,a) \<in> ri_table e"
    unfolding ri_roles_def by auto
  show ?thesis using h ri_incidence_eq[OF h] by simp
qed

lemma ri_roles_Leaf [simp]: "ri_roles (RILeaf a) = {[]}"
  by (simp add: ri_roles_def)
lemma ri_prefix_fst_image:
  "fst ` ri_prefix b tab = Cons b ` (fst ` tab)"
proof -
  have pointwise: "fst ((\<lambda>(p,a). (b # p,a)) x) = b # fst x"
    for x :: "ri_role \<times> ri_name"
    by (cases x) simp
  show ?thesis by (simp only: ri_prefix_def image_image pointwise)
qed

lemma ri_join_fst_image:
  "fst ` ri_join t u = Cons False ` (fst ` t) \<union> Cons True ` (fst ` u)"
  by (simp only: ri_join_def image_Un ri_prefix_fst_image)

lemma ri_roles_Add [simp]:
  "ri_roles (RIAdd e f) = (Cons False ` ri_roles e) \<union> (Cons True ` ri_roles f)"
  by (simp only: ri_roles_def ri_table_Add ri_join_fst_image)
lemma ri_roles_Mul [simp]:
  "ri_roles (RIMul e f) = (Cons False ` ri_roles e) \<union> (Cons True ` ri_roles f)"
  by (simp only: ri_roles_def ri_table_Mul ri_join_fst_image)
lemma ri_roles_Neg [simp]: "ri_roles (RINeg e) = ri_roles e"
  by (simp add: ri_roles_def)

lemma ri_incidence_Leaf [simp]: "ri_incidence (RILeaf a) [] = a"
  by (rule ri_incidence_eq, simp)
lemma ri_incidence_Add_left:
  "p \<in> ri_roles e \<Longrightarrow> ri_incidence (RIAdd e f) (False # p) = ri_incidence e p"
  by (rule ri_incidence_eq, simp add: ri_incidence_graph)
lemma ri_incidence_Add_right:
  "p \<in> ri_roles f \<Longrightarrow> ri_incidence (RIAdd e f) (True # p) = ri_incidence f p"
  by (rule ri_incidence_eq, simp add: ri_incidence_graph)
lemma ri_incidence_Mul_left:
  "p \<in> ri_roles e \<Longrightarrow> ri_incidence (RIMul e f) (False # p) = ri_incidence e p"
  by (rule ri_incidence_eq, simp add: ri_incidence_graph)
lemma ri_incidence_Mul_right:
  "p \<in> ri_roles f \<Longrightarrow> ri_incidence (RIMul e f) (True # p) = ri_incidence f p"
  by (rule ri_incidence_eq, simp add: ri_incidence_graph)
lemma ri_incidence_Neg:
  "ri_incidence (RINeg e) p = ri_incidence e p"
  by (simp add: ri_incidence_def)

definition ri_input_names :: "ri_input \<Rightarrow> ri_name set" where
  "ri_input_names e = ri_incidence e ` ri_roles e"

lemma ri_input_names_table: "ri_input_names e = snd ` ri_table e"
proof (rule equalityI)
  show "ri_input_names e \<subseteq> snd ` ri_table e"
  proof
    fix a assume "a \<in> ri_input_names e"
    then obtain p where p: "p \<in> ri_roles e" and a: "a = ri_incidence e p"
      unfolding ri_input_names_def by blast
    have "(p,a) \<in> ri_table e" using ri_incidence_graph[OF p] a by simp
    then show "a \<in> snd ` ri_table e" by force
  qed
  show "snd ` ri_table e \<subseteq> ri_input_names e"
  proof
    fix a assume "a \<in> snd ` ri_table e"
    then obtain p where h: "(p,a) \<in> ri_table e" by auto
    have p: "p \<in> ri_roles e" using h unfolding ri_roles_def by force
    have "ri_incidence e p = a" by (rule ri_incidence_eq[OF h])
    then show "a \<in> ri_input_names e" using p unfolding ri_input_names_def by blast
  qed
qed

lemma ri_input_names_finite: "finite (ri_input_names e)"
  by (simp add: ri_input_names_def ri_roles_finite)

end
