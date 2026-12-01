theory RI_Resource_Core
  imports Main
begin

text \<open>FV157 (A.12)--(A.15): abstract role partitions over a carrier roles.
  roles need not be finite for the partition laws; finiteness is required
  for the finite resource presentation. The concrete input AST and
  polynomial interpretation are separate future modules.\<close>

datatype ri_discipline = Occurrence | Sharing

definition role_class ::
  "ri_discipline \<Rightarrow> 'r set \<Rightarrow> ('r \<Rightarrow> 'a) \<Rightarrow> 'r \<Rightarrow> 'r set" where
  "role_class k roles ell r0 =
     (case k of Occurrence \<Rightarrow> {p. p \<in> roles \<and> p = r0}
      | Sharing \<Rightarrow> {p. p \<in> roles \<and> ell p = ell r0})"

definition resources ::
  "ri_discipline \<Rightarrow> 'r set \<Rightarrow> ('r \<Rightarrow> 'a) \<Rightarrow> 'r set set" where
  "resources k roles ell = role_class k roles ell ` roles"

lemma role_class_subset:
  "role_class k roles ell r0 \<subseteq> roles"
  by (cases k) (auto simp: role_class_def)

lemma role_class_member:
  assumes "r0 \<in> roles"
  shows "r0 \<in> role_class k roles ell r0"
  using assms by (cases k) (auto simp: role_class_def)

lemma occurrence_singleton:
  assumes "r0 \<in> roles"
  shows "role_class Occurrence roles ell r0 = {r0}"
  using assms by (auto simp: role_class_def)

lemma sharing_class_eq_iff:
  assumes "r0 \<in> roles" "p \<in> roles"
  shows "role_class Sharing roles ell r0 = role_class Sharing roles ell p
         \<longleftrightarrow> ell r0 = ell p"
proof
  assume eq: "role_class Sharing roles ell r0 = role_class Sharing roles ell p"
  have "r0 \<in> role_class Sharing roles ell r0"
    using assms(1) by (rule role_class_member)
  with eq have "r0 \<in> role_class Sharing roles ell p" by simp
  then show "ell r0 = ell p" by (simp add: role_class_def)
next
  assume "ell r0 = ell p"
  then show "role_class Sharing roles ell r0 = role_class Sharing roles ell p"
    by (simp add: role_class_def)
qed

lemma finite_resources:
  assumes "finite roles"
  shows "finite (resources k roles ell)"
  using assms by (simp add: resources_def)

lemma resource_cover:
  "\<Union> (resources k roles ell) = roles"
proof (rule equalityI)
  show "\<Union> (resources k roles ell) \<subseteq> roles"
  proof (rule subsetI)
    fix x
    assume "x \<in> \<Union> (resources k roles ell)"
    then obtain C where C: "C \<in> resources k roles ell"
      and xC: "x \<in> C" by blast
    from C obtain r0 where r0: "r0 \<in> roles"
      and C_eq: "C = role_class k roles ell r0"
      unfolding resources_def by blast
    have sub: "C \<subseteq> roles"
      unfolding C_eq by (rule role_class_subset)
    show "x \<in> roles" using sub xC by (rule subsetD)
  qed
  show "roles \<subseteq> \<Union> (resources k roles ell)"
  proof (rule subsetI)
    fix x
    assume hx: "x \<in> roles"
    have cl: "role_class k roles ell x \<in> resources k roles ell"
      unfolding resources_def using hx by (rule imageI)
    have mem: "x \<in> role_class k roles ell x"
      using hx by (rule role_class_member)
    show "x \<in> \<Union> (resources k roles ell)"
      using cl mem by (rule UnionI)
  qed
qed

lemma occurrence_resources_mobility:
  "resources Occurrence roles (g \<circ> ell) = resources Occurrence roles ell"
  by (simp add: resources_def role_class_def)

lemma sharing_coarsens:
  "role_class Sharing roles ell r0 \<subseteq> role_class Sharing roles (g \<circ> ell) r0"
  by (auto simp: role_class_def)

lemma sharing_chart_reflects:
  assumes "inj_on g (ell ` roles)" "r0 \<in> roles"
  shows "role_class Sharing roles (g \<circ> ell) r0 = role_class Sharing roles ell r0"
proof (rule equalityI)
  show "role_class Sharing roles (g \<circ> ell) r0 \<subseteq>
        role_class Sharing roles ell r0"
  proof
    fix r
    assume "r \<in> role_class Sharing roles (g \<circ> ell) r0"
    then have r: "r \<in> roles" and eq: "g (ell r) = g (ell r0)"
      by (auto simp: role_class_def)
    have "ell r = ell r0"
      using assms r eq by (auto simp: inj_on_def)
    with r show "r \<in> role_class Sharing roles ell r0"
      by (simp add: role_class_def)
  qed
  show "role_class Sharing roles ell r0 \<subseteq>
        role_class Sharing roles (g \<circ> ell) r0"
    by (rule sharing_coarsens)
qed

lemma sharing_chart_resources:
  assumes "inj_on g (ell ` roles)"
  shows "resources Sharing roles (g \<circ> ell) = resources Sharing roles ell"
  unfolding resources_def
  using sharing_chart_reflects[OF assms] by blast

lemma sharing_mobility_graph:
  assumes "r0 \<in> roles" "p \<in> roles"
      and "role_class Sharing roles ell r0 = role_class Sharing roles ell p"
  shows "role_class Sharing roles (g \<circ> ell) r0 =
         role_class Sharing roles (g \<circ> ell) p"
  using assms by (simp add: sharing_class_eq_iff)

text \<open>The induced map from old classes to new classes is a relation here.
  The graph is total and single-valued on the old carrier, and onto the
  new carrier; no inverse under noninjective mobility is assumed.\<close>

definition sharing_move ::
  "'r set \<Rightarrow> ('r \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'r set \<Rightarrow> 'r set \<Rightarrow> bool" where
  "sharing_move roles ell g C D \<longleftrightarrow>
     (\<exists>r0 \<in> roles. C = role_class Sharing roles ell r0 \<and>
              D = role_class Sharing roles (g \<circ> ell) r0)"

lemma sharing_move_total_unique:
  assumes "C \<in> resources Sharing roles ell"
  shows "\<exists>!D. sharing_move roles ell g C D"
proof -
  from assms obtain r0 where r0: "r0 \<in> roles"
    and C: "C = role_class Sharing roles ell r0"
    unfolding resources_def by blast
  show ?thesis
  proof (rule ex1I[of _ "role_class Sharing roles (g \<circ> ell) r0"])
    show "sharing_move roles ell g C (role_class Sharing roles (g \<circ> ell) r0)"
      using r0 C unfolding sharing_move_def by blast
  next
    fix D assume "sharing_move roles ell g C D"
    then obtain p where p: "p \<in> roles"
      and Cp: "C = role_class Sharing roles ell p"
      and D: "D = role_class Sharing roles (g \<circ> ell) p"
      unfolding sharing_move_def by blast
    have eq: "role_class Sharing roles ell p = role_class Sharing roles ell r0"
      using C Cp by simp
    show "D = role_class Sharing roles (g \<circ> ell) r0"
      using D sharing_mobility_graph[OF p r0 eq] by simp
  qed
qed

lemma sharing_move_onto:
  assumes "D \<in> resources Sharing roles (g \<circ> ell)"
  shows "\<exists>C \<in> resources Sharing roles ell. sharing_move roles ell g C D"
  using assms unfolding resources_def sharing_move_def by blast

text \<open>Regression example: two roles with initially distinct interfaces.
  A constant replacement merges sharing resources but not occurrence roles.\<close>
lemma bool_carrier: "(UNIV :: bool set) = {False, True}"
  by (rule set_eqI) (rename_tac b, case_tac b, simp_all)

lemma two_role_occurrence:
  "resources Occurrence (UNIV :: bool set) ell = {{False}, {True}}"
  by (auto simp: resources_def role_class_def bool_carrier)

lemma two_role_sharing_distinct:
  assumes "ell False \<noteq> ell True"
  shows "resources Sharing (UNIV :: bool set) ell = {{False}, {True}}"
proof -
  have neq_rev: "ell True \<noteq> ell False" using assms by (auto simp: eq_commute)
  have cls_false: "role_class Sharing (UNIV :: bool set) ell False = {False}"
  proof (rule set_eqI)
    fix b :: bool
    show "(b \<in> role_class Sharing UNIV ell False) = (b \<in> {False})"
      by (cases b) (simp_all add: role_class_def assms neq_rev)
  qed
  have cls_true: "role_class Sharing (UNIV :: bool set) ell True = {True}"
  proof (rule set_eqI)
    fix b :: bool
    show "(b \<in> role_class Sharing UNIV ell True) = (b \<in> {True})"
      by (cases b) (simp_all add: role_class_def assms neq_rev)
  qed
  have "resources Sharing (UNIV :: bool set) ell =
        role_class Sharing UNIV ell ` (UNIV :: bool set)"
    by (simp only: resources_def)
  also have "... = role_class Sharing UNIV ell ` {False, True}"
    by (rule arg_cong[where f="\<lambda>A. role_class Sharing (UNIV :: bool set) ell ` A", OF bool_carrier])
  also have "... = {{False}, {True}}"
    by (simp add: cls_false cls_true)
  finally show ?thesis .
qed

lemma two_role_sharing_merged:
  "resources Sharing (UNIV :: bool set) (\<lambda>_. a) = {UNIV}"
  by (auto simp: resources_def role_class_def)

end
