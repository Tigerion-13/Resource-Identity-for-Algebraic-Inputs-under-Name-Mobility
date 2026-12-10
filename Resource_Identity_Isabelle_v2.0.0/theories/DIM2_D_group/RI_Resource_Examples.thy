theory RI_Resource_Examples
  imports RI_Canonical_Resources
begin

text \<open>Concrete AST regressions. The two leaves remain two distinct
  role positions even when their names coincide. No polynomial
  cancellation has yet been implemented.\<close>

lemma ri_two_roles [simp]:
  "ri_roles (RIAdd (RILeaf a) (RILeaf b)) = {[False], [True]}"
  by (simp add: insert_commute)

lemma ri_two_incidence_left [simp]:
  "ri_incidence (RIAdd (RILeaf a) (RILeaf b)) [False] = a"
  by (simp add: ri_incidence_Add_left)
lemma ri_two_incidence_right [simp]:
  "ri_incidence (RIAdd (RILeaf a) (RILeaf b)) [True] = b"
  by (simp add: ri_incidence_Add_right)

lemma ri_two_occ_resources:
  "ri_resources Occurrence (RIAdd (RILeaf a) (RILeaf b)) = {{[False]}, {[True]}}"
proof -
  let ?e = "RIAdd (RILeaf a) (RILeaf b)"
  have l: "ri_mu Occurrence ?e [False] = {[False]}" by simp
  have r: "ri_mu Occurrence ?e [True] = {[True]}" by simp
  have "ri_resources Occurrence ?e = ri_mu Occurrence ?e ` ri_roles ?e"
    by (rule ri_mu_image[symmetric])
  also have "... = {{[False]}, {[True]}}" by (simp add: l r insert_commute)
  finally show ?thesis .
qed

lemma ri_two_sharing_distinct:
  assumes "a \<noteq> b"
  shows "ri_resources Sharing (RIAdd (RILeaf a) (RILeaf b)) = {{[False]}, {[True]}}"
proof -
  let ?e = "RIAdd (RILeaf a) (RILeaf b)"
  have l: "ri_mu Sharing ?e [False] = {[False]}"
    using assms by (auto simp: ri_mu_def role_class_def)
  have r: "ri_mu Sharing ?e [True] = {[True]}"
    using assms by (auto simp: ri_mu_def role_class_def)
  have "ri_resources Sharing ?e = ri_mu Sharing ?e ` ri_roles ?e"
    by (rule ri_mu_image[symmetric])
  also have "... = {{[False]}, {[True]}}" by (simp add: l r insert_commute)
  finally show ?thesis .
qed

lemma ri_two_sharing_merged:
  "ri_resources Sharing (RIAdd (RILeaf a) (RILeaf a)) = {{[False], [True]}}"
proof -
  let ?e = "RIAdd (RILeaf a) (RILeaf a)"
  have l: "ri_mu Sharing ?e [False] = {[False], [True]}"
    by (auto simp: ri_mu_def role_class_def)
  have r: "ri_mu Sharing ?e [True] = {[False], [True]}"
    by (auto simp: ri_mu_def role_class_def)
  have "ri_resources Sharing ?e = ri_mu Sharing ?e ` ri_roles ?e"
    by (rule ri_mu_image[symmetric])
  also have "... = {{[False], [True]}}" by (simp add: l r)
  finally show ?thesis .
qed

lemma ri_aliasing_regression:
  assumes distinct: "a \<noteq> b"
  defines "e \<equiv> RIAdd (RILeaf a) (RILeaf b)"
      and "g \<equiv> (\<lambda>x. if x = a then b else x)"
  shows "ri_resources Sharing e = {{[False]}, {[True]}}"
    and "ri_resources Sharing (ri_rename g e) = {{[False], [True]}}"
    and "ri_resources Occurrence (ri_rename g e) = ri_resources Occurrence e"
proof -
  show "ri_resources Sharing e = {{[False]}, {[True]}}"
    unfolding e_def by (rule ri_two_sharing_distinct[OF distinct])
  have renamed: "ri_rename g e = RIAdd (RILeaf b) (RILeaf b)"
    unfolding g_def e_def using distinct by simp
  show "ri_resources Sharing (ri_rename g e) = {{[False], [True]}}"
    unfolding renamed by (rule ri_two_sharing_merged)
  show "ri_resources Occurrence (ri_rename g e) = ri_resources Occurrence e"
    unfolding renamed e_def by (simp add: ri_two_occ_resources)
qed

lemma ri_negation_retains_roles:
  "ri_resources k (RINeg e) = ri_resources k e"
proof -
  have inc: "ri_incidence (RINeg e) = ri_incidence e"
    by (rule ext, rule ri_incidence_Neg)
  show ?thesis by (simp add: ri_resources_def inc)
qed

lemma ri_cancelling_shape_resources:
  "ri_resources Occurrence (RIAdd (RILeaf a) (RINeg (RILeaf a))) = {{[False]}, {[True]}}"
  "ri_resources Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a))) = {{[False], [True]}}"
proof -
  let ?e = "RIAdd (RILeaf a) (RINeg (RILeaf a))"
  let ?f = "RIAdd (RILeaf a) (RILeaf a)"
  have tab: "ri_table ?e = ri_table ?f" by simp
  have roles: "ri_roles ?e = ri_roles ?f" unfolding ri_roles_def using tab by simp
  have inc: "ri_incidence ?e = ri_incidence ?f"
    unfolding ri_incidence_def tab by (rule refl)
  have eq: "ri_resources k ?e = ri_resources k ?f" for k
    by (simp only: ri_resources_def roles inc)
  show "ri_resources Occurrence ?e = {{[False]}, {[True]}}"
    using eq[of Occurrence] ri_two_occ_resources[of a a] by simp
  show "ri_resources Sharing ?e = {{[False], [True]}}"
    using eq[of Sharing] ri_two_sharing_merged[of a] by simp
qed

end
