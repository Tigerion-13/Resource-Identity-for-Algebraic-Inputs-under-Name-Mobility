theory RI_Regression_LTS_Introduction
  imports RI_LTS_Introduction
    RI_Resource_Examples
begin

text \<open>Cancellation does not erase demand indices. Use the concrete
input directly in the statement, rather than exporting a local definition
that occurs in the assumptions.\<close>
lemma ri_cancellation_demand_counts:
  fixes a :: ri_name and z w :: "ri_role set \<Rightarrow> ri_vvar"
  assumes occ: "inj_on z (ri_resources Occurrence (RIAdd (RILeaf a) (RINeg (RILeaf a))))"
    and sh: "inj_on w (ri_resources Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a))))"
  shows "card (dom (ri_canonical_demand Occurrence (RIAdd (RILeaf a) (RINeg (RILeaf a))) z)) = 2"
    and "card (dom (ri_canonical_demand Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a))) w)) = 1"
proof -
  let ?e = "RIAdd (RILeaf a) (RINeg (RILeaf a))"
  have o: "card (dom (ri_canonical_demand Occurrence ?e z)) = card (ri_resources Occurrence ?e)"
    by (rule ri_canonical_demand_card, rule occ)
  have s: "card (dom (ri_canonical_demand Sharing ?e w)) = card (ri_resources Sharing ?e)"
    by (rule ri_canonical_demand_card, rule sh)
  have oc: "card (ri_resources Occurrence ?e) = 2"
    unfolding ri_cancelling_shape_resources(1) by simp
  have shc: "card (ri_resources Sharing ?e) = 1"
    unfolding ri_cancelling_shape_resources(2) by simp
  show "card (dom (ri_canonical_demand Occurrence ?e z)) = 2"
    by (rule trans, rule o, rule oc)
  show "card (dom (ri_canonical_demand Sharing ?e w)) = 1"
    by (rule trans, rule s, rule shc)
qed

lemma ri_same_subject_residual:
  fixes a :: ri_name and z w :: ri_vvar
  assumes ne: "z \<noteq> w"
  shows "dom ((Map.empty(z := Some a))(w := Some a)) = {z,w}"
    and "dom (ri_demand_restrict ((Map.empty(z := Some a))(w := Some a))
      (dom ((Map.empty(z := Some a))(w := Some a)) - {z})) = {w}"
    and "ri_demand_restrict ((Map.empty(z := Some a))(w := Some a))
      (dom ((Map.empty(z := Some a))(w := Some a)) - {z}) w = Some a"
proof -
  let ?d = "(Map.empty(z := Some a))(w := Some a)"
  have dom: "dom ?d = {z,w}"
    unfolding ri_scope_dom_update by (simp add: insert_commute)
  show "dom ?d = {z,w}" by (rule dom)
  have ne': "w \<noteq> z"
  proof (rule notI)
    assume eq: "w = z"
    have eq': "z = w" by (rule sym, rule eq)
    show False by (rule notE, rule ne, rule eq')
  qed
  have diff: "dom ?d - {z} = {w}"
    unfolding dom using ne' by auto
  have restricted: "dom (ri_demand_restrict ?d (dom ?d - {z})) = dom ?d \<inter> (dom ?d - {z})"
    by (rule ri_demand_restrict_dom)
  have reduced: "dom ?d \<inter> (dom ?d - {z}) = dom ?d - {z}"
    by blast
  show "dom (ri_demand_restrict ?d (dom ?d - {z})) = {w}"
    by (rule trans, rule restricted, rule trans, rule reduced, rule diff)
  have mem: "w \<in> dom ?d - {z}" unfolding diff by simp
  have at: "ri_demand_restrict ?d (dom ?d - {z}) w = ?d w"
    by (rule ri_demand_restrict_at, rule mem)
  have payload_eq: "?d w = Some a" by (rule fun_upd_same)
  show "ri_demand_restrict ?d (dom ?d - {z}) w = Some a"
    by (rule trans, rule at, rule payload_eq)
qed

end
