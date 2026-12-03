theory RI_Causal_Closure_Complete
  imports RI_Causal_Visible_Bound_Matching
begin

text \<open>Discharge the four visible premises of the finite-budget
induction. The child is NWSS; its one-layer image is not assumed NWSS.\<close>
theorem ri_cpar_visible_contract_complete:
  fixes R :: "'d::fs ri_nwss_family"
  assumes nw: "ri_nwss k R"
  shows "ri_cpar_visible_contract k R"
  unfolding ri_cpar_visible_contract_def
proof (intro allI impI)
  fix G H T X Y assume img: "ri_cpar_image R G H T X Y"
  show "ri_nwss_nin_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y \<and>
    ri_nwss_vin_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y \<and>
    ri_nwss_out_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y \<and>
    ri_nwss_bout_at k (ri_unary_closure (ri_cpar_image R)) G H T X Y"
    by (rule conjI, rule ri_cpar_nwss_nin_field_unary, fact nw, fact img,
      rule conjI, rule ri_cpar_nwss_vin_field_unary, fact nw, fact img,
      rule conjI, rule ri_cpar_nwss_out_field_unary, fact nw, fact img,
      rule ri_cpar_nwss_bout_field_unary, fact nw, fact img)
qed

theorem ri_causal_budget_nwss:
  fixes R :: "'d::fs ri_nwss_family"
  assumes nw: "ri_nwss k R"
  shows "ri_nwss k (ri_causal_budget R b)"
  by (rule ri_causal_budget_nwss_if_visible, fact nw, rule ri_cpar_visible_contract_complete, assumption)

theorem ri_causal_closure_nwss:
  fixes R :: "'d::fs ri_nwss_family"
  assumes nw: "ri_nwss k R"
  shows "ri_nwss k (ri_causal R)"
  by (rule ri_causal_closure_if_visible, fact nw, rule ri_cpar_visible_contract_complete, assumption)

corollary ri_causal_equiv_closed:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_causal (ri_nwss_equiv k) G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
  by (rule ri_nwss_equiv_greatest, rule ri_causal_closure_nwss, rule ri_nwss_equiv_is_nwss, fact rel)

corollary ri_cpar_equiv_closed:
  fixes G :: "'d::fs ri_nctx"
  assumes rel: "ri_cpar_image (ri_nwss_equiv k) G H T X Y"
  shows "ri_nwss_equiv k G H T X Y"
proof -
  from rel obtain c F P Q where cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q" and child: "ri_nwss_equiv k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)" and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  have base_at: "ri_causal (ri_nwss_equiv k) G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_causal.CBase, fact child, rule ri_config_class_member, fact cp, rule ri_config_class_member, fact cq)
  have causal: "ri_causal (ri_nwss_equiv k) G H T X Y" unfolding x y
    by (rule ri_causal.CPar, fact base_at, fact cp, fact cq, fact cf)
  show ?thesis by (rule ri_causal_equiv_closed, fact causal)
qed

end
