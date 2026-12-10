theory RI_Regression_Integer_Test_Payload
  imports RI_Integer_Test_Data
    RI_Poly_Resource_Examples
begin

text \<open>Cancellation does not remove a provider obligation. A single
  zero-valued provider can satisfy sharing cancellation, but cannot
  satisfy occurrence cancellation, even though its result can be zero.\<close>
lemma ri_cancel_one_provider_test:
  fixes a :: ri_name
  defines "e \<equiv> RIAdd (RILeaf a) (RINeg (RILeaf a))"
  shows "ri_input_models Sharing e (ri_resources Sharing e) (ri_rho e) (\<lambda>_. 0) 0"
    and "\<not> ri_input_models Occurrence e (ri_resources Sharing e) (ri_rho e) (\<lambda>_. 0) 0"
proof -
  let ?S = "ri_resources Sharing e"
  let ?u = "\<lambda>_ :: ri_role set. 0 :: int"
  have eq: "ri_poly_eq (ri_res_expr Sharing e) (RI_C 0)"
    unfolding e_def by (rule ri_sharing_cancel_poly)
  have ev: "ri_eval ?u (ri_res_expr Sharing e) = ri_eval ?u (RI_C 0)"
    by (rule ri_poly_eq_eval, rule eq)
  have zero: "ri_eval ?u (ri_res_expr Sharing e) = 0" by (fact ev[unfolded ri_eval.simps(2)])
  have self: "ri_input_models Sharing e ?S (ri_rho e) ?u (ri_eval ?u (ri_res_expr Sharing e))"
    by (rule ri_pres_models_self)
  show "ri_input_models Sharing e ?S (ri_rho e) ?u 0" by (fact self[unfolded zero])
  show "\<not> ri_input_models Occurrence e ?S (ri_rho e) ?u 0"
  proof
    assume sat: "ri_input_models Occurrence e ?S (ri_rho e) ?u 0"
    have fin: "finite ?S" by (rule ri_resources_finite)
    have bound: "card (ri_resources Occurrence e) \<le> card ?S"
      by (rule ri_pres_models_card[OF fin sat])
    have occ: "card (ri_resources Occurrence e) = 2"
      unfolding e_def ri_cancelling_shape_resources(1) by simp
    have sh: "card ?S = 1"
      unfolding e_def ri_cancelling_shape_resources(2) by simp
    have "(2::nat) \<le> 1" by (fact bound[unfolded occ sh])
    then show False by simp
  qed
qed

text \<open>Equal cardinalities are insufficient even when the entire
  subject incidence agrees. A one-provider integer test distinguishes
  the two polynomials.\<close>
lemma ri_equal_card_opposite_polynomial_test:
  fixes a :: ri_name
  shows "ri_pres_models {0::nat} (\<lambda>_. a) (RI_X 0) {0::nat} (\<lambda>_. a) (\<lambda>_. 1) 1"
    and "\<not> ri_pres_models {0::nat} (\<lambda>_. a) (RI_Minus (RI_X 0)) {0::nat} (\<lambda>_. a) (\<lambda>_. 1) 1"
proof -
  show "ri_pres_models {0::nat} (\<lambda>_. a) (RI_X 0) {0::nat} (\<lambda>_. a) (\<lambda>_. 1) 1"
  proof (rule ri_pres_modelsI[where i=id])
    show "inj_on id {0::nat}" by simp
    show "id ` {0::nat} \<subseteq> {0}" by simp
    show "\<forall>r\<in>{0::nat}. (\<lambda>_. a) (id r) = (\<lambda>_. a) r" by simp
    show "ri_eval ((\<lambda>_::nat. 1::int) \<circ> id) (RI_X (0::nat)) = 1" by simp
  qed
  show "\<not> ri_pres_models {0::nat} (\<lambda>_. a) (RI_Minus (RI_X 0)) {0::nat} (\<lambda>_. a) (\<lambda>_. 1) 1"
  proof
    assume sat: "ri_pres_models {0::nat} (\<lambda>_. a) (RI_Minus (RI_X 0)) {0::nat} (\<lambda>_. a) (\<lambda>_. 1) 1"
    from sat obtain i :: "nat \<Rightarrow> nat" where ev: "ri_eval ((\<lambda>_::nat. 1::int) \<circ> i) (RI_Minus (RI_X (0::nat))) = 1"
      unfolding ri_pres_models_def by (elim exE conjE)
    have "(-1::int) = 1" using ev by (simp only: ri_eval.simps comp_apply)
    then show False by simp
  qed
qed

end
