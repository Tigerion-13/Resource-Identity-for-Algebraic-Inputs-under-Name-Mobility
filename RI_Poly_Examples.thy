theory RI_Poly_Examples
  imports RI_Resource_Polynomial RI_Resource_Examples RI_Dimensions
begin

text \<open>FV157's zero-coefficient resource regression. The same concrete
  cancelling input consumes one sharing resource and two occurrence
  resources; polynomial cancellation does not change either carrier.\<close>

lemma ri_sharing_cancel_poly:
  "ri_poly_eq (ri_res_expr Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a)))) (RI_C 0)"
proof -
  let ?e = "RIAdd (RILeaf a) (RINeg (RILeaf a))"
  have l: "[False] \<in> ri_roles ?e" by simp
  have r: "[True] \<in> ri_roles ?e" by simp
  have names: "ri_incidence ?e [False] = ri_incidence ?e [True]"
    by (simp add: ri_incidence_Add_left ri_incidence_Add_right ri_incidence_Neg)
  have eq: "ri_mu Sharing ?e [False] = ri_mu Sharing ?e [True]"
    by (rule ri_mu_sharing_eq[OF l r, THEN iffD2, OF names])
  have expr: "ri_res_expr Sharing ?e =
       RI_Plus (RI_X (ri_mu Sharing ?e [True])) (RI_Minus (RI_X (ri_mu Sharing ?e [True])))"
    unfolding ri_res_expr_def by (simp add: eq)
  show ?thesis unfolding expr by (rule ri_poly_cancel)
qed

lemma ri_occurrence_cancel_not_zero:
  "\<not> ri_poly_eq (ri_res_expr Occurrence (RIAdd (RILeaf a) (RINeg (RILeaf a)))) (RI_C 0)"
proof -
  let ?e = "RIAdd (RILeaf a) (RINeg (RILeaf a))"
  have l: "ri_mu Occurrence ?e [False] = {[False]}" by simp
  have r: "ri_mu Occurrence ?e [True] = {[True]}" by simp
  have expr: "ri_res_expr Occurrence ?e =
       RI_Plus (RI_X {[False]}) (RI_Minus (RI_X {[True]}))"
    unfolding ri_res_expr_def by (simp add: l r)
  have c: "ri_coeff (ri_res_expr Occurrence ?e) {#{[False]}#} = 1"
    unfolding expr by simp
  show ?thesis
  proof
    assume "ri_poly_eq (ri_res_expr Occurrence ?e) (RI_C 0)"
    then have eq: "\<forall>m. ri_coeff (ri_res_expr Occurrence ?e) m = ri_coeff (RI_C 0) m"
      unfolding ri_poly_eq_def .
    have at: "ri_coeff (ri_res_expr Occurrence ?e) {#{[False]}#} = ri_coeff (RI_C 0) {#{[False]}#}"
      by (rule spec[OF eq])
    have "ri_coeff (ri_res_expr Occurrence ?e) {#{[False]}#} = 0"
      using at by simp
    with c show False by simp
  qed
qed

lemma ri_sharing_zero_retains_resource:
  "ri_poly_eq (ri_res_expr Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a)))) (RI_C 0) \<and>
   ri_resources Sharing (RIAdd (RILeaf a) (RINeg (RILeaf a))) = {{[False],[True]}}"
  by (rule conjI[OF ri_sharing_cancel_poly ri_cancelling_shape_resources(2)])

lemma ri_dim_cancellation_example:
  "ri_dim_mul (ri_dim_base a) (ri_dim_mul (ri_dim_base b) (ri_dim_inv (ri_dim_base a))) = ri_dim_base b"
  by (rule ri_dim_ext) (simp add: algebra_simps)

end
