theory RI_RI2b2_Examples
  imports RI_Value_Equality RI_RI2b_Examples
begin

text \<open>Small regression tests exercising the real and integer instances
  of grid reflection and finite simultaneous separation.\<close>

lemma ri_coeff_const_singleton:
  fixes x :: 'v and c :: "'c::comm_ring_1"
  shows "ri_coeff (RI_C c) {#x#} = 0"
proof -
  have ne: "({#} :: 'v multiset) \<noteq> {#x#}" by simp
  show ?thesis
    by (simp add: ri_coeff_def ne)
qed

lemma ri_grid_real_example:
  fixes x :: ri_vvar
  shows "\<exists>z :: ri_vvar \<Rightarrow> int.
     ri_eval (\<lambda>a. of_int (z a)) (RI_Plus (RI_X x) (RI_C (1/2::real))) \<noteq> 0"
proof -
  let ?p = "RI_Plus (RI_X x) (RI_C (1/2::real))"
  have variable: "ri_coeff (RI_X x :: (ri_vvar,real) ri_expr) {#x#} = 1"
    by (simp only: ri_coeff_var if_True simp_thms)
  have const_coeff: "ri_coeff (RI_C (1/2::real)) {#x#} = 0"
    by (rule ri_coeff_const_singleton)
  have coeff: "ri_coeff ?p {#x#} = 1"
    proof -
      have sum: "ri_coeff ?p {#x#} =
          ri_coeff (RI_X x :: (ri_vvar,real) ri_expr) {#x#} +
          ri_coeff (RI_C (1/2::real)) {#x#}"
        by (rule ri_coeff_plus)
      have "ri_coeff ?p {#x#} = (1::real) + 0"
        by (rule sum[unfolded variable const_coeff])
      then show ?thesis by simp
    qed
  have nz: "\<not> ri_poly_eq ?p (RI_C 0)"
  proof (rule notI)
    assume eq: "ri_poly_eq ?p (RI_C 0)"
    have at: "ri_coeff ?p {#x#} = ri_coeff (RI_C (0::real)) {#x#}"
      by (rule spec[OF eq[unfolded ri_poly_eq_def]])
    have "(1::real) = 0"
      by (rule at[unfolded coeff ri_coeff_zero])
    then show False by (rule notE[OF one_neq_zero])
  qed
  show ?thesis by (rule ri_integer_grid_nonzero[OF nz])
qed

lemma ri_grid_two_differences:
  fixes x :: ri_role
  shows "\<exists>z :: ri_role \<Rightarrow> int.
      ri_eval (\<lambda>a. of_int (z a)) (RI_X x :: (ri_role,int) ri_expr) \<noteq> 0 \<and>
      ri_eval (\<lambda>a. of_int (z a)) (RI_X x :: (ri_role,int) ri_expr) \<noteq> 1"
proof -
  let ?p = "RI_X x :: (ri_role,int) ri_expr"
  let ?Q = "{RI_C 0, RI_C 1} :: (ri_role,int) ri_expr set"
  have fin: "finite ?Q" by (rule finite.insertI, rule finite.insertI, rule finite.emptyI)
  have coeff: "ri_coeff ?p {#x#} = 1" by (simp only: ri_coeff_var if_True simp_thms)
  have neq: "\<not> ri_poly_eq ?p q" if mem: "q \<in> ?Q" for q
  proof (rule notI)
    assume eq: "ri_poly_eq ?p q"
    have at: "ri_coeff ?p {#x#} = ri_coeff q {#x#}"
      by (rule spec[OF eq[unfolded ri_poly_eq_def]])
    have cases: "q = RI_C 0 \<or> q = RI_C 1"
      using mem by simp
    have zero: "ri_coeff q {#x#} = 0"
    proof (rule disjE[OF cases])
      assume c: "q = RI_C 0"
      show ?thesis unfolding c by (rule ri_coeff_const_singleton)
    next
      assume c: "q = RI_C 1"
      show ?thesis unfolding c by (rule ri_coeff_const_singleton)
    qed
    have "(1::int) = 0" by (rule at[unfolded coeff zero])
    then show False by (rule notE[OF one_neq_zero])
  qed
  from ri_grid_separate_family[OF fin neq] obtain z :: "ri_role \<Rightarrow> int" where
    sep: "\<forall>q\<in>?Q. ri_eval (\<lambda>a. of_int (z a)) ?p \<noteq> ri_eval (\<lambda>a. of_int (z a)) q"
    by (rule exE) assumption
  have zero: "(RI_C 0 :: (ri_role,int) ri_expr) \<in> ?Q" by (rule insertI1)
  have one: "(RI_C 1 :: (ri_role,int) ri_expr) \<in> ?Q" by (rule insertI2, rule insertI1)
  have ev0: "ri_eval (\<lambda>a. of_int (z a)) (RI_C 0 :: (ri_role,int) ri_expr) = 0"
    by (rule ri_eval.simps(2))
  have ev1: "ri_eval (\<lambda>a. of_int (z a)) (RI_C 1 :: (ri_role,int) ri_expr) = 1"
    by (rule ri_eval.simps(2))
  have nz: "ri_eval (\<lambda>a. of_int (z a)) ?p \<noteq> 0"
    by (rule bspec[OF sep zero, unfolded ev0])
  have no: "ri_eval (\<lambda>a. of_int (z a)) ?p \<noteq> 1"
    by (rule bspec[OF sep one, unfolded ev1])
  have both: "ri_eval (\<lambda>a. of_int (z a)) ?p \<noteq> 0 \<and>
      ri_eval (\<lambda>a. of_int (z a)) ?p \<noteq> 1"
    by (rule conjI[OF nz no])
  show ?thesis by (rule exI[of _ z], rule both)
qed

lemma ri_real_subst_cancel_example:
  fixes a :: ri_role and v :: ri_value_expression
  shows "ri_poly_eq (ri_subst_expr (\<lambda>_. v) of_int
    (RI_Plus (RI_X a) (RI_Minus (RI_X a)) :: (ri_role,int) ri_expr)) (RI_C 0)"
proof -
  have eq: "ri_poly_eq (RI_Plus (RI_X a) (RI_Minus (RI_X a)) :: (ri_role,int) ri_expr) (RI_C 0)"
    by (rule ri_poly_cancel)
  have subst_eq: "ri_poly_eq (ri_subst_expr (\<lambda>_. v) of_int
       (RI_Plus (RI_X a) (RI_Minus (RI_X a)) :: (ri_role,int) ri_expr))
       (ri_subst_expr (\<lambda>_. v) of_int (RI_C (0::int) :: (ri_role,int) ri_expr))"
    by (rule ri_poly_eq_int_real_subst[OF eq, where s = "\<lambda>_::ri_role. v"])
  have const: "ri_subst_expr (\<lambda>_. v) of_int (RI_C (0::int) :: (ri_role,int) ri_expr) = RI_C 0"
    by (simp only: ri_subst_expr.simps(2) of_int_0)
  show ?thesis by (rule subst_eq[unfolded const])
qed

end
