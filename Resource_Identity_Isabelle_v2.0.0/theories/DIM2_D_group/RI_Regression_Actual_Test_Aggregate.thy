theory RI_Regression_Actual_Test_Aggregate
  imports RI_One_Shot_Test_Exposure
begin

text \<open>Equal incidence sets do not license replacing an input by a
  different syntax during structural exposure. Even a cancelled leaf is
  retained by the exact public-input observation.\<close>
lemma ri_public_input_cancel_exact:
  fixes a :: ri_name
  shows "ri_public_input {a} (RIAdd (RILeaf a) (RINeg (RILeaf a))) =
      Some (RIAdd (RILeaf a) (RINeg (RILeaf a)))"
  unfolding ri_public_input_def ri_public_input_names_simps by simp

lemma ri_public_input_private_counted:
  fixes a :: ri_name and P :: "'d::fs ri_proc"
  assumes outside: "a \<notin> A"
  shows "ri_input_surface A (RIPVIn (RILeaf a) x P) {#None#}"
proof -
  have mark: "ri_public_input A (RILeaf a) = None"
    using outside unfolding ri_public_input_def ri_public_input_names_simps by simp
  show ?thesis by (rule ri_input_surface_vin_iff[THEN iffD2], simp only: mark)
qed

end
