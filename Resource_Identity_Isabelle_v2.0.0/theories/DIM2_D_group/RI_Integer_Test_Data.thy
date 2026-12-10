theory RI_Integer_Test_Data
  imports RI_Finite_Test_Separation RI_Typed_Aggregation
begin

text \<open>Bridge from the finite algebraic test to the existing V-Sync
  rule. This does not yet account for the unused providers, the success
  guard, or the operational converse.\<close>

lemma ri_input_names_typed:
  assumes d: "ri_input_dim G e D"
  shows "ri_input_names e \<subseteq> dom G"
proof (rule subsetI)
  fix a assume a: "a \<in> ri_input_names e"
  from a obtain r where r: "r \<in> ri_roles e" and ar: "a = ri_incidence e r"
    unfolding ri_input_names_def by (elim imageE) simp
  from ri_input_role_kind[OF d r] obtain E where decl: "G (ri_incidence e r) = Some (RIValueKind E)"
    by (rule exE) assumption
  show "a \<in> dom G" unfolding ar dom_def using decl by simp
qed

lemma ri_typed_input_finite_separation:
  assumes e: "ri_input_dim G e D" and f: "ri_input_dim G f D"
    and ea: "ri_input_names e \<subseteq> A" and fa: "ri_input_names f \<subseteq> A"
    and base: "\<forall>a\<in>A. \<exists>E. G a = Some (RIValueKind E)" and fin: "finite A" and fg: "finite (dom G)"
  shows "ri_input_iso k e k f \<longleftrightarrow>
    (\<forall>(Os :: ri_role set set) subj z c. ri_test_valid A Os subj \<longrightarrow>
      (ri_input_models k e Os subj z c \<longleftrightarrow> ri_input_models k f Os subj z c))"
  by (rule ri_input_finite_separation[OF ea fa])

lemma ri_integer_resource_payload:
  fixes z :: "ri_role set \<Rightarrow> int"
  assumes dim: "ri_input_dim G e D"
  shows "ri_payload_resources G T k e (\<lambda>r. RI_C (of_int (z r)))"
  unfolding ri_payload_resources_def
proof (rule ballI)
  fix r assume r: "r \<in> ri_resources k e"
  have mem: "r \<in> ri_mu k e ` ri_roles e" using r by (simp only: ri_mu_image)
  from mem obtain p where p: "p \<in> ri_roles e" and r': "r = ri_mu k e p"
    by (elim imageE) simp
  from ri_input_role_kind[OF dim p] obtain E where decl: "G (ri_incidence e p) = Some (RIValueKind E)"
    by (rule exE) assumption
  have d: "G (ri_rho e r) = Some (RIValueKind E)" unfolding r' ri_rho_mu[OF p] by (fact decl)
  have adm: "ri_value_adm T (RI_C (of_int (z r))) E" by (rule ri_value_adm.Lit)
  show "\<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm T (RI_C (of_int (z r))) E"
    by (rule exI[where x=E], rule conjI[OF d adm])
qed

lemma ri_integer_literal_subst_eval:
  fixes p :: "('a,int) ri_expr" and u :: "'a \<Rightarrow> int" and w :: "'b \<Rightarrow> real"
  shows "ri_eval w (ri_subst_expr (\<lambda>r. RI_C (of_int (u r))) of_int p) = of_int (ri_eval u p)"
  by (induction p) (simp_all only: ri_eval.simps ri_subst_expr.simps of_int_add of_int_mult of_int_minus)

lemma ri_integer_literal_subst_closed:
  fixes p :: "('a,int) ri_expr" and u :: "'a \<Rightarrow> int"
  shows "ri_expr_vars (ri_subst_expr (\<lambda>r. RI_C (of_int (u r)) :: ('b,real) ri_expr) of_int p) = {}"
  by (induction p) (simp_all only: ri_expr_vars.simps ri_subst_expr.simps Un_empty_left)

lemma ri_integer_aggregate_eval:
  fixes z :: "ri_role set \<Rightarrow> int"
  shows "ri_closed_eval (ri_aggregate k e (\<lambda>r. RI_C (of_int (z r)))) = of_int (ri_eval z (ri_res_expr k e))"
  unfolding ri_closed_eval_def ri_aggregate_polynomial by (rule ri_integer_literal_subst_eval)

lemma ri_integer_aggregate_closed:
  fixes z :: "ri_role set \<Rightarrow> int"
  shows "ri_expr_vars (ri_aggregate k e (\<lambda>r. RI_C (of_int (z r)))) = {}"
  unfolding ri_aggregate_polynomial by (rule ri_integer_literal_subst_closed)

end
