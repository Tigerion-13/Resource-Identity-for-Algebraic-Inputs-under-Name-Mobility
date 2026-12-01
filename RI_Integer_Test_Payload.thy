theory RI_Integer_Test_Payload
  imports RI_Finite_Test_Separation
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

lemma ri_model_vsync_witness:
  assumes m: "ri_input_models k e Os subj z c"
    and dim: "ri_input_dim G e D" and ft: "finite (dom T)"
    and fresh: "x \<notin> dom T" and wf: "ri_proc_wf G (T(x := Some D)) P"
  obtains i rs Q where
    "inj_on i (ri_resources k e)" "i ` ri_resources k e \<subseteq> Os"
    "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    "ri_provider_enum k e rs"
    "ri_closed_eval (ri_aggregate k e (\<lambda>r. RI_C (of_int (z (i r))))) = of_int c"
    "ri_proc_subst G (T(x := Some D)) G T id
      (RI_X(x := ri_aggregate k e (\<lambda>r. RI_C (of_int (z (i r)))))) P Q"
    "ri_prim k G T (RIPPar (ri_provider_list e (\<lambda>r. RI_C (of_int (z (i r)))) rs) (RIPVIn e x P)) Q"
proof -
  from m obtain i where inj: "inj_on i (ri_resources k e)" and img: "i ` ri_resources k e \<subseteq> Os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and ev: "ri_eval (z \<circ> i) (ri_res_expr k e) = c"
    unfolding ri_pres_models_def by (elim exE conjE)
  let ?u = "\<lambda>r. RI_C (of_int (z (i r))) :: ri_value_expression"
  obtain rs where en: "ri_provider_enum k e rs"
    using ri_provider_enum_exists[of k e] by (elim exE)
  have eval: "ri_closed_eval (ri_aggregate k e ?u) = of_int c"
  proof -
    have a: "ri_closed_eval (ri_aggregate k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))) = of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
      by (rule ri_integer_aggregate_eval)
    show ?thesis by (fact a[unfolded ev comp_apply])
  qed
  have pay: "ri_payload_resources G T k e ?u"
  proof -
    have a: "ri_payload_resources G T k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))"
      by (rule ri_integer_resource_payload, rule dim)
    show ?thesis by (fact a[unfolded comp_apply])
  qed
  have adm: "ri_value_adm T (ri_aggregate k e ?u) D" by (rule ri_aggregate_adm[OF dim pay])
  obtain Q where sub: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e ?u)) P Q"
    using ri_proc_value_receive[OF wf ft fresh adm] by (elim exE conjE)
  have step: "ri_prim k G T (RIPPar (ri_provider_list e ?u rs) (RIPVIn e x P)) Q"
    by (rule ri_prim.VSync[OF en pay dim fresh sub])
  show thesis by (rule that[where i=i and rs=rs and Q=Q], rule inj, rule img, rule inc, rule en, rule eval, rule sub, rule step)
qed

end
