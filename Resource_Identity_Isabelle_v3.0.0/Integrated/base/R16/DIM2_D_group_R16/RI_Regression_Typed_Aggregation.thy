theory RI_Regression_Typed_Aggregation
  imports RI_Typed_Aggregation
    RI_Poly_Resource_Examples
begin

text \<open>Regression: a non-injective reindexing merges monomials;
  the typed interpretation does not require injectivity.\<close>
lemma ri_reindex_cancel_example:
  fixes a b c :: ri_name
  shows "ri_poly_eq (ri_reindex (\<lambda>_. c)
     (RI_Plus (RI_X a) (RI_Minus (RI_X b)) :: (ri_name,int) ri_expr)) (RI_C 0)"
  unfolding ri_reindex.simps by (rule ri_poly_cancel)

lemma ri_literal_any_dimension:
  "ri_value_adm T (RI_C (0::real)) D"
  by (rule ri_value_adm.Lit)

lemma ri_zero_payload_adm:
  assumes dim: "ri_input_dim G e D"
  shows "ri_value_adm T (ri_aggregate k e (\<lambda>_. RI_C 0)) D"
proof (rule ri_aggregate_adm[OF dim])
  show "ri_payload_resources G T k e (\<lambda>_. RI_C 0)"
  proof (unfold ri_payload_resources_def, intro ballI)
    fix r assume r: "r \<in> ri_resources k e"
    have "r \<in> ri_mu k e ` ri_roles e" using r by (simp only: ri_mu_image)
    then obtain p where p: "p \<in> ri_roles e" and r_eq: "r = ri_mu k e p" by blast
    from ri_input_role_kind[OF dim p] obtain E where E: "G (ri_incidence e p) = Some (RIValueKind E)" by blast
    have kind: "G (ri_rho e r) = Some (RIValueKind E)"
      using E by (simp only: r_eq ri_rho_mu[OF p])
    have adm: "ri_value_adm T (RI_C 0) E" by (rule ri_value_adm.Lit)
    show "\<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm T ((\<lambda>_. RI_C 0) r) E"
      by (rule exI[of _ E], rule conjI[OF kind adm])
  qed
qed

end
