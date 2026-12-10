theory RI_Integer_Test_Payload
  imports RI_Integer_Test_Data RI_Weak_Contextual_Equivalence
begin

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
