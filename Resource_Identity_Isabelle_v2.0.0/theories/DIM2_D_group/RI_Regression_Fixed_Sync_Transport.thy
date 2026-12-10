theory RI_Regression_Fixed_Sync_Transport
  imports RI_Fixed_Sync_Transport
    RI_Resource_Examples
begin

text \<open>Distinct syntax but equal presentation, including the resource
  carrier before cancellation or any name replacement.\<close>
lemma ri_double_neg_input_iso:
  "ri_input_iso k e k (RINeg (RINeg e))"
proof -
  let ?f = "RINeg (RINeg e)"
  have roles: "ri_roles ?f = ri_roles e" by (simp only: ri_roles_Neg)
  have inc: "ri_incidence ?f = ri_incidence e"
    by (rule ext) (simp only: ri_incidence_Neg)
  have carrier: "ri_resources k ?f = ri_resources k e"
    unfolding ri_resources_def roles inc by (rule refl)
  have rho: "ri_rho ?f = ri_rho e"
  proof (rule ext)
    fix C
    show "ri_rho ?f C = ri_rho e C" unfolding ri_rho_def inc by (rule refl)
  qed
  have mu: "ri_mu k ?f = ri_mu k e"
  proof (rule ext)
    fix p
    show "ri_mu k ?f p = ri_mu k e p" unfolding ri_mu_def roles inc by (rule refl)
  qed
  have expr: "ri_res_expr k ?f = RI_Minus (RI_Minus (ri_res_expr k e))"
    unfolding ri_res_expr_def mu ri_occ_Neg ri_reindex.simps by (rule refl)
  have poly: "ri_poly_eq (ri_res_expr k e) (ri_res_expr k ?f)"
    unfolding expr ri_poly_eq_eval_iff
    by (rule allI) simp
  show ?thesis
  proof (rule ri_pres_isoI[where h=id])
    show "bij_betw id (ri_resources k e) (ri_resources k ?f)"
      unfolding carrier by (simp add: bij_betw_def)
    show "\<forall>r\<in>ri_resources k e. ri_rho ?f (id r) = ri_rho e r"
    proof (rule ballI)
      fix r assume "r \<in> ri_resources k e"
      show "ri_rho ?f (id r) = ri_rho e r"
        unfolding rho id_apply by (rule refl)
    qed
    show "ri_poly_eq (ri_reindex id (ri_res_expr k e)) (ri_res_expr k ?f)"
      unfolding ri_reindex_id by (fact poly)
  qed
qed

text \<open>Both distinct old sharing resources really merge.  Nevertheless
  the isomorphism with a syntactically different input survives.\<close>
lemma ri_sharing_iso_after_actual_fusion:
  fixes a b d :: ri_name
    and e f :: ri_input
    and g :: "ri_name \<Rightarrow> ri_name"
  assumes ab: "a \<noteq> b"
  defines "e \<equiv> RIAdd (RILeaf a) (RILeaf b)"
    and "f \<equiv> RINeg (RINeg e)"
    and "g \<equiv> (\<lambda>_::ri_name. d)"
  shows "card (ri_resources Sharing e) = 2"
    and "card (ri_resources Sharing (ri_rename g e)) = 1"
    and "ri_input_iso Sharing (ri_rename g e) Sharing (ri_rename g f)"
    and "ri_move Sharing g e {[False]} = ri_move Sharing g e {[True]}"
proof -
  have old: "ri_resources Sharing e = {{[False]}, {[True]}}"
    unfolding e_def by (rule ri_two_sharing_distinct, rule ab)
  have re: "ri_rename g e = RIAdd (RILeaf d) (RILeaf d)"
    unfolding g_def e_def by simp
  have new: "ri_resources Sharing (ri_rename g e) = {{[False], [True]}}"
    unfolding re by (rule ri_two_sharing_merged)
  show "card (ri_resources Sharing e) = 2" unfolding old by simp
  show "card (ri_resources Sharing (ri_rename g e)) = 1" unfolding new by simp
  have iso: "ri_input_iso Sharing e Sharing f" unfolding f_def by (rule ri_double_neg_input_iso)
  show "ri_input_iso Sharing (ri_rename g e) Sharing (ri_rename g f)"
    by (rule ri_input_iso_mobility, rule iso)
  have l: "{[False]} \<in> ri_resources Sharing e" unfolding old by simp
  have r: "{[True]} \<in> ri_resources Sharing e" unfolding old by simp
  show "ri_move Sharing g e {[False]} = ri_move Sharing g e {[True]}"
    by (rule ri_move_sharing_kernel[OF l r, THEN iffD2]) (simp only: g_def)
qed

end
