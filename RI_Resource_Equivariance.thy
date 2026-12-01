theory RI_Resource_Equivariance
  imports RI_Reduction_Exposure
begin

text \<open>Resource indices are sets of role paths, not names. A permutation
  leaves the actual class sets and the enumeration unchanged, in both
  disciplines. It transports their incidence and their payloads. No
  such assertion is made for a noninjective name map in Sharing.\<close>

lemma ri_perm_name_inj_on:
  "inj_on (\<lambda>a::ri_name. p \<bullet> a) S"
proof (rule inj_onI)
  fix a b :: ri_name
  assume "a \<in> S" "b \<in> S" and eq: "p \<bullet> a = p \<bullet> b"
  have "(-p) \<bullet> (p \<bullet> a) = (-p) \<bullet> (p \<bullet> b)"
    by (simp only: eq)
  then show "a = b" by (simp only: permute_minus_cancel)
qed

lemma ri_mu_perm_input:
  assumes r: "r \<in> ri_roles e"
  shows "ri_mu k (p \<bullet> e) r = ri_mu k e r"
proof -
  have h: "ri_mu k (ri_rename (\<lambda>a. p \<bullet> a) e) r = ri_mu k e r"
    by (rule ri_mu_chart, rule ri_perm_name_inj_on, rule r)
  show ?thesis by (rule h[unfolded ri_rename_permutation])
qed

lemma ri_resources_perm_input:
  "ri_resources k (p \<bullet> e) = ri_resources k e"
proof -
  have h: "ri_resources k (ri_rename (\<lambda>a. p \<bullet> a) e) = ri_resources k e"
    by (rule ri_resources_chart, rule ri_perm_name_inj_on)
  show ?thesis by (rule h[unfolded ri_rename_permutation])
qed

lemma ri_roles_perm_input:
  "ri_roles (p \<bullet> e) = ri_roles e"
  using ri_roles_mobility[where g="\<lambda>a. p \<bullet> a" and e=e]
  by (simp only: ri_rename_permutation)

lemma ri_incidence_perm_input:
  assumes r: "r \<in> ri_roles e"
  shows "ri_incidence (p \<bullet> e) r = p \<bullet> ri_incidence e r"
proof -
  have h: "ri_incidence (ri_rename (\<lambda>a. p \<bullet> a) e) r = p \<bullet> ri_incidence e r"
    by (rule ri_incidence_mobility, rule r)
  show ?thesis by (rule h[unfolded ri_rename_permutation])
qed

lemma ri_rho_perm_input:
  assumes mem: "r \<in> ri_resources k e"
  shows "ri_rho (p \<bullet> e) r = p \<bullet> ri_rho e r"
proof -
  have "r \<in> ri_mu k e ` ri_roles e" using mem by (simp only: ri_mu_image)
  then obtain t where t: "t \<in> ri_roles e" and r: "r = ri_mu k e t"
    by (elim imageE) auto
  have tp: "t \<in> ri_roles (p \<bullet> e)" unfolding ri_roles_perm_input by (rule t)
  have mu: "ri_mu k (p \<bullet> e) t = ri_mu k e t" by (rule ri_mu_perm_input, rule t)
  have lhs: "ri_rho (p \<bullet> e) r = ri_incidence (p \<bullet> e) t"
    using ri_rho_mu[OF tp, where k=k] by (simp only: mu r)
  have rhs: "ri_rho e r = ri_incidence e t"
    unfolding r by (rule ri_rho_mu, rule t)
  show ?thesis unfolding lhs rhs by (rule ri_incidence_perm_input, rule t)
qed

lemma ri_res_expr_perm_input:
  "ri_res_expr k (p \<bullet> e) = ri_res_expr k e"
proof -
  have occ: "ri_occ_expr (p \<bullet> e) = ri_occ_expr e"
    using ri_occ_rename[where g="\<lambda>a. p \<bullet> a" and e=e]
    by (simp only: ri_rename_permutation)
  show ?thesis unfolding ri_res_expr_def occ
  proof (rule ri_reindex_cong)
    fix r assume "r \<in> ri_expr_vars (ri_occ_expr e)"
    then have "r \<in> ri_roles e" by (simp only: ri_occ_vars)
    then show "ri_mu k (p \<bullet> e) r = ri_mu k e r" by (rule ri_mu_perm_input)
  qed
qed

lemma ri_payload_expr_perm:
  fixes u :: "'a \<Rightarrow> ri_value_expression"
    and E :: "('a,int) ri_expr"
  shows "ri_subst_expr (\<lambda>r. p \<bullet> u r) (of_int :: int \<Rightarrow> real) E =
    p \<bullet> ri_subst_expr u (of_int :: int \<Rightarrow> real) E"
  by (induction E) (simp_all only: ri_subst_expr.simps ri_expr_perm)

lemma ri_aggregate_perm:
  "ri_aggregate k (p \<bullet> e) (\<lambda>r. p \<bullet> u r) = p \<bullet> ri_aggregate k e u"
  unfolding ri_aggregate_polynomial ri_res_expr_perm_input
  by (rule ri_payload_expr_perm)

lemma ri_provider_enum_perm:
  "ri_provider_enum k (p \<bullet> e) rs \<longleftrightarrow> ri_provider_enum k e rs"
  unfolding ri_provider_enum_def ri_resources_perm_input by (rule refl)

lemma ri_payload_resources_perm:
  assumes ft: "finite (dom T)" and pay: "ri_payload_resources G T k e u"
  shows "ri_payload_resources (p \<bullet> G) (p \<bullet> T) k (p \<bullet> e) (\<lambda>r. p \<bullet> u r)"
proof (unfold ri_payload_resources_def, intro ballI)
  fix r assume rp: "r \<in> ri_resources k (p \<bullet> e)"
  have r: "r \<in> ri_resources k e" using rp by (simp only: ri_resources_perm_input)
  obtain D where d: "G (ri_rho e r) = Some (RIValueKind D)" and a: "ri_value_adm T (u r) D"
    using pay r unfolding ri_payload_resources_def by auto
  have rho: "ri_rho (p \<bullet> e) r = p \<bullet> ri_rho e r" by (rule ri_rho_perm_input, rule r)
  have dp: "(p \<bullet> G) (ri_rho (p \<bullet> e) r) = Some (RIValueKind D)"
    unfolding rho by (rule ri_ctx_decl_perm, rule d)
  have ap: "ri_value_adm (p \<bullet> T) (p \<bullet> u r) D"
    by (rule ri_value_adm_perm_forward, rule ft, rule a)
  show "\<exists>E. (p \<bullet> G) (ri_rho (p \<bullet> e) r) = Some (RIValueKind E) \<and>
      ri_value_adm (p \<bullet> T) (p \<bullet> u r) E"
    by (rule exI[where x=D], rule conjI, rule dp, rule ap)
qed

lemma ri_provider_list_perm:
  assumes sub: "set rs \<subseteq> ri_resources k e"
  shows "ri_provider_list (p \<bullet> e) (\<lambda>r. p \<bullet> u r) rs =
    p \<bullet> (ri_provider_list e u rs :: 'd::fs ri_proc)"
  using sub
proof (induction rs)
  case Nil
  show ?case by (simp only: ri_provider_list.simps ri_proc.perm_simps)
next
  case (Cons r rs)
  have mem: "r \<in> ri_resources k e" using Cons.prems by simp
  have tail: "set rs \<subseteq> ri_resources k e" using Cons.prems by simp
  have rho: "ri_rho (p \<bullet> e) r = p \<bullet> ri_rho e r" by (rule ri_rho_perm_input, rule mem)
  note rest = Cons.IH[OF tail]
  show ?case by (simp only: ri_provider_list.simps ri_proc.perm_simps rho rest)
qed

end
