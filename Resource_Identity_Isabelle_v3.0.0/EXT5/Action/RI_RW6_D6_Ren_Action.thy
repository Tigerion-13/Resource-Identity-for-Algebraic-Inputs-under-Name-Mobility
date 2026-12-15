theory RI_RW6_D6_Ren_Action
  imports "RI_RW6_D5_T2.RI_RW6_D5_T2"
begin

text \<open>Only the actual constant-free RI input grammar is used. Maps here
are arbitrary HOL name maps; finite-change maps will be selected separately.
No process-substitution law is assumed.\<close>

lemma d6_names_Leaf [simp]: "ri_input_names (RILeaf a) = {a}"
  by (simp only: rw6_name_poly_vars[symmetric] rw6_name_poly_leaf ri_expr_vars.simps)
lemma d6_names_Add [simp]: "ri_input_names (RIAdd e f) = ri_input_names e \<union> ri_input_names f"
  by (simp only: rw6_name_poly_vars[symmetric] rw6_name_poly_add ri_expr_vars.simps)
lemma d6_names_Mul [simp]: "ri_input_names (RIMul e f) = ri_input_names e \<union> ri_input_names f"
  by (simp only: rw6_name_poly_vars[symmetric] rw6_name_poly_mul ri_expr_vars.simps)
lemma d6_names_Neg [simp]: "ri_input_names (RINeg e) = ri_input_names e"
  by (simp only: rw6_name_poly_vars[symmetric] rw6_name_poly_neg ri_expr_vars.simps)

lemma d6_rename_identity: "ri_rename id e = e"
  by (nominal_induct e rule: ri_input.strong_induct)
     (simp_all add: ri_rename_Leaf ri_rename_Add ri_rename_Mul ri_rename_Neg)

lemma d6_rename_composition:
  fixes g h :: "ri_name \<Rightarrow> ri_name"
  shows "ri_rename h (ri_rename g e) = ri_rename (h \<circ> g) e"
  by (nominal_induct e rule: ri_input.strong_induct)
     (simp_all add: ri_rename_Leaf ri_rename_Add ri_rename_Mul ri_rename_Neg comp_apply)

lemma d6_rename_agreement:
  fixes g h :: "ri_name \<Rightarrow> ri_name"
  assumes agree: "\<forall>a\<in>ri_input_names e. g a = h a"
  shows "ri_rename g e = ri_rename h e"
  using agree
  by (nominal_induct e rule: ri_input.strong_induct)
     (auto simp: ri_rename_Leaf ri_rename_Add ri_rename_Mul ri_rename_Neg)

lemma d6_names_image:
  fixes g :: "ri_name \<Rightarrow> ri_name"
  shows "ri_input_names (ri_rename g e) = g ` ri_input_names e"
  by (nominal_induct e rule: ri_input.strong_induct)
     (simp_all add: ri_rename_Leaf ri_rename_Add ri_rename_Mul ri_rename_Neg image_Un)

lemma d6_roles_image: "ri_roles (ri_rename g e) = ri_roles e"
proof -
  have "ri_expr_vars (ri_occ_expr (ri_rename g e)) = ri_expr_vars (ri_occ_expr e)"
    by (simp only: ri_occ_rename)
  then show ?thesis by (simp only: ri_occ_vars)
qed

lemma d6_occ_resources:
  "ri_resources Occurrence (ri_rename g e) = ri_resources Occurrence e"
proof -
  have eq: "ri_mu Occurrence (ri_rename g e) ` ri_roles e = ri_mu Occurrence e ` ri_roles e"
  proof (rule image_cong[OF refl])
    fix r assume "r \<in> ri_roles e"
    then show "ri_mu Occurrence (ri_rename g e) r = ri_mu Occurrence e r"
      by (rule ri_mu_occ_mobility)
  qed
  have "ri_resources Occurrence (ri_rename g e) = ri_mu Occurrence (ri_rename g e) ` ri_roles (ri_rename g e)"
    by (rule ri_mu_image[symmetric])
  also have "... = ri_mu Occurrence e ` ri_roles e" by (simp only: d6_roles_image eq)
  also have "... = ri_resources Occurrence e" by (rule ri_mu_image)
  finally show ?thesis .
qed

lemma d6_occ_resource_poly:
  "ri_res_expr Occurrence (ri_rename g e) = ri_res_expr Occurrence e"
  unfolding ri_res_expr_def ri_occ_rename
proof (rule ri_reindex_cong)
  fix r assume "r \<in> ri_expr_vars (ri_occ_expr e)"
  then have "r \<in> ri_roles e" by (simp only: ri_occ_vars)
  then show "ri_mu Occurrence (ri_rename g e) r = ri_mu Occurrence e r"
    by (rule ri_mu_occ_mobility)
qed


lemma d6_occ_resource_incidence:
  assumes mem: "C \<in> ri_resources Occurrence e"
  shows "ri_rho (ri_rename g e) C = g (ri_rho e C)"
proof -
  obtain r where r: "r \<in> ri_roles e" and C: "C = ri_mu Occurrence e r"
    using mem ri_mu_image[of Occurrence e] by blast
  have move: "ri_move Occurrence g e (ri_mu Occurrence e r) = ri_mu Occurrence (ri_rename g e) r"
    by (rule ri_move_mu[OF r])
  have eq: "ri_mu Occurrence (ri_rename g e) r = ri_mu Occurrence e r"
    by (rule ri_mu_occ_mobility[OF r])
  have fixed: "ri_move Occurrence g e C = C"
    by (simp only: C move eq)
  have inc: "ri_rho (ri_rename g e) (ri_move Occurrence g e C) = g (ri_rho e C)"
    by (rule ri_move_incidence[OF mem])
  show ?thesis using inc by (simp only: fixed)
qed

lemma d6_sharing_carrier_image:
  "bij_betw (ri_rho (ri_rename g e)) (ri_resources Sharing (ri_rename g e)) (g ` ri_input_names e)"
  by (simp only: d6_names_image[symmetric], rule ri_sharing_bij)

lemma d6_name_poly_rename:
  "rw6_name_poly (ri_rename g e) = ri_reindex g (rw6_name_poly e)"
  unfolding rw6_name_poly_def ri_occ_rename ri_reindex_comp
proof (rule ri_reindex_cong)
  fix r assume "r \<in> ri_expr_vars (ri_occ_expr e)"
  then have mem: "r \<in> ri_roles e" by (simp only: ri_occ_vars)
  show "ri_incidence (ri_rename g e) r = (g \<circ> ri_incidence e) r"
    unfolding comp_apply by (rule ri_incidence_mobility[OF mem])
qed

lemma d6_role_iso_rename:
  assumes iso: "rw3_role_iso e f"
  shows "rw3_role_iso (ri_rename g e) (ri_rename g f)"
proof -
  obtain h where bij: "bij_betw h (ri_roles e) (ri_roles f)"
    and inc: "\<forall>r\<in>ri_roles e. ri_incidence f (h r) = ri_incidence e r"
    and poly: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
    using iso unfolding ri_pres_iso_def by (elim exE conjE)
  show ?thesis
  proof (rule ri_pres_isoI[where h=h])
    show "bij_betw h (ri_roles (ri_rename g e)) (ri_roles (ri_rename g f))"
      using bij by (simp only: d6_roles_image)
    show "\<forall>r\<in>ri_roles (ri_rename g e). ri_incidence (ri_rename g f) (h r) = ri_incidence (ri_rename g e) r"
    proof (rule ballI)
      fix r assume mem: "r \<in> ri_roles (ri_rename g e)"
      have r: "r \<in> ri_roles e" using mem by (simp only: d6_roles_image)
      have hr: "h r \<in> ri_roles f" using bij r unfolding bij_betw_def by auto
      have left: "ri_incidence (ri_rename g f) (h r) = g (ri_incidence f (h r))"
        by (rule ri_incidence_mobility[OF hr])
      have right: "ri_incidence (ri_rename g e) r = g (ri_incidence e r)"
        by (rule ri_incidence_mobility[OF r])
      show "ri_incidence (ri_rename g f) (h r) = ri_incidence (ri_rename g e) r"
        using bspec[OF inc r] by (simp only: left right)
    qed
    show "ri_poly_eq (ri_reindex h (ri_occ_expr (ri_rename g e))) (ri_occ_expr (ri_rename g f))"
      using poly by (simp only: ri_occ_rename)
  qed
qed

lemma d6_iso_rename:
  assumes iso: "ri_input_iso k e k f"
  shows "ri_input_iso k (ri_rename g e) k (ri_rename g f)"
proof (cases k)
  case Occurrence
  have old: "ri_input_iso Occurrence e Occurrence f" using iso by (simp only: Occurrence)
  have role: "rw3_role_iso e f" by (rule rw3_role_iso_iff[THEN iffD2], rule old)
  have new: "rw3_role_iso (ri_rename g e) (ri_rename g f)" by (rule d6_role_iso_rename[OF role])
  have "ri_input_iso Occurrence (ri_rename g e) Occurrence (ri_rename g f)"
    by (rule rw3_role_iso_iff[THEN iffD1], rule new)
  then show ?thesis by (simp only: Occurrence)
next
  case Sharing
  have old: "ri_input_iso Sharing e Sharing f" using iso by (simp only: Sharing)
  have pair: "ri_input_names e = ri_input_names f \<and> ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)"
    by (rule rw6_sharing_iso_iff_names_poly[THEN iffD1], rule old)
  have names: "ri_input_names (ri_rename g e) = ri_input_names (ri_rename g f)"
    using conjunct1[OF pair] by (simp only: d6_names_image)
  have poly: "ri_poly_eq (ri_reindex g (rw6_name_poly e)) (ri_reindex g (rw6_name_poly f))"
    by (rule rw6_int_poly_reindex_preserves, rule conjunct2[OF pair])
  have "ri_input_iso Sharing (ri_rename g e) Sharing (ri_rename g f)"
    proof (rule rw6_sharing_iso_iff_names_poly[THEN iffD2], rule conjI)
      show "ri_input_names (ri_rename g e) = ri_input_names (ri_rename g f)" by (fact names)
      show "ri_poly_eq (rw6_name_poly (ri_rename g e)) (rw6_name_poly (ri_rename g f))"
        using poly by (simp only: d6_name_poly_rename)
    qed
  then show ?thesis by (simp only: Sharing)
qed

lemma d6_iso_names:
  assumes iso: "ri_input_iso k e k f"
  shows "ri_input_names e = ri_input_names f"
proof -
  obtain h where bij: "bij_betw h (ri_resources k e) (ri_resources k f)"
    and inc: "\<forall>r\<in>ri_resources k e. ri_rho f (h r) = ri_rho e r"
    using iso unfolding ri_pres_iso_def by (elim exE conjE)
  have img: "h ` ri_resources k e = ri_resources k f"
    using bij unfolding bij_betw_def by (rule conjunct2)
  have nested: "ri_rho f ` (h ` ri_resources k e) = (ri_rho f \<circ> h) ` ri_resources k e"
    by (simp only: image_image comp_def)
  have "ri_rho e ` ri_resources k e = (ri_rho f \<circ> h) ` ri_resources k e"
  proof (rule image_cong[OF refl])
    fix r assume r: "r \<in> ri_resources k e"
    show "ri_rho e r = (ri_rho f \<circ> h) r"
      unfolding comp_apply by (rule bspec[OF inc r, symmetric])
  qed
  also have "... = ri_rho f ` (h ` ri_resources k e)" by (rule nested[symmetric])
  also have "... = ri_rho f ` ri_resources k f" by (simp only: img)
  finally show ?thesis by (simp only: ri_rho_image)
qed

end
