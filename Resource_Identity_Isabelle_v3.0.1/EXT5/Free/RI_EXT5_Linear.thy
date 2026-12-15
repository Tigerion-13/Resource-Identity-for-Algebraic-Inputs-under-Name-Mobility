theory RI_EXT5_Linear
  imports RI_EXT5_Finite_Names
begin

text \<open>Linear means injective leaf incidence, not a degree-one polynomial.
The role carrier and the occurrence polynomial are kept exactly.\<close>

definition ri_ext_linear :: "ri_input \<Rightarrow> bool" where
  "ri_ext_linear e \<longleftrightarrow> inj_on (ri_incidence e) (ri_roles e)"

lemma ri_ext_role_labels_all:
  "\<forall>l :: ri_role \<Rightarrow> ri_name. \<exists>f. ri_roles f = ri_roles e \<and> ri_occ_expr f = ri_occ_expr e \<and>
    (\<forall>r\<in>ri_roles e. ri_incidence f r = l r)"
proof (nominal_induct e rule: ri_input.strong_induct)
  case (RILeaf a)
  show ?case
  proof (rule allI)
    fix l :: "ri_role \<Rightarrow> ri_name"
    show "\<exists>u. ri_roles u = ri_roles (RILeaf a) \<and> ri_occ_expr u = ri_occ_expr (RILeaf a) \<and>
        (\<forall>r\<in>ri_roles (RILeaf a). ri_incidence u r = l r)" by (rule exI[where x="RILeaf (l [])"], simp)
  qed
next
  case (RIAdd e f)
  show ?case
  proof (rule allI)
    fix l :: "ri_role \<Rightarrow> ri_name"
    have eex: "\<exists>u. ri_roles u = ri_roles e \<and> ri_occ_expr u = ri_occ_expr e \<and>
        (\<forall>r\<in>ri_roles e. ri_incidence u r = (\<lambda>r. l (False # r)) r)"
      by (rule RIAdd.hyps(1)[THEN spec[where x="\<lambda>r. l (False # r)"]])
    from eex obtain e' where er: "ri_roles e' = ri_roles e" and ep: "ri_occ_expr e' = ri_occ_expr e"
      and ei: "\<forall>r\<in>ri_roles e. ri_incidence e' r = l (False # r)" by (elim exE conjE)
    have fex: "\<exists>u. ri_roles u = ri_roles f \<and> ri_occ_expr u = ri_occ_expr f \<and>
        (\<forall>r\<in>ri_roles f. ri_incidence u r = (\<lambda>r. l (True # r)) r)"
      by (rule RIAdd.hyps(2)[THEN spec[where x="\<lambda>r. l (True # r)"]])
    from fex obtain f' where fr: "ri_roles f' = ri_roles f" and fp: "ri_occ_expr f' = ri_occ_expr f"
      and fi: "\<forall>r\<in>ri_roles f. ri_incidence f' r = l (True # r)" by (elim exE conjE)
    show "\<exists>u. ri_roles u = ri_roles (RIAdd e f) \<and> ri_occ_expr u = ri_occ_expr (RIAdd e f) \<and>
        (\<forall>r\<in>ri_roles (RIAdd e f). ri_incidence u r = l r)"
    proof (rule exI[where x="RIAdd e' f'"], intro conjI)
      show "ri_roles (RIAdd e' f') = ri_roles (RIAdd e f)" by (simp only: ri_roles_Add er fr)
      show "ri_occ_expr (RIAdd e' f') = ri_occ_expr (RIAdd e f)" by (simp only: ri_occ_Add ep fp)
      show "\<forall>r\<in>ri_roles (RIAdd e f). ri_incidence (RIAdd e' f') r = l r"
        using ei fi by (auto simp: ri_roles_Add er fr ri_incidence_Add_left ri_incidence_Add_right)
    qed
  qed
next
  case (RIMul e f)
  show ?case
  proof (rule allI)
    fix l :: "ri_role \<Rightarrow> ri_name"
    have eex: "\<exists>u. ri_roles u = ri_roles e \<and> ri_occ_expr u = ri_occ_expr e \<and>
        (\<forall>r\<in>ri_roles e. ri_incidence u r = (\<lambda>r. l (False # r)) r)"
      by (rule RIMul.hyps(1)[THEN spec[where x="\<lambda>r. l (False # r)"]])
    from eex obtain e' where er: "ri_roles e' = ri_roles e" and ep: "ri_occ_expr e' = ri_occ_expr e"
      and ei: "\<forall>r\<in>ri_roles e. ri_incidence e' r = l (False # r)" by (elim exE conjE)
    have fex: "\<exists>u. ri_roles u = ri_roles f \<and> ri_occ_expr u = ri_occ_expr f \<and>
        (\<forall>r\<in>ri_roles f. ri_incidence u r = (\<lambda>r. l (True # r)) r)"
      by (rule RIMul.hyps(2)[THEN spec[where x="\<lambda>r. l (True # r)"]])
    from fex obtain f' where fr: "ri_roles f' = ri_roles f" and fp: "ri_occ_expr f' = ri_occ_expr f"
      and fi: "\<forall>r\<in>ri_roles f. ri_incidence f' r = l (True # r)" by (elim exE conjE)
    show "\<exists>u. ri_roles u = ri_roles (RIMul e f) \<and> ri_occ_expr u = ri_occ_expr (RIMul e f) \<and>
        (\<forall>r\<in>ri_roles (RIMul e f). ri_incidence u r = l r)"
    proof (rule exI[where x="RIMul e' f'"], intro conjI)
      show "ri_roles (RIMul e' f') = ri_roles (RIMul e f)" by (simp only: ri_roles_Mul er fr)
      show "ri_occ_expr (RIMul e' f') = ri_occ_expr (RIMul e f)" by (simp only: ri_occ_Mul ep fp)
      show "\<forall>r\<in>ri_roles (RIMul e f). ri_incidence (RIMul e' f') r = l r"
        using ei fi by (auto simp: ri_roles_Mul er fr ri_incidence_Mul_left ri_incidence_Mul_right)
    qed
  qed
next
  case (RINeg e)
  show ?case
  proof (rule allI)
    fix l :: "ri_role \<Rightarrow> ri_name"
    have ex: "\<exists>u. ri_roles u = ri_roles e \<and> ri_occ_expr u = ri_occ_expr e \<and>
        (\<forall>r\<in>ri_roles e. ri_incidence u r = l r)" by (rule RINeg.hyps[THEN spec[where x=l]])
    from ex obtain f where fr: "ri_roles f = ri_roles e" and fp: "ri_occ_expr f = ri_occ_expr e"
      and fi: "\<forall>r\<in>ri_roles e. ri_incidence f r = l r" by (elim exE conjE)
    show "\<exists>u. ri_roles u = ri_roles (RINeg e) \<and> ri_occ_expr u = ri_occ_expr (RINeg e) \<and>
        (\<forall>r\<in>ri_roles (RINeg e). ri_incidence u r = l r)"
    proof (rule exI[where x="RINeg f"], intro conjI)
      show "ri_roles (RINeg f) = ri_roles (RINeg e)" by (simp only: ri_roles_Neg fr)
      show "ri_occ_expr (RINeg f) = ri_occ_expr (RINeg e)" by (simp only: ri_occ_Neg fp)
      show "\<forall>r\<in>ri_roles (RINeg e). ri_incidence (RINeg f) r = l r"
        unfolding ri_roles_Neg ri_incidence_Neg by (fact fi)
    qed
  qed
qed

lemma ri_ext_role_labels:
  fixes l :: "ri_role \<Rightarrow> ri_name"
  shows "\<exists>f. ri_roles f = ri_roles e \<and> ri_occ_expr f = ri_occ_expr e \<and>
    (\<forall>r\<in>ri_roles e. ri_incidence f r = l r)"
  by (rule ri_ext_role_labels_all[THEN spec[where x=l]])

lemma ri_ext_linear_bij:
  assumes lin: "ri_ext_linear e"
  shows "bij_betw (ri_incidence e) (ri_roles e) (ri_input_names e)"
  using lin unfolding ri_ext_linear_def bij_betw_def ri_input_names_def by simp

lemma ri_ext_linear_iso:
  assumes lin: "ri_ext_linear e" and iso: "ri_input_iso Occurrence e Occurrence f"
  shows "ri_ext_linear f"
proof -
  have role: "rw3_role_iso e f" by (rule rw3_role_iso_iff[THEN iffD2], fact iso)
  obtain h where hb: "bij_betw h (ri_roles e) (ri_roles f)"
    and hi: "\<forall>r\<in>ri_roles e. ri_incidence f (h r) = ri_incidence e r"
    using role unfolding ri_pres_iso_def by (elim exE conjE)
  have img: "h ` ri_roles e = ri_roles f" using hb unfolding bij_betw_def by (rule conjunct2)
  have inj: "inj_on (ri_incidence e) (ri_roles e)" by (fact lin[unfolded ri_ext_linear_def])
  show ?thesis unfolding ri_ext_linear_def
  proof (rule inj_onI)
    fix x y assume x: "x \<in> ri_roles f" and y: "y \<in> ri_roles f"
      and eq: "ri_incidence f x = ri_incidence f y"
    obtain a where a: "a \<in> ri_roles e" and xa: "x = h a"
      using x[unfolded img[symmetric]] by (rule imageE) (rule that, assumption, assumption)
    obtain b where b: "b \<in> ri_roles e" and yb: "y = h b"
      using y[unfolded img[symmetric]] by (rule imageE) (rule that, assumption, assumption)
    have ia: "ri_incidence f (h a) = ri_incidence e a" by (rule hi[THEN bspec[where x=a]], fact a)
    have ib: "ri_incidence f (h b) = ri_incidence e b" by (rule hi[THEN bspec[where x=b]], fact b)
    have ab: "ri_incidence e a = ri_incidence e b" by (fact eq[unfolded xa yb ia ib])
    have "a = b" by (rule inj_onD, fact inj, fact ab, fact a, fact b)
    then show "x = y" by (simp add: xa yb)
  qed
qed

lemma ri_ext_linear_rename:
  assumes lin: "ri_ext_linear e" and inj: "inj_on g (ri_input_names e)"
  shows "ri_ext_linear (ri_rename g e)"
proof -
  have old: "inj_on (ri_incidence e) (ri_roles e)" by (fact lin[unfolded ri_ext_linear_def])
  show ?thesis unfolding ri_ext_linear_def d6_roles_image
  proof (rule inj_onI)
    fix x y assume x: "x \<in> ri_roles e" and y: "y \<in> ri_roles e"
      and eq: "ri_incidence (ri_rename g e) x = ri_incidence (ri_rename g e) y"
    have xe: "ri_incidence e x \<in> ri_input_names e" unfolding ri_input_names_def by (rule imageI, fact x)
    have ye: "ri_incidence e y \<in> ri_input_names e" unfolding ri_input_names_def by (rule imageI, fact y)
    have ix: "ri_incidence (ri_rename g e) x = g (ri_incidence e x)" by (rule ri_incidence_mobility, fact x)
    have iy: "ri_incidence (ri_rename g e) y = g (ri_incidence e y)" by (rule ri_incidence_mobility, fact y)
    have ee: "g (ri_incidence e x) = g (ri_incidence e y)" by (fact eq[unfolded ix iy])
    have same: "ri_incidence e x = ri_incidence e y" by (rule inj_onD, fact inj, fact ee, fact xe, fact ye)
    show "x = y" by (rule inj_onD, fact old, fact same, fact x, fact y)
  qed
qed

lemma ri_ext_linearize:
  "\<exists>f g. ri_ext_linear f \<and> d6_finite_change g \<and>
    d6_class Occurrence (ri_rename g f) = d6_class Occurrence e"
proof -
  have ex: "\<exists>l :: ri_role \<Rightarrow> ri_name. inj_on l (ri_roles e)"
    by (rule ri_ext_finite_label_injection, rule ri_roles_finite)
  from ex obtain l :: "ri_role \<Rightarrow> ri_name" where inj: "inj_on l (ri_roles e)" by (elim exE)
  obtain f where fr: "ri_roles f = ri_roles e" and fp: "ri_occ_expr f = ri_occ_expr e"
    and fi: "\<forall>r\<in>ri_roles e. ri_incidence f r = l r"
    using ri_ext_role_labels[where e=e and l=l] by (elim exE conjE)
  have lin: "ri_ext_linear f" unfolding ri_ext_linear_def fr
  proof (rule inj_onI)
    fix x y assume x: "x \<in> ri_roles e" and y: "y \<in> ri_roles e"
      and eq: "ri_incidence f x = ri_incidence f y"
    have fx: "ri_incidence f x = l x" by (rule fi[THEN bspec[where x=x]], fact x)
    have fy: "ri_incidence f y = l y" by (rule fi[THEN bspec[where x=y]], fact y)
    have ee: "l x = l y" by (fact eq[unfolded fx fy])
    show "x = y" by (rule inj_onD, fact inj, fact ee, fact x, fact y)
  qed
  let ?g = "\<lambda>a. if a \<in> ri_input_names f then ri_incidence e (inv_into (ri_roles f) (ri_incidence f) a) else a"
  have fc: "d6_finite_change ?g" by (rule ri_ext_finite_restrict, rule ri_input_names_finite)
  have inv: "inj_on (ri_incidence f) (ri_roles f)" by (fact lin[unfolded ri_ext_linear_def])
  have iso: "rw3_role_iso (ri_rename ?g f) e"
  proof (rule ri_pres_isoI[where h=id])
    show "bij_betw id (ri_roles (ri_rename ?g f)) (ri_roles e)" by (simp add: d6_roles_image fr)
    show "\<forall>r\<in>ri_roles (ri_rename ?g f). ri_incidence e (id r) = ri_incidence (ri_rename ?g f) r"
      unfolding d6_roles_image
    proof (rule ballI)
      fix r assume r: "r \<in> ri_roles f"
      have a: "ri_incidence f r \<in> ri_input_names f" unfolding ri_input_names_def by (rule imageI, fact r)
      have inverse_at: "inv_into (ri_roles f) (ri_incidence f) (ri_incidence f r) = r"
        by (rule inv_into_f_f, fact inv, fact r)
      have im: "ri_incidence (ri_rename ?g f) r = ?g (ri_incidence f r)"
        by (rule ri_incidence_mobility, fact r)
      show "ri_incidence e (id r) = ri_incidence (ri_rename ?g f) r" by (simp add: im a inverse_at)
    qed
    have reindex_eq: "ri_reindex id (ri_occ_expr (ri_rename ?g f)) = ri_occ_expr (ri_rename ?g f)"
      by (rule ri_reindex_id)
    have rename_eq: "ri_occ_expr (ri_rename ?g f) = ri_occ_expr f"
      by (rule ri_occ_rename)
    have poly_expr_eq: "ri_reindex id (ri_occ_expr (ri_rename ?g f)) = ri_occ_expr e"
      by (rule trans, fact reindex_eq, rule trans, fact rename_eq, fact fp)
    show "ri_poly_eq (ri_reindex id (ri_occ_expr (ri_rename ?g f))) (ri_occ_expr e)"
      unfolding poly_expr_eq by (rule ri_poly_eq_refl)
  qed
  have ci: "ri_input_iso Occurrence (ri_rename ?g f) Occurrence e" by (rule rw3_role_iso_iff[THEN iffD1], fact iso)
  have eq: "d6_class Occurrence (ri_rename ?g f) = d6_class Occurrence e"
    by (rule d6_class_eq[THEN iffD2], fact ci)
  show ?thesis by (rule exI[where x=f], rule exI[where x="?g"], intro conjI, fact lin, fact fc, fact eq)
qed

lemma ri_ext_linear_representation_unique:
  assumes le: "ri_ext_linear e" and lf: "ri_ext_linear f"
    and eq: "d6_class Occurrence (ri_rename m e) = d6_class Occurrence (ri_rename n f)"
  shows "\<exists>p. ri_ext_perm p \<and> d6_class Occurrence (ri_rename p e) = d6_class Occurrence f \<and>
    (\<forall>a\<in>ri_input_names e. m a = n (p a))"
proof -
  have ci: "ri_input_iso Occurrence (ri_rename m e) Occurrence (ri_rename n f)"
    by (rule d6_class_eq[THEN iffD1], fact eq)
  have role: "rw3_role_iso (ri_rename m e) (ri_rename n f)" by (rule rw3_role_iso_iff[THEN iffD2], fact ci)
  obtain h where hb: "bij_betw h (ri_roles e) (ri_roles f)"
    and hi: "\<forall>r\<in>ri_roles e. ri_incidence (ri_rename n f) (h r) = ri_incidence (ri_rename m e) r"
    and hp: "ri_poly_eq (ri_reindex h (ri_occ_expr e)) (ri_occ_expr f)"
    using role unfolding ri_pres_iso_def d6_roles_image ri_occ_rename by (elim exE conjE)
  let ?q = "ri_incidence f \<circ> (h \<circ> inv_into (ri_roles e) (ri_incidence e))"
  have eb: "bij_betw (ri_incidence e) (ri_roles e) (ri_input_names e)" by (rule ri_ext_linear_bij, fact le)
  have fb: "bij_betw (ri_incidence f) (ri_roles f) (ri_input_names f)" by (rule ri_ext_linear_bij, fact lf)
  have ib: "bij_betw (inv_into (ri_roles e) (ri_incidence e)) (ri_input_names e) (ri_roles e)"
    by (rule bij_betw_inv_into, fact eb)
  have cb: "bij_betw (h \<circ> inv_into (ri_roles e) (ri_incidence e)) (ri_input_names e) (ri_roles f)"
    by (rule bij_betw_trans, fact ib, fact hb)
  have qb: "bij_betw ?q (ri_input_names e) (ri_input_names f)" by (rule bij_betw_trans, fact cb, fact fb)
  have qi: "inj_on ?q (ri_input_names e)" using qb unfolding bij_betw_def by (rule conjunct1)
  have ex: "\<exists>p. ri_ext_perm p \<and> (\<forall>a\<in>ri_input_names e. p a = ?q a)"
    by (rule ri_ext_perm_extend, rule ri_input_names_finite, fact qi)
  from ex obtain p where pb: "bij p" and pf: "d6_finite_change p"
    and pa: "\<forall>a\<in>ri_input_names e. p a = ?q a" by (elim exE conjE)
  have perm: "ri_ext_perm p" by (rule conjI, fact pb, fact pf)
  have inj: "inj_on (ri_incidence e) (ri_roles e)" by (fact le[unfolded ri_ext_linear_def])
  have inc: "p (ri_incidence e r) = ri_incidence f (h r)" if r: "r \<in> ri_roles e" for r
  proof -
    have a: "ri_incidence e r \<in> ri_input_names e" unfolding ri_input_names_def by (rule imageI, fact r)
    have p: "p (ri_incidence e r) = ?q (ri_incidence e r)" by (rule pa[THEN bspec[where x="ri_incidence e r"]], fact a)
    have inverse_at: "inv_into (ri_roles e) (ri_incidence e) (ri_incidence e r) = r"
      by (rule inv_into_f_f, fact inj, fact r)
    show ?thesis by (simp only: p comp_apply inverse_at)
  qed
  have role_iso_renamed: "rw3_role_iso (ri_rename p e) f"
  proof (rule ri_pres_isoI[where h=h])
    show "bij_betw h (ri_roles (ri_rename p e)) (ri_roles f)" unfolding d6_roles_image by (fact hb)
    show "\<forall>r\<in>ri_roles (ri_rename p e). ri_incidence f (h r) = ri_incidence (ri_rename p e) r"
      unfolding d6_roles_image
    proof (rule ballI)
      fix r assume r: "r \<in> ri_roles e"
      have im: "ri_incidence (ri_rename p e) r = p (ri_incidence e r)" by (rule ri_incidence_mobility, fact r)
      show "ri_incidence f (h r) = ri_incidence (ri_rename p e) r" unfolding im by (rule sym, rule inc, fact r)
    qed
    show "ri_poly_eq (ri_reindex h (ri_occ_expr (ri_rename p e))) (ri_occ_expr f)" unfolding ri_occ_rename by (fact hp)
  qed
  have eq': "d6_class Occurrence (ri_rename p e) = d6_class Occurrence f"
    by (rule d6_class_eq[THEN iffD2], rule rw3_role_iso_iff[THEN iffD1], fact role_iso_renamed)
  have img: "h ` ri_roles e = ri_roles f" using hb unfolding bij_betw_def by (rule conjunct2)
  have agree: "\<forall>a\<in>ri_input_names e. m a = n (p a)"
  proof (rule ballI)
    fix a assume a: "a \<in> ri_input_names e"
    obtain r where r: "r \<in> ri_roles e" and ar: "a = ri_incidence e r"
      using a unfolding ri_input_names_def by (rule imageE) (rule that, assumption, assumption)
    have hr: "h r \<in> ri_roles f" unfolding img[symmetric] by (rule imageI, fact r)
    have mi: "ri_incidence (ri_rename m e) r = m (ri_incidence e r)" by (rule ri_incidence_mobility, fact r)
    have ni: "ri_incidence (ri_rename n f) (h r) = n (ri_incidence f (h r))" by (rule ri_incidence_mobility, fact hr)
    have at: "ri_incidence (ri_rename n f) (h r) = ri_incidence (ri_rename m e) r"
      by (rule hi[THEN bspec[where x=r]], fact r)
    have pr: "p (ri_incidence e r) = ri_incidence f (h r)" by (rule inc, fact r)
    show "m a = n (p a)" unfolding ar pr by (rule sym, fact at[unfolded mi ni])
  qed
  show ?thesis by (rule exI[where x=p], rule conjI, fact perm, rule conjI, fact eq', fact agree)
qed

end
