theory RI_EXT5_Collapse
  imports "RI_RW6_D6_Ren_Support.RI_RW6_D6_Ren_Support"
begin

text \<open>SH1-F01 on the generated constant-free unit fragment. The raw
input grammar has no grade annotations. Its global interpretation uses the
unit-context bridge, not a change of the typed calculus. The domain of the
collapse is range (d6_class Occurrence), not arbitrary sets of inputs.\<close>

lemma ri_ext_name_poly_normalization:
  "ri_reindex (ri_rho e) (ri_res_expr k e) = rw6_name_poly e"
  unfolding ri_res_expr_def rw6_name_poly_def ri_reindex_comp
proof (rule ri_reindex_cong)
  fix r assume r: "r \<in> ri_expr_vars (ri_occ_expr e)"
  have role: "r \<in> ri_roles e" by (fact r[unfolded ri_occ_vars])
  show "(ri_rho e \<circ> ri_mu k e) r = ri_incidence e r"
    unfolding comp_apply by (rule ri_rho_mu, fact role)
qed

lemma ri_ext_occ_iso_sharing_iso:
  assumes iso: "ri_input_iso Occurrence e Occurrence f"
  shows "ri_input_iso Sharing e Sharing f"
proof -
  have names: "ri_input_names e = ri_input_names f"
    by (rule d6_iso_names, fact iso)
  obtain h where bij: "bij_betw h (ri_resources Occurrence e) (ri_resources Occurrence f)"
    and inc: "\<forall>r\<in>ri_resources Occurrence e. ri_rho f (h r) = ri_rho e r"
    and poly: "ri_poly_eq (ri_reindex h (ri_res_expr Occurrence e)) (ri_res_expr Occurrence f)"
    using iso unfolding ri_pres_iso_def by (elim exE conjE)
  have eq: "ri_poly_eq (rw6_name_poly e) (rw6_name_poly f)"
    unfolding rw6_int_poly_eval_iff
  proof (rule allI)
    fix u :: "ri_name \<Rightarrow> int"
    let ?p = "ri_res_expr Occurrence e"
    let ?q = "ri_res_expr Occurrence f"
    have agree: "ri_eval (u \<circ> ri_rho e) ?p = ri_eval ((u \<circ> ri_rho f) \<circ> h) ?p"
    proof (rule ri_eval_cong)
      fix r assume r: "r \<in> ri_expr_vars ?p"
      have mem: "r \<in> ri_resources Occurrence e" by (fact r[unfolded ri_res_vars])
      have ir: "ri_rho f (h r) = ri_rho e r"
        by (rule inc[THEN bspec[where x=r]], fact mem)
      show "(u \<circ> ri_rho e) r = ((u \<circ> ri_rho f) \<circ> h) r"
        by (simp only: comp_apply ir)
    qed
    have pe: "\<forall>w. ri_eval w (ri_reindex h ?p) = ri_eval w ?q"
      by (rule rw6_int_poly_eval_iff[THEN iffD1], fact poly)
    have at: "ri_eval (u \<circ> ri_rho f) (ri_reindex h ?p) = ri_eval (u \<circ> ri_rho f) ?q"
      by (rule pe[THEN spec[where x="u \<circ> ri_rho f"]])
    have "ri_eval u (rw6_name_poly e) = ri_eval u (ri_reindex (ri_rho e) ?p)"
      by (simp only: ri_ext_name_poly_normalization)
    also have "... = ri_eval (u \<circ> ri_rho e) ?p" by (rule ri_eval_reindex)
    also have "... = ri_eval ((u \<circ> ri_rho f) \<circ> h) ?p" by (fact agree)
    also have "... = ri_eval (u \<circ> ri_rho f) (ri_reindex h ?p)" by (rule ri_eval_reindex[symmetric])
    also have "... = ri_eval (u \<circ> ri_rho f) ?q" by (fact at)
    also have "... = ri_eval u (ri_reindex (ri_rho f) ?q)" by (rule ri_eval_reindex[symmetric])
    also have "... = ri_eval u (rw6_name_poly f)" by (simp only: ri_ext_name_poly_normalization)
    finally show "ri_eval u (rw6_name_poly e) = ri_eval u (rw6_name_poly f)" .
  qed
  show ?thesis
    by (rule rw6_sharing_iso_iff_names_poly[THEN iffD2], rule conjI, fact names, fact eq)
qed

definition ri_ext_collapse :: "ri_input set \<Rightarrow> ri_input set" where
  "ri_ext_collapse X = \<Union>(d6_class Sharing ` X)"

lemma ri_ext_collapse_class:
  "ri_ext_collapse (d6_class Occurrence e) = d6_class Sharing e"
  unfolding ri_ext_collapse_def
proof (rule equalityI)
  show "\<Union>(d6_class Sharing ` d6_class Occurrence e) \<subseteq> d6_class Sharing e"
  proof (rule subsetI)
    fix x assume x: "x \<in> \<Union>(d6_class Sharing ` d6_class Occurrence e)"
    from x obtain C where C: "C \<in> d6_class Sharing ` d6_class Occurrence e" and mem: "x \<in> C"
      by (elim UnionE)
    from C obtain f where f: "f \<in> d6_class Occurrence e" and Cf: "C = d6_class Sharing f"
      by (elim imageE)
    have iso: "ri_input_iso Occurrence e Occurrence f"
      by (fact f[unfolded d6_class_def mem_Collect_eq])
    have sh: "ri_input_iso Sharing e Sharing f" by (rule ri_ext_occ_iso_sharing_iso, fact iso)
    have eq: "d6_class Sharing e = d6_class Sharing f" by (rule d6_class_eq[THEN iffD2], fact sh)
    show "x \<in> d6_class Sharing e" by (subst eq, fact mem[unfolded Cf])
  qed
  show "d6_class Sharing e \<subseteq> \<Union>(d6_class Sharing ` d6_class Occurrence e)"
  proof (rule subsetI)
    fix x assume mem: "x \<in> d6_class Sharing e"
    have self: "e \<in> d6_class Occurrence e" by (rule d6_class_self)
    have C: "d6_class Sharing e \<in> d6_class Sharing ` d6_class Occurrence e" by (rule imageI, fact self)
    show "x \<in> \<Union>(d6_class Sharing ` d6_class Occurrence e)" by (rule UnionI, fact C, fact mem)
  qed
qed

lemma ri_ext_collapse_surjective:
  "ri_ext_collapse ` range (d6_class Occurrence) = range (d6_class Sharing)"
proof (rule equalityI)
  show "ri_ext_collapse ` range (d6_class Occurrence) \<subseteq> range (d6_class Sharing)"
  proof (rule subsetI)
    fix Y assume Y: "Y \<in> ri_ext_collapse ` range (d6_class Occurrence)"
    from Y obtain X where X: "X \<in> range (d6_class Occurrence)" and eq: "Y = ri_ext_collapse X"
      by (rule imageE) (rule that, assumption, assumption)
    from X obtain e where Xe: "X = d6_class Occurrence e"
      by (rule rangeE) (rule that, assumption)
    have Ye: "Y = d6_class Sharing e" by (simp only: eq Xe ri_ext_collapse_class)
    have mem: "d6_class Sharing e \<in> range (d6_class Sharing)" by (rule rangeI)
    show "Y \<in> range (d6_class Sharing)" by (subst Ye, fact mem)
  qed
  show "range (d6_class Sharing) \<subseteq> ri_ext_collapse ` range (d6_class Occurrence)"
  proof (rule subsetI)
    fix Y assume Y: "Y \<in> range (d6_class Sharing)"
    from Y obtain e where Ye: "Y = d6_class Sharing e"
      by (rule rangeE) (rule that, assumption)
    have X: "d6_class Occurrence e \<in> range (d6_class Occurrence)" by (rule rangeI)
    have mem: "ri_ext_collapse (d6_class Occurrence e) \<in> ri_ext_collapse ` range (d6_class Occurrence)"
      by (rule imageI, fact X)
    show "Y \<in> ri_ext_collapse ` range (d6_class Occurrence)"
      by (subst Ye, fact mem[unfolded ri_ext_collapse_class])
  qed
qed

lemma ri_ext_collapse_equivariant:
  assumes X: "X \<in> range (d6_class Occurrence)"
  shows "ri_ext_collapse (d6_act Occurrence g X) = d6_act Sharing g (ri_ext_collapse X)"
proof -
  from X obtain e where Xe: "X = d6_class Occurrence e"
      by (rule rangeE) (rule that, assumption)
  show ?thesis by (simp only: Xe d6_act_class ri_ext_collapse_class)
qed

lemma ri_ext_collapse_support:
  assumes X: "X \<in> range (d6_class Occurrence)"
  shows "d6_least_support Sharing (ri_ext_collapse X) = d6_least_support Occurrence X"
proof -
  from X obtain e where Xe: "X = d6_class Occurrence e"
      by (rule rangeE) (rule that, assumption)
  show ?thesis by (simp only: Xe ri_ext_collapse_class d6_exact_support)
qed

end
