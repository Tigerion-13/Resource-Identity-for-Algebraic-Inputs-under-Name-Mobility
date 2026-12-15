theory RI_EXT4_Typed_Preservation
  imports RI_EXT4_Uniform
begin

text \<open>Typed lifting of the resource polynomial criterion. All payloads
are admissible terms of the existing RI grammar, including open terms.
Literal witnesses use the existing dimension-polymorphic Lit rule.\<close>

lemma ri_ext_thinned_aggregate:
  "ri_aggregate k (ri_rename g e) (u \<circ> j) =
    ri_subst_expr u (of_int :: int \<Rightarrow> real)
      (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))"
proof -
  have "ri_aggregate k (ri_rename g e) (u \<circ> j) =
      ri_aggregate k e ((u \<circ> j) \<circ> ri_move k g e)"
    by (rule ri_aggregate_mobility)
  also have "... = ri_subst_expr ((u \<circ> j) \<circ> ri_move k g e) (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"
    by (rule ri_aggregate_polynomial)
  also have "... = ri_subst_expr (u \<circ> (j \<circ> ri_move k g e)) (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"
  proof -
    have "(u \<circ> j) \<circ> ri_move k g e = u \<circ> (j \<circ> ri_move k g e)"
      by (rule ext) (simp only: comp_apply)
    then show ?thesis by (rule arg_cong[where f="\<lambda>w. ri_subst_expr w (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"])
  qed
  also have "... = ri_subst_expr u (of_int :: int \<Rightarrow> real) (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))"
    by (rule ri_subst_reindex[symmetric])
  finally show ?thesis .
qed

lemma ri_ext_literal_payload:
  assumes dim: "ri_input_dim G e D"
  shows "ri_payload_resources G T k e (\<lambda>r. RI_C (of_int (w r)))"
  unfolding ri_payload_resources_def
  using ri_canonical_resource_kind[OF dim] by (blast intro: ri_value_adm.Lit)

lemma ri_ext_literal_eval:
  fixes p :: "('r,int) ri_expr" and w :: "'r \<Rightarrow> int" and z :: "'v \<Rightarrow> real"
  shows "ri_eval z (ri_subst_expr (\<lambda>r. RI_C (of_int (w r))) (of_int :: int \<Rightarrow> real) p) =
    of_int (ri_eval w p)"
  by (induction p) (simp_all add: of_int_add of_int_mult of_int_minus)

lemma ri_ext_typed_fixed_payload:
  assumes tm: "ri_typed_map G H g" and dim: "ri_input_dim G e D"
    and pay: "ri_payload_resources G T k e u"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
  shows "ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))
    \<longleftrightarrow> ri_poly_eq
      (ri_subst_expr u of_int (ri_res_expr k e))
      (ri_subst_expr u of_int (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e)))"
proof -
  have old: "ri_value_adm T (ri_aggregate k e u) D" by (rule ri_aggregate_adm[OF dim pay])
  have new: "ri_value_adm T (ri_aggregate k (ri_rename g e) (u \<circ> j)) D"
    by (rule ri_aggregate_adm[OF ri_input_dim_rename[OF dim tm] ri_ext_section_payload[OF tm pay j]])
  have bridge: "ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))
      \<longleftrightarrow> ri_poly_eq (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
    unfolding ri_value_eq_def
  proof (rule iffI)
    assume h: "ri_value_adm T (ri_aggregate k e u) D \<and>
      ri_value_adm T (ri_aggregate k (ri_rename g e) (u \<circ> j)) D \<and>
      ri_poly_eq (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
    have tail: "ri_value_adm T (ri_aggregate k (ri_rename g e) (u \<circ> j)) D \<and>
      ri_poly_eq (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
      by (rule conjunct2, fact h)
    show "ri_poly_eq (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
      by (rule conjunct2, fact tail)
  next
    assume h: "ri_poly_eq (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
    show "ri_value_adm T (ri_aggregate k e u) D \<and>
      ri_value_adm T (ri_aggregate k (ri_rename g e) (u \<circ> j)) D \<and>
      ri_poly_eq (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
      by (rule conjI, fact old, rule conjI, fact new, fact h)
  qed
  have old_poly: "ri_aggregate k e u = ri_subst_expr u (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"
    by (rule ri_aggregate_polynomial)
  have new_poly: "ri_aggregate k (ri_rename g e) (u \<circ> j) =
      ri_subst_expr u (of_int :: int \<Rightarrow> real) (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))"
    by (rule ri_ext_thinned_aggregate)
  show ?thesis by (subst bridge, subst old_poly, subst new_poly, rule refl)
qed

lemma ri_ext_poly_preserves_typed:
  assumes tm: "ri_typed_map G H g" and dim: "ri_input_dim G e D"
    and pay: "ri_payload_resources G T k e u"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
    and eq: "ri_poly_eq (ri_res_expr k e) (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))"
  shows "ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
  by (rule ri_ext_typed_fixed_payload[OF tm dim pay j, THEN iffD2], rule ri_poly_eq_int_real_subst[OF eq])

lemma ri_ext_literal_reflects:
  assumes eq: "ri_value_eq T D
    (ri_aggregate k e (\<lambda>r. RI_C (of_int (w r))))
    (ri_aggregate k (ri_rename g e) ((\<lambda>r. RI_C (of_int (w r))) \<circ> j))"
  shows "ri_eval w (ri_res_expr k e) = ri_eval (w \<circ> j \<circ> ri_move k g e) (ri_res_expr k e)"
proof -
  let ?u = "(\<lambda>r. RI_C (of_int (w r))) :: ri_role set \<Rightarrow> ri_value_expression"
  have parts: "ri_value_adm T (ri_aggregate k e ?u) D \<and>
    ri_value_adm T (ri_aggregate k (ri_rename g e) (?u \<circ> j)) D \<and>
    ri_poly_eq (ri_aggregate k e ?u) (ri_aggregate k (ri_rename g e) (?u \<circ> j))"
    by (fact eq[unfolded ri_value_eq_def])
  have tail: "ri_value_adm T (ri_aggregate k (ri_rename g e) (?u \<circ> j)) D \<and>
    ri_poly_eq (ri_aggregate k e ?u) (ri_aggregate k (ri_rename g e) (?u \<circ> j))"
    by (rule conjunct2, fact parts)
  have agg_eq: "ri_poly_eq (ri_aggregate k e ?u) (ri_aggregate k (ri_rename g e) (?u \<circ> j))"
    by (rule conjunct2, fact tail)
  have old_poly: "ri_aggregate k e ?u = ri_subst_expr ?u (of_int :: int \<Rightarrow> real) (ri_res_expr k e)"
    by (rule ri_aggregate_polynomial)
  have new_poly: "ri_aggregate k (ri_rename g e) (?u \<circ> j) =
    ri_subst_expr ?u (of_int :: int \<Rightarrow> real) (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))"
    by (rule ri_ext_thinned_aggregate)
  have poly: "ri_poly_eq
      (ri_subst_expr ?u of_int (ri_res_expr k e))
      (ri_subst_expr ?u of_int (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e)))"
    by (fact agg_eq[unfolded old_poly new_poly])
  have ev: "ri_eval (\<lambda>_::ri_vvar. 0)
      (ri_subst_expr ?u of_int (ri_res_expr k e)) =
    ri_eval (\<lambda>_::ri_vvar. 0)
      (ri_subst_expr ?u of_int (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e)))"
    by (rule ri_poly_eq_eval, fact poly)
  have left_eval: "ri_eval (\<lambda>_::ri_vvar. 0)
      (ri_subst_expr ?u of_int (ri_res_expr k e)) =
      (of_int (ri_eval w (ri_res_expr k e)) :: real)"
    by (rule ri_ext_literal_eval)
  have right_eval: "ri_eval (\<lambda>_::ri_vvar. 0)
      (ri_subst_expr ?u of_int
        (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))) =
      (of_int (ri_eval w (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))) :: real)"
    by (rule ri_ext_literal_eval)
  have casts: "(of_int (ri_eval w (ri_res_expr k e)) :: real) =
      of_int (ri_eval w (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e)))"
    by (rule trans, fact left_eval[symmetric], rule trans, fact ev, fact right_eval)
  have integers: "ri_eval w (ri_res_expr k e) =
      ri_eval w (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))"
    using casts by (simp only: of_int_eq_iff)
  have reindex: "ri_eval w (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e)) =
      ri_eval (w \<circ> (j \<circ> ri_move k g e)) (ri_res_expr k e)"
    by (rule ri_eval_reindex)
  have assoc: "(w \<circ> j) \<circ> ri_move k g e = w \<circ> (j \<circ> ri_move k g e)"
    by (rule ext) (simp only: comp_apply)
  have result: "ri_eval w (ri_res_expr k e) =
      ri_eval (w \<circ> (j \<circ> ri_move k g e)) (ri_res_expr k e)"
    by (rule trans, fact integers, fact reindex)
  show ?thesis using result by (simp only: assoc)
qed

lemma ri_ext_typed_fixed_section:
  assumes tm: "ri_typed_map G H g" and dim: "ri_input_dim G e D"
    and j: "j \<in> ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e)"
  shows "(\<forall>u. ri_payload_resources G T k e u \<longrightarrow>
      ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j)))
    \<longleftrightarrow> ri_poly_eq (ri_res_expr k e) (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))"
proof
  assume h: "\<forall>u. ri_payload_resources G T k e u \<longrightarrow>
      ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
  show "ri_poly_eq (ri_res_expr k e) (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))"
    unfolding ext_grid_fixed_section
  proof
    fix w :: "ri_role set \<Rightarrow> int"
    let ?u = "\<lambda>r. RI_C (of_int (w r))"
    have pay: "ri_payload_resources G T k e ?u" by (rule ri_ext_literal_payload[OF dim])
    have eq: "ri_value_eq T D (ri_aggregate k e ?u) (ri_aggregate k (ri_rename g e) (?u \<circ> j))" using h pay by blast
    show "ri_eval w (ri_res_expr k e) = ri_eval (w \<circ> j \<circ> ri_move k g e) (ri_res_expr k e)"
      by (rule ri_ext_literal_reflects[OF eq])
  qed
next
  assume eq: "ri_poly_eq (ri_res_expr k e) (ri_reindex (j \<circ> ri_move k g e) (ri_res_expr k e))"
  show "\<forall>u. ri_payload_resources G T k e u \<longrightarrow>
      ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
    by (intro allI impI, rule ri_ext_poly_preserves_typed[OF tm dim _ j eq])
qed

text \<open>Public B06 interface. Both quantifier orders are exposed. No
claim of independent choice of the actual providers of a process; the
universal variable u ranges over all admissible payload assignments.\<close>
theorem ri_ext_typed_uniform_preservation:
  assumes tm: "ri_typed_map G H g" and dim: "ri_input_dim G e D"
  shows "(\<forall>u. ri_payload_resources G T k e u \<longrightarrow>
      (\<exists>j\<in>ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e).
        ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))))
    \<longleftrightarrow> inj_on (ri_move k g e) (ext_essential (ri_res_expr k e))"
    and "(\<exists>j\<in>ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e).
      \<forall>u. ri_payload_resources G T k e u \<longrightarrow>
        ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j)))
    \<longleftrightarrow> inj_on (ri_move k g e) (ext_essential (ri_res_expr k e))"
proof -
  let ?R = "ri_resources k e"
  let ?S = "ri_resources k (ri_rename g e)"
  let ?m = "ri_move k g e"
  let ?p = "ri_res_expr k e"
  let ?J = "ext_sections ?R ?S ?m"
  let ?P = "\<lambda>u j. ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
  have vars: "ri_expr_vars ?p \<subseteq> ?R" by (simp only: ri_res_vars subset_refl)
  have grid: "((\<forall>w::ri_role set \<Rightarrow> int. \<exists>j\<in>?J. ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p) \<longleftrightarrow> inj_on ?m (ext_essential ?p))"
    by (rule ri_ext_uniform_preservation(1)[OF ri_resources_finite ri_move_onto vars])
  have poly: "((\<exists>j\<in>?J. ri_poly_eq ?p (ri_reindex (j \<circ> ?m) ?p)) \<longleftrightarrow> inj_on ?m (ext_essential ?p))"
    by (rule ext_poly_section_exists_iff[OF vars ri_move_onto])
  have fixed: "(\<forall>u. ri_payload_resources G T k e u \<longrightarrow> ?P u j) \<longleftrightarrow> ri_poly_eq ?p (ri_reindex (j \<circ> ?m) ?p)" if "j \<in> ?J" for j
    by (rule ri_ext_typed_fixed_section[OF tm dim that])
  have uniform: "(\<exists>j\<in>?J. \<forall>u. ri_payload_resources G T k e u \<longrightarrow> ?P u j) \<longleftrightarrow> inj_on ?m (ext_essential ?p)"
    using poly fixed by blast
  show "(\<exists>j\<in>?J. \<forall>u. ri_payload_resources G T k e u \<longrightarrow> ?P u j) \<longleftrightarrow> inj_on ?m (ext_essential ?p)" by (rule uniform)
  show "(\<forall>u. ri_payload_resources G T k e u \<longrightarrow> (\<exists>j\<in>?J. ?P u j)) \<longleftrightarrow> inj_on ?m (ext_essential ?p)"
  proof
    assume h: "\<forall>u. ri_payload_resources G T k e u \<longrightarrow> (\<exists>j\<in>?J. ?P u j)"
    have all: "\<forall>w::ri_role set \<Rightarrow> int. \<exists>j\<in>?J. ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p"
    proof
      fix w :: "ri_role set \<Rightarrow> int"
      let ?u = "\<lambda>r. RI_C (of_int (w r))"
      have pay: "ri_payload_resources G T k e ?u" by (rule ri_ext_literal_payload[OF dim])
      obtain j where j: "j \<in> ?J" and eq: "?P ?u j" using h pay by blast
      have "ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p" by (rule ri_ext_literal_reflects[OF eq])
      then show "\<exists>j\<in>?J. ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p" using j by blast
    qed
    show "inj_on ?m (ext_essential ?p)" using grid all by blast
  next
    assume "inj_on ?m (ext_essential ?p)"
    then show "\<forall>u. ri_payload_resources G T k e u \<longrightarrow> (\<exists>j\<in>?J. ?P u j)" using uniform by blast
  qed
qed


lemma ri_ext_typed_every_section:
  assumes tm: "ri_typed_map G H g" and dim: "ri_input_dim G e D"
  shows "(\<forall>j\<in>ext_sections (ri_resources k e) (ri_resources k (ri_rename g e)) (ri_move k g e).
      \<forall>u. ri_payload_resources G T k e u \<longrightarrow>
        ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j)))
    \<longleftrightarrow> (\<forall>r\<in>ext_essential (ri_res_expr k e).
      ext_fibre (ri_resources k e) (ri_move k g e) (ri_move k g e r) = {r})"
proof -
  let ?R = "ri_resources k e"
  let ?S = "ri_resources k (ri_rename g e)"
  let ?m = "ri_move k g e"
  let ?p = "ri_res_expr k e"
  have vars: "ri_expr_vars ?p \<subseteq> ?R" by (simp only: ri_res_vars subset_refl)
  have fixed: "(\<forall>u. ri_payload_resources G T k e u \<longrightarrow> ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j)))
    \<longleftrightarrow> (\<forall>w::ri_role set \<Rightarrow> int. ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p)"
    if j: "j \<in> ext_sections ?R ?S ?m" for j
  proof -
    have a: "(\<forall>u. ri_payload_resources G T k e u \<longrightarrow>
      ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j)))
      \<longleftrightarrow> ri_poly_eq ?p (ri_reindex (j \<circ> ?m) ?p)"
      by (rule ri_ext_typed_fixed_section, fact tm, fact dim, fact j)
    have b: "ri_poly_eq ?p (ri_reindex (j \<circ> ?m) ?p) \<longleftrightarrow>
      (\<forall>w::ri_role set \<Rightarrow> int. ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p)"
      by (rule ext_grid_fixed_section)
    show ?thesis by (rule trans, fact a, fact b)
  qed
  have criterion: "(\<forall>j\<in>ext_sections ?R ?S ?m. \<forall>w::ri_role set \<Rightarrow> int.
      ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p) \<longleftrightarrow>
      (\<forall>r\<in>ext_essential ?p. ext_fibre ?R ?m (?m r) = {r})"
    by (rule ri_ext_every_section_preserves, fact vars, rule ri_move_onto)
  show ?thesis
  proof (rule iffI)
    assume all: "\<forall>j\<in>ext_sections ?R ?S ?m. \<forall>u. ri_payload_resources G T k e u \<longrightarrow>
      ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
    have ev: "\<forall>j\<in>ext_sections ?R ?S ?m. \<forall>w::ri_role set \<Rightarrow> int.
      ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p"
    proof (rule ballI)
      fix j assume j: "j \<in> ext_sections ?R ?S ?m"
      have typed: "\<forall>u. ri_payload_resources G T k e u \<longrightarrow>
        ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
        by (rule all[THEN bspec[where x=j]], fact j)
      show "\<forall>w::ri_role set \<Rightarrow> int. ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p"
        by (rule iffD1, rule fixed, fact j, fact typed)
    qed
    show "\<forall>r\<in>ext_essential ?p. ext_fibre ?R ?m (?m r) = {r}"
      by (rule iffD1, fact criterion, fact ev)
  next
    assume fibres: "\<forall>r\<in>ext_essential ?p. ext_fibre ?R ?m (?m r) = {r}"
    have ev: "\<forall>j\<in>ext_sections ?R ?S ?m. \<forall>w::ri_role set \<Rightarrow> int.
      ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p"
      by (rule iffD2, fact criterion, fact fibres)
    show "\<forall>j\<in>ext_sections ?R ?S ?m. \<forall>u. ri_payload_resources G T k e u \<longrightarrow>
      ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
    proof (rule ballI)
      fix j assume j: "j \<in> ext_sections ?R ?S ?m"
      have at: "\<forall>w::ri_role set \<Rightarrow> int. ri_eval w ?p = ri_eval (w \<circ> j \<circ> ?m) ?p"
        by (rule ev[THEN bspec[where x=j]], fact j)
      show "\<forall>u. ri_payload_resources G T k e u \<longrightarrow>
        ri_value_eq T D (ri_aggregate k e u) (ri_aggregate k (ri_rename g e) (u \<circ> j))"
        by (rule iffD2, rule fixed, fact j, fact at)
    qed
  qed
qed

lemma ext_inj_refinement:
  assumes "inj_on (n \<circ> m) E"
  shows "inj_on m E"
proof (rule inj_onI)
  fix a b
  assume a: "a \<in> E" and b: "b \<in> E" and eq: "m a = m b"
  have nm: "(n \<circ> m) a = (n \<circ> m) b"
    by (simp only: comp_apply eq)
  show "a = b" by (rule inj_onD, fact assms, fact nm, fact a, fact b)
qed

lemma ext_singleton_refinement:
  assumes "ext_fibre R (n \<circ> m) ((n \<circ> m) r) = {r}" and "r \<in> R"
  shows "ext_fibre R m (m r) = {r}"
proof (rule equalityI)
  show "ext_fibre R m (m r) \<subseteq> {r}"
  proof (rule subsetI)
    fix x assume x: "x \<in> ext_fibre R m (m r)"
    have parts: "x \<in> R \<and> m x = m r"
      by (fact x[unfolded ext_fibre_def mem_Collect_eq])
    have xR: "x \<in> R" by (rule conjunct1, fact parts)
    have mx: "m x = m r" by (rule conjunct2, fact parts)
    have nm: "(n \<circ> m) x = (n \<circ> m) r" by (simp only: comp_apply mx)
    have large: "x \<in> ext_fibre R (n \<circ> m) ((n \<circ> m) r)"
      unfolding ext_fibre_def by (rule CollectI, rule conjI, fact xR, fact nm)
    show "x \<in> {r}" by (fact large[unfolded assms(1)])
  qed
  show "{r} \<subseteq> ext_fibre R m (m r)"
  proof (rule subsetI)
    fix x assume x: "x \<in> {r}"
    have eq: "x = r" by (fact x[unfolded singleton_iff])
    have mem: "r \<in> ext_fibre R m (m r)"
      unfolding ext_fibre_def by (rule CollectI, rule conjI, fact assms(2), rule refl)
    show "x \<in> ext_fibre R m (m r)" by (subst eq, fact mem)
  qed
qed

end
