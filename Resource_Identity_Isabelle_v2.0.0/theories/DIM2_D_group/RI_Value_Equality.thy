theory RI_Value_Equality
  imports RI_Static_Typing
    RI_Poly_Reflection
begin

text \<open>FV157 static value equivalence at a common dimension, including
  typed closing reflection. This theory does not yet define the full
  three-valued guard semantics.\<close>

definition ri_value_eq where
  "ri_value_eq T D v w \<longleftrightarrow>
    ri_value_adm T v D \<and> ri_value_adm T w D \<and> ri_poly_eq v w"

lemma ri_value_eq_subst:
  fixes T U :: "'d::ab_group_add ri_vctx" and D :: "'d::ab_group_add ri_dim"
    and v w :: ri_value_expression
    and s :: "ri_vvar \<Rightarrow> ri_value_expression"
  assumes eq: "ri_value_eq T D v w" and s: "ri_typed_vsubst T U s"
  shows "ri_value_eq U D (ri_subst_expr s id v) (ri_subst_expr s id w)"
proof -
  have expand: "ri_value_eq T D v w \<longleftrightarrow>
      ri_value_adm T v D \<and> ri_value_adm T w D \<and> ri_poly_eq v w"
    by (simp only: ri_value_eq_def)
  have parts: "ri_value_adm T v D \<and> ri_value_adm T w D \<and> ri_poly_eq v w"
    by (rule iffD1[OF expand eq])
  have v: "ri_value_adm T v D" by (rule conjunct1[OF parts])
  have rest: "ri_value_adm T w D \<and> ri_poly_eq v w" by (rule conjunct2[OF parts])
  have w: "ri_value_adm T w D" by (rule conjunct1[OF rest])
  have p: "ri_poly_eq v w" by (rule conjunct2[OF rest])
  have v': "ri_value_adm U (ri_subst_expr s id v) D" by (rule ri_value_adm_subst[OF v s])
  have w': "ri_value_adm U (ri_subst_expr s id w) D" by (rule ri_value_adm_subst[OF w s])
  have p': "ri_poly_eq (ri_subst_expr s id v) (ri_subst_expr s id w)"
    by (rule ri_poly_eq_subst[OF p, where s = s])
  show ?thesis unfolding ri_value_eq_def by (rule conjI[OF v' conjI[OF w' p']])
qed

lemma ri_integer_closing_typed:
  fixes z :: "ri_vvar \<Rightarrow> int" and T :: "'d::ab_group_add ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_typed_vsubst T Map.empty (\<lambda>x. RI_C (of_int (z x)))"
proof -
  have empty: "finite (dom (Map.empty :: 'd::ab_group_add ri_vctx))"
    by (simp only: dom_empty finite.emptyI)
  have lit: "\<forall>x D. T x = Some D \<longrightarrow>
      ri_value_adm (Map.empty :: 'd::ab_group_add ri_vctx) (RI_C (of_int (z x))) D"
  proof (intro allI impI)
    fix x :: ri_vvar and D :: "'d::ab_group_add ri_dim"
    assume "T x = Some D"
    show "ri_value_adm (Map.empty :: 'd::ab_group_add ri_vctx) (RI_C (of_int (z x))) D"
      by (rule ri_value_adm.Lit)
  qed
  show ?thesis unfolding ri_typed_vsubst_def
    by (rule conjI[OF fin conjI[OF empty lit]])
qed

definition ri_closed_eval :: "ri_value_expression \<Rightarrow> real" where
  "ri_closed_eval v = ri_eval (\<lambda>_. 0) v"

lemma ri_closed_eval_independent:
  assumes closed: "ri_expr_vars v = {}"
  shows "ri_eval u v = ri_closed_eval v"
  unfolding ri_closed_eval_def
  by (rule ri_eval_cong) (simp add: closed)

lemma ri_integer_closing_eval:
  fixes z :: "ri_vvar \<Rightarrow> int"
  shows "ri_closed_eval (ri_subst_expr (\<lambda>x. RI_C (of_int (z x))) id v) =
     ri_eval (\<lambda>x. of_int (z x)) v"
  by (simp only: ri_closed_eval_def ri_eval_subst ri_eval.simps)

lemma ri_value_eq_closings_iff:
  assumes fin: "finite (dom T)" and v: "ri_value_adm T v D" and w: "ri_value_adm T w D"
  shows "ri_value_eq T D v w \<longleftrightarrow>
     (\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow>
       ri_closed_eval (ri_subst_expr s id v) = ri_closed_eval (ri_subst_expr s id w))"
proof
  assume eq: "ri_value_eq T D v w"
  have expand: "ri_value_eq T D v w \<longleftrightarrow>
      ri_value_adm T v D \<and> ri_value_adm T w D \<and> ri_poly_eq v w"
    by (simp only: ri_value_eq_def)
  have parts: "ri_value_adm T v D \<and> ri_value_adm T w D \<and> ri_poly_eq v w"
    by (rule iffD1[OF expand eq])
  have rest: "ri_value_adm T w D \<and> ri_poly_eq v w"
    by (rule conjunct2[OF parts])
  have p: "ri_poly_eq v w" by (rule conjunct2[OF rest])
  show "\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow>
       ri_closed_eval (ri_subst_expr s id v) = ri_closed_eval (ri_subst_expr s id w)"
  proof (intro allI impI)
    fix s :: "ri_vvar \<Rightarrow> ri_value_expression"
    assume "ri_typed_vsubst T Map.empty s"
    show "ri_closed_eval (ri_subst_expr s id v) = ri_closed_eval (ri_subst_expr s id w)"
      unfolding ri_closed_eval_def by (rule ri_eval_subst_eq[OF p, where s = s])
  qed
next
  assume h: "\<forall>s. ri_typed_vsubst T Map.empty s \<longrightarrow>
       ri_closed_eval (ri_subst_expr s id v) = ri_closed_eval (ri_subst_expr s id w)"
  have grid: "\<forall>z :: ri_vvar \<Rightarrow> int.
    ri_eval (\<lambda>a. of_int (z a)) v = ri_eval (\<lambda>a. of_int (z a)) w"
  proof (rule allI)
    fix z :: "ri_vvar \<Rightarrow> int"
    let ?s = "\<lambda>x. RI_C (of_int (z x)) :: ri_value_expression"
    have typed: "ri_typed_vsubst T Map.empty ?s"
      by (rule ri_integer_closing_typed[OF fin])
    have at: "ri_typed_vsubst T Map.empty ?s \<longrightarrow>
        ri_closed_eval (ri_subst_expr ?s id v) = ri_closed_eval (ri_subst_expr ?s id w)"
      by (rule spec[OF h])
    have eq: "ri_closed_eval (ri_subst_expr ?s id v) = ri_closed_eval (ri_subst_expr ?s id w)"
      by (rule mp[OF at typed])
    have left: "ri_closed_eval (ri_subst_expr ?s id v) = ri_eval (\<lambda>a. of_int (z a)) v"
      by (rule ri_integer_closing_eval)
    have right: "ri_closed_eval (ri_subst_expr ?s id w) = ri_eval (\<lambda>a. of_int (z a)) w"
      by (rule ri_integer_closing_eval)
    show "ri_eval (\<lambda>a. of_int (z a)) v = ri_eval (\<lambda>a. of_int (z a)) w"
      by (rule trans[OF left[symmetric] trans[OF eq right]])
  qed
  have p: "ri_poly_eq v w"
    by (rule iffD2[OF ri_poly_eq_grid_iff[where p = v and q = w] grid])
  show "ri_value_eq T D v w" unfolding ri_value_eq_def by (rule conjI[OF v conjI[OF w p]])
qed

text \<open>Extensional replacement under arbitrary resource reindexing.
  Carrier/subject bijections and admissibility are separate obligations;
  this is precisely the polynomial part, not a full operational theorem.\<close>

lemma ri_aggregate_reindex_eq:
  assumes eq: "ri_poly_eq (ri_reindex h (ri_res_expr k e)) (ri_res_expr j f)"
  shows "ri_poly_eq (ri_aggregate k e (u \<circ> h)) (ri_aggregate j f u)"
proof -
  have p: "ri_poly_eq (ri_subst_expr u of_int (ri_reindex h (ri_res_expr k e)))
        (ri_subst_expr u of_int (ri_res_expr j f))"
    by (rule ri_poly_eq_int_real_subst[OF eq, where s = u])
  show ?thesis unfolding ri_aggregate_polynomial
    by (rule p[unfolded ri_subst_reindex])
qed

end
