theory RI_Static_Equivariance
  imports RI_Context_Extension
begin

text \<open>Transport of the static judgements along a permutation, and its
  inverse. Finite contexts are retained as explicit hypotheses. The
  permutations here witness a special case of the general typed maps.\<close>

lemma ri_typed_map_perm:
  fixes G :: "'d ri_nctx"
  assumes fin: "finite (dom G)"
  shows "ri_typed_map G (p \<bullet> G) (\<lambda>a. p \<bullet> a)"
proof -
  have fp: "finite (dom (p \<bullet> G))" by (rule ri_ctx_perm_finite[OF fin])
  have at: "\<forall>a K. G a = Some K \<longrightarrow> (p \<bullet> G) (p \<bullet> a) = Some K"
    by (intro allI impI, simp only: ri_ctx_perm_at)
  show ?thesis unfolding ri_typed_map_def by (rule conjI[OF fin conjI[OF fp at]])
qed

lemma ri_typed_vsubst_perm:
  fixes T :: "'d ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_typed_vsubst T (p \<bullet> T) (\<lambda>x. RI_X (p \<bullet> x))"
proof -
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have at: "\<forall>x D. T x = Some D \<longrightarrow> ri_value_adm (p \<bullet> T) (RI_X (p \<bullet> x)) D"
  proof (intro allI impI)
    fix x D assume h: "T x = Some D"
    show "ri_value_adm (p \<bullet> T) (RI_X (p \<bullet> x)) D"
      by (rule ri_value_adm.Var, simp only: ri_ctx_perm_at h)
  qed
  show ?thesis unfolding ri_typed_vsubst_def by (rule conjI[OF fin conjI[OF fp at]])
qed

lemma ri_value_subst_perm:
  fixes v :: ri_value_expression
  shows "ri_subst_expr (\<lambda>x. RI_X (p \<bullet> x)) id v = p \<bullet> v"
  by (induction v) (simp_all only: ri_subst_expr.simps ri_expr_perm id_apply)

lemma ri_vcond_subst_perm:
  fixes c :: ri_vcond
  shows "ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c = p \<bullet> c"
proof -
  have at: "ri_vatom_subst (\<lambda>x. RI_X (p \<bullet> x)) a = p \<bullet> a"
    for a :: ri_vatom
  proof -
    obtain b v w where a: "a = (b,(v,w))" by (cases a) (auto split: prod.splits)
    show ?thesis unfolding a by (simp add: permute_prod.simps permute_pure ri_value_subst_perm)
  qed
  have funs: "(ri_vatom_subst (\<lambda>x. RI_X (p \<bullet> x)) :: ri_vatom \<Rightarrow> ri_vatom) =
      (\<lambda>a. p \<bullet> a)"
  proof (rule ext)
    fix a :: ri_vatom
    show "ri_vatom_subst (\<lambda>x. RI_X (p \<bullet> x)) a = p \<bullet> a"
      by (rule at)
  qed
  show ?thesis
    unfolding ri_vcond_subst_def permute_ri_guard_def funs by (rule refl)
qed

lemma ri_input_dim_perm_forward:
  assumes fin: "finite (dom G)" and d: "ri_input_dim G e D"
  shows "ri_input_dim (p \<bullet> G) (p \<bullet> e) D"
proof -
  have h: "ri_input_dim (p \<bullet> G) (ri_rename (\<lambda>a. p \<bullet> a) e) D"
    by (rule ri_input_dim_rename, rule d, rule ri_typed_map_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_rename_permutation])
qed
lemma ri_value_adm_perm_forward:
  assumes fin: "finite (dom T)" and d: "ri_value_adm T v D"
  shows "ri_value_adm (p \<bullet> T) (p \<bullet> v) D"
proof -
  have h: "ri_value_adm (p \<bullet> T) (ri_subst_expr (\<lambda>x. RI_X (p \<bullet> x)) id v) D"
    by (rule ri_value_adm_subst, rule d, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_value_subst_perm])
qed
lemma ri_value_eq_perm_forward:
  assumes fin: "finite (dom T)" and d: "ri_value_eq T D v w"
  shows "ri_value_eq (p \<bullet> T) D (p \<bullet> v) (p \<bullet> w)"
proof -
  have h: "ri_value_eq (p \<bullet> T) D
      (ri_subst_expr (\<lambda>x. RI_X (p \<bullet> x)) id v)
      (ri_subst_expr (\<lambda>x. RI_X (p \<bullet> x)) id w)"
    by (rule ri_value_eq_subst, rule d, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_value_subst_perm])
qed

lemma ri_ncond_wf_perm_forward:
  assumes fin: "finite (dom G)" and d: "ri_ncond_wf G c"
  shows "ri_ncond_wf (p \<bullet> G) (p \<bullet> c)"
proof -
  have h: "ri_ncond_wf (p \<bullet> G) (ri_ncond_rename (\<lambda>a. p \<bullet> a) c)"
    by (rule ri_ncond_wf_rename, rule d, rule ri_typed_map_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_ncond_rename_perm])
qed
lemma ri_vcond_wf_perm_forward:
  assumes fin: "finite (dom T)" and d: "ri_vcond_wf T c"
  shows "ri_vcond_wf (p \<bullet> T) (p \<bullet> c)"
proof -
  have h: "ri_vcond_wf (p \<bullet> T) (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c)"
    by (rule ri_vcond_wf_subst, rule d, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_vcond_subst_perm])
qed
lemma ri_ncond_eq_perm_forward:
  assumes fin: "finite (dom G)" and d: "ri_ncond_eq G c d"
  shows "ri_ncond_eq (p \<bullet> G) (p \<bullet> c) (p \<bullet> d)"
proof -
  have h: "ri_ncond_eq (p \<bullet> G) (ri_ncond_rename (\<lambda>a. p \<bullet> a) c)
      (ri_ncond_rename (\<lambda>a. p \<bullet> a) d)"
    by (rule ri_ncond_eq_rename, rule d, rule ri_typed_map_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_ncond_rename_perm])
qed
lemma ri_vcond_eq_perm_forward:
  assumes fin: "finite (dom T)" and d: "ri_vcond_eq T c d"
  shows "ri_vcond_eq (p \<bullet> T) (p \<bullet> c) (p \<bullet> d)"
proof -
  have h: "ri_vcond_eq (p \<bullet> T) (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c)
      (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) d)"
    by (rule ri_vcond_eq_subst, rule d, rule ri_typed_vsubst_perm, rule fin)
  show ?thesis by (rule h[unfolded ri_vcond_subst_perm])
qed

lemma ri_input_dim_perm_iff:
  fixes G :: "'d ri_nctx"
  assumes fin: "finite (dom G)"
  shows "ri_input_dim (p \<bullet> G) (p \<bullet> e) D \<longleftrightarrow> ri_input_dim G e D"
proof (rule iffI)
  assume h: "ri_input_dim (p \<bullet> G) (p \<bullet> e) D"
  have fp: "finite (dom (p \<bullet> G))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_input_dim ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> e)) D"
    by (rule ri_input_dim_perm_forward, rule fp, rule h)
  show "ri_input_dim G e D" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_input_dim G e D"
  show "ri_input_dim (p \<bullet> G) (p \<bullet> e) D" by (rule ri_input_dim_perm_forward, rule fin, rule h)
qed

lemma ri_value_adm_perm_iff:
  fixes T :: "'d ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_value_adm (p \<bullet> T) (p \<bullet> v) D \<longleftrightarrow> ri_value_adm T v D"
proof (rule iffI)
  assume h: "ri_value_adm (p \<bullet> T) (p \<bullet> v) D"
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_value_adm ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> v)) D"
    by (rule ri_value_adm_perm_forward, rule fp, rule h)
  show "ri_value_adm T v D" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_value_adm T v D"
  show "ri_value_adm (p \<bullet> T) (p \<bullet> v) D" by (rule ri_value_adm_perm_forward, rule fin, rule h)
qed

lemma ri_value_eq_perm_iff:
  fixes T :: "'d ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_value_eq (p \<bullet> T) D (p \<bullet> v) (p \<bullet> w) \<longleftrightarrow> ri_value_eq T D v w"
proof (rule iffI)
  assume h: "ri_value_eq (p \<bullet> T) D (p \<bullet> v) (p \<bullet> w)"
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_value_eq ((-p) \<bullet> (p \<bullet> T)) D ((-p) \<bullet> (p \<bullet> v)) ((-p) \<bullet> (p \<bullet> w))"
    by (rule ri_value_eq_perm_forward, rule fp, rule h)
  show "ri_value_eq T D v w" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_value_eq T D v w"
  show "ri_value_eq (p \<bullet> T) D (p \<bullet> v) (p \<bullet> w)" by (rule ri_value_eq_perm_forward, rule fin, rule h)
qed

lemma ri_ncond_wf_perm_iff:
  fixes G :: "'d ri_nctx"
  assumes fin: "finite (dom G)"
  shows "ri_ncond_wf (p \<bullet> G) (p \<bullet> c) \<longleftrightarrow> ri_ncond_wf G c"
proof (rule iffI)
  assume h: "ri_ncond_wf (p \<bullet> G) (p \<bullet> c)"
  have fp: "finite (dom (p \<bullet> G))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_ncond_wf ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> c))"
    by (rule ri_ncond_wf_perm_forward, rule fp, rule h)
  show "ri_ncond_wf G c" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_ncond_wf G c"
  show "ri_ncond_wf (p \<bullet> G) (p \<bullet> c)" by (rule ri_ncond_wf_perm_forward, rule fin, rule h)
qed

lemma ri_vcond_wf_perm_iff:
  fixes T :: "'d ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_vcond_wf (p \<bullet> T) (p \<bullet> c) \<longleftrightarrow> ri_vcond_wf T c"
proof (rule iffI)
  assume h: "ri_vcond_wf (p \<bullet> T) (p \<bullet> c)"
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_vcond_wf ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> c))"
    by (rule ri_vcond_wf_perm_forward, rule fp, rule h)
  show "ri_vcond_wf T c" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_vcond_wf T c"
  show "ri_vcond_wf (p \<bullet> T) (p \<bullet> c)" by (rule ri_vcond_wf_perm_forward, rule fin, rule h)
qed

lemma ri_ncond_eq_perm_iff:
  fixes G :: "'d ri_nctx"
  assumes fin: "finite (dom G)"
  shows "ri_ncond_eq (p \<bullet> G) (p \<bullet> c) (p \<bullet> d) \<longleftrightarrow> ri_ncond_eq G c d"
proof (rule iffI)
  assume h: "ri_ncond_eq (p \<bullet> G) (p \<bullet> c) (p \<bullet> d)"
  have fp: "finite (dom (p \<bullet> G))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_ncond_eq ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> c)) ((-p) \<bullet> (p \<bullet> d))"
    by (rule ri_ncond_eq_perm_forward, rule fp, rule h)
  show "ri_ncond_eq G c d" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_ncond_eq G c d"
  show "ri_ncond_eq (p \<bullet> G) (p \<bullet> c) (p \<bullet> d)" by (rule ri_ncond_eq_perm_forward, rule fin, rule h)
qed

lemma ri_vcond_eq_perm_iff:
  fixes T :: "'d ri_vctx"
  assumes fin: "finite (dom T)"
  shows "ri_vcond_eq (p \<bullet> T) (p \<bullet> c) (p \<bullet> d) \<longleftrightarrow> ri_vcond_eq T c d"
proof (rule iffI)
  assume h: "ri_vcond_eq (p \<bullet> T) (p \<bullet> c) (p \<bullet> d)"
  have fp: "finite (dom (p \<bullet> T))" by (rule ri_ctx_perm_finite[OF fin])
  have inverse_step: "ri_vcond_eq ((-p) \<bullet> (p \<bullet> T)) ((-p) \<bullet> (p \<bullet> c)) ((-p) \<bullet> (p \<bullet> d))"
    by (rule ri_vcond_eq_perm_forward, rule fp, rule h)
  show "ri_vcond_eq T c d" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_vcond_eq T c d"
  show "ri_vcond_eq (p \<bullet> T) (p \<bullet> c) (p \<bullet> d)" by (rule ri_vcond_eq_perm_forward, rule fin, rule h)
qed

end
