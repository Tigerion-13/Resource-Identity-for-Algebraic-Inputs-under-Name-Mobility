theory RI_Value_Map_Equivalence
  imports RI_Static_Strengthening
begin

text \<open>Pointwise typed value equivalence on the declared source
coordinates, not equality of total HOL functions. The maps may differ
arbitrarily outside the source domain.\<close>

definition ri_vmaps_equiv where
  "ri_vmaps_equiv T U s t \<longleftrightarrow>
    (\<forall>x D. T x = Some D \<longrightarrow> ri_value_eq U D (s x) (t x))"

lemma ri_vmaps_equiv_at:
  assumes ag: "ri_vmaps_equiv T U s t" and dec: "T x = Some D"
  shows "ri_value_eq U D (s x) (t x)"
proof -
  note point = ag[unfolded ri_vmaps_equiv_def, THEN spec[where x=x], THEN spec[where x=D]]
  show ?thesis by (rule mp, rule point, rule dec)
qed

lemma ri_value_eq_self:
  assumes adm: "ri_value_adm T v D"
  shows "ri_value_eq T D v v"
  unfolding ri_value_eq_def by (rule conjI, rule adm, rule conjI, rule adm, rule ri_poly_eq_refl)

lemma ri_vmaps_equiv_lift:
  assumes ag: "ri_vmaps_equiv T U s t" and fu: "finite (dom U)"
    and fresh: "y \<notin> dom U"
  shows "ri_vmaps_equiv (T(x := Some D)) (U(y := Some D))
            (s(x := RI_X y)) (t(x := RI_X y))"
proof (unfold ri_vmaps_equiv_def, intro allI impI)
  fix z E assume dec: "(T(x := Some D)) z = Some E"
  show "ri_value_eq (U(y := Some D)) E ((s(x := RI_X y)) z) ((t(x := RI_X y)) z)"
  proof (cases "z = x")
    case True
    have ed: "E = D" using dec True by simp
    have adm: "ri_value_adm (U(y := Some D)) (RI_X y) D"
      by (rule ri_value_adm.Var, rule fun_upd_same)
    have ev: "ri_value_eq (U(y := Some D)) D (RI_X y) (RI_X y)"
      by (rule ri_value_eq_self, rule adm)
    show ?thesis unfolding True ed fun_upd_same by (fact ev)
  next
    case False
    have old: "T z = Some E" using dec False by simp
    have ev: "ri_value_eq U E (s z) (t z)"
      by (rule ri_vmaps_equiv_at, rule ag, rule old)
    have ext: "ri_ctx_extends U (U(y := Some D))"
      by (rule ri_ctx_fresh_extend, rule fresh)
    have fu': "finite (dom (U(y := Some D)))"
      by (rule ri_ctx_update_finite, rule fu)
    have ev': "ri_value_eq (U(y := Some D)) E (s z) (t z)"
      by (rule ri_value_eq_weaken, rule fu, rule fu', rule ext, rule ev)
    show ?thesis using ev' False by (simp only: fun_upd_apply if_False)
  qed
qed

lemma ri_vmaps_equiv_receive:
  assumes eq: "ri_value_eq T D v w"
  shows "ri_vmaps_equiv (T(x := Some D)) T (RI_X(x := v)) (RI_X(x := w))"
proof (unfold ri_vmaps_equiv_def, intro allI impI)
  fix y E assume dec: "(T(x := Some D)) y = Some E"
  show "ri_value_eq T E ((RI_X(x := v)) y) ((RI_X(x := w)) y)"
  proof (cases "y = x")
    case True
    have ed: "E = D" using dec True by simp
    show ?thesis unfolding True ed fun_upd_same by (fact eq)
  next
    case False
    have old: "T y = Some E" using dec False by simp
    have adm: "ri_value_adm T (RI_X y) E" by (rule ri_value_adm.Var, rule old)
    have ev: "ri_value_eq T E (RI_X y) (RI_X y)"
      by (rule ri_value_eq_self, rule adm)
    show ?thesis using ev False by (simp only: fun_upd_apply if_False)
  qed
qed

lemma ri_vmaps_eval_agree:
  assumes ag: "ri_vmaps_equiv T U s t" and adm: "ri_value_adm T v D"
  shows "ri_eval (\<lambda>x. ri_eval u (s x)) v = ri_eval (\<lambda>x. ri_eval u (t x)) v"
proof (rule ri_eval_cong)
  fix x assume xv: "x \<in> ri_expr_vars v"
  have sub: "ri_expr_vars v \<subseteq> dom T" by (rule ri_value_vars_declared, rule adm)
  have mem: "x \<in> dom T" by (rule subsetD, rule sub, rule xv)
  from mem obtain E where decl: "T x = Some E" unfolding dom_def by auto
  have eq: "ri_value_eq U E (s x) (t x)"
    by (rule ri_vmaps_equiv_at, rule ag, rule decl)
  have poly: "ri_poly_eq (s x) (t x)" using eq unfolding ri_value_eq_def by (rule conjunct2[THEN conjunct2])
  show "(\<lambda>x. ri_eval u (s x)) x = (\<lambda>x. ri_eval u (t x)) x"
    by (rule ri_poly_eq_eval, rule poly)
qed

lemma ri_vmaps_expr_equiv:
  assumes ag: "ri_vmaps_equiv T U s t" and adm: "ri_value_adm T v D"
    and sm: "ri_typed_vsubst T U s" and tm: "ri_typed_vsubst T U t"
  shows "ri_value_eq U D (ri_subst_expr s id v) (ri_subst_expr t id v)"
proof -
  have av: "ri_value_adm U (ri_subst_expr s id v) D"
    by (rule ri_value_adm_subst, rule adm, rule sm)
  have bv: "ri_value_adm U (ri_subst_expr t id v) D"
    by (rule ri_value_adm_subst, rule adm, rule tm)
  have poly: "ri_poly_eq (ri_subst_expr s id v) (ri_subst_expr t id v)"
    unfolding ri_poly_eq_eval_iff
  proof (rule allI)
    fix u
    show "ri_eval u (ri_subst_expr s id v) = ri_eval u (ri_subst_expr t id v)"
      unfolding ri_eval_subst by (rule ri_vmaps_eval_agree, rule ag, rule adm)
  qed
  show ?thesis unfolding ri_value_eq_def
    by (rule conjI, rule av, rule conjI, rule bv, rule poly)
qed

lemma ri_vmaps_guard_truth:
  assumes ag: "ri_vmaps_equiv T U s t" and wf: "ri_vcond_wf T c"
  shows "ri_vtruth u (ri_vcond_subst s c) = ri_vtruth u (ri_vcond_subst t c)"
proof -
  have same: "ri_vtruth (\<lambda>x. ri_eval u (s x)) c = ri_vtruth (\<lambda>x. ri_eval u (t x)) c"
    unfolding ri_vtruth_def
  proof (rule ri_guard_eval_cong)
  fix a assume mem: "a \<in> ri_guard_atoms c"
  have atoms: "\<forall>a\<in>ri_guard_atoms c. ri_vatom_wf T a"
    using wf unfolding ri_vcond_wf_def .
  have aw: "ri_vatom_wf T a" by (rule bspec, rule atoms, rule mem)
  obtain b v w where shape: "a = (b,(v,w))" by (cases a) (auto split: prod.splits)
  from aw obtain D where av: "ri_value_adm T v D" and bv: "ri_value_adm T w D"
    unfolding shape ri_vatom_wf.simps by (elim exE conjE)
  have ev: "ri_eval (\<lambda>x. ri_eval u (s x)) v = ri_eval (\<lambda>x. ri_eval u (t x)) v"
    by (rule ri_vmaps_eval_agree, rule ag, rule av)
  have ew: "ri_eval (\<lambda>x. ri_eval u (s x)) w = ri_eval (\<lambda>x. ri_eval u (t x)) w"
    by (rule ri_vmaps_eval_agree, rule ag, rule bv)
  show "ri_vatom_truth (\<lambda>x. ri_eval u (s x)) a = ri_vatom_truth (\<lambda>x. ri_eval u (t x)) a"
    unfolding shape ri_vatom_truth.simps by (simp only: ev ew)
  qed
  show ?thesis unfolding ri_vtruth_subst by (fact same)
qed

lemma ri_vmaps_guard_equiv:
  assumes ag: "ri_vmaps_equiv T U s t" and wf: "ri_vcond_wf T c"
    and sm: "ri_typed_vsubst T U s" and tm: "ri_typed_vsubst T U t"
  shows "ri_vcond_eq U (ri_vcond_subst s c) (ri_vcond_subst t c)"
proof -
  have av: "ri_vcond_wf U (ri_vcond_subst s c)"
    by (rule ri_vcond_wf_subst, rule wf, rule sm)
  have bv: "ri_vcond_wf U (ri_vcond_subst t c)"
    by (rule ri_vcond_wf_subst, rule wf, rule tm)
  have test: "\<forall>z. ri_typed_vsubst U Map.empty z \<longrightarrow>
      ri_vsat z (ri_vcond_subst s c) = ri_vsat z (ri_vcond_subst t c)"
  proof (intro allI impI)
    fix z assume "ri_typed_vsubst U Map.empty z"
    show "ri_vsat z (ri_vcond_subst s c) = ri_vsat z (ri_vcond_subst t c)"
      unfolding ri_vsat_def by (rule ri_vmaps_guard_truth, rule ag, rule wf)
  qed
  show ?thesis unfolding ri_vcond_eq_def by (rule conjI, rule av, rule conjI, rule bv, rule test)
qed

end
