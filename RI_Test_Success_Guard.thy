theory RI_Test_Success_Guard
  imports RI_Test_Provider_Partition
begin

text \<open>Exact value of a closed aggregate, independently of the closing
  substitution. The success guard is the actual FV157 guard, not a new
  transition rule.\<close>
lemma ri_test_closed_subst_eval:
  assumes cl: "ri_expr_vars v = {}"
  shows "ri_closed_eval (ri_subst_expr t id v) = ri_closed_eval v"
  unfolding ri_closed_subst_eval
  by (rule ri_closed_eval_independent, rule cl)

lemma ri_test_closed_guard_true:
  assumes cl: "ri_expr_vars v = {}"
    and ev: "ri_closed_eval v = of_int c"
  shows "ri_vverdict T (ri_veq_atom v (RI_C (of_int c))) = RITrue"
proof (rule ri_vverdict_true_iff[THEN iffD2])
  show "\<forall>t. ri_typed_vsubst T Map.empty t \<longrightarrow>
    ri_vsat t (ri_veq_atom v (RI_C (of_int c)))"
  proof (intro allI impI)
    fix t :: "ri_vvar \<Rightarrow> ri_value_expression"
    assume "ri_typed_vsubst T Map.empty t"
    have l: "ri_closed_eval (ri_subst_expr t id v) = of_int c"
      by (rule trans, rule ri_test_closed_subst_eval[OF cl], rule ev)
    have r: "ri_closed_eval (ri_subst_expr t id (RI_C (of_int c))) = of_int c"
      by (simp only: ri_subst_expr.simps id_apply ri_closed_eval_def ri_eval.simps)
    have eq: "ri_closed_eval (ri_subst_expr t id v) =
      ri_closed_eval (ri_subst_expr t id (RI_C (of_int c)))"
      by (rule trans[OF l r[symmetric]])
    show "ri_vsat t (ri_veq_atom v (RI_C (of_int c)))"
      unfolding ri_vsat_atoms(1) by (fact eq)
  qed
qed

lemma ri_test_closed_guard_true_iff:
  assumes cl: "ri_expr_vars v = {}" and ft: "finite (dom T)"
  shows "ri_vverdict T (ri_veq_atom v (RI_C (of_int c))) = RITrue
    \<longleftrightarrow> ri_closed_eval v = of_int c"
proof (rule iffI)
  assume tr: "ri_vverdict T (ri_veq_atom v (RI_C (of_int c))) = RITrue"
  have all: "\<forall>t. ri_typed_vsubst T Map.empty t \<longrightarrow>
    ri_vsat t (ri_veq_atom v (RI_C (of_int c)))"
    by (rule ri_vverdict_true_iff[THEN iffD1], rule tr)
  let ?t = "\<lambda>x::ri_vvar. RI_C (0::real)"
  have typed: "ri_typed_vsubst T Map.empty ?t"
    by (rule ri_literal_closing[OF ft])
  note point = all[THEN spec[where x="?t"]]
  have sat: "ri_vsat ?t (ri_veq_atom v (RI_C (of_int c)))"
    by (rule mp[OF point typed])
  have l: "ri_closed_eval (ri_subst_expr ?t id v) = ri_closed_eval v"
    by (rule ri_test_closed_subst_eval[OF cl])
  have r: "ri_closed_eval (ri_subst_expr ?t id (RI_C (of_int c))) = of_int c"
    by (simp only: ri_subst_expr.simps id_apply ri_closed_eval_def ri_eval.simps)
  have eq: "ri_closed_eval (ri_subst_expr ?t id v) =
      ri_closed_eval (ri_subst_expr ?t id (RI_C (of_int c)))"
    by (fact sat[unfolded ri_vsat_atoms(1)])
  show "ri_closed_eval v = of_int c" by (rule eq[unfolded l r])
next
  assume ev: "ri_closed_eval v = of_int c"
  show "ri_vverdict T (ri_veq_atom v (RI_C (of_int c))) = RITrue"
    by (rule ri_test_closed_guard_true[OF cl ev])
qed

lemma ri_test_eq_guard_wf:
  assumes a: "ri_value_adm T v D"
  shows "ri_vcond_wf T (ri_veq_atom v (RI_C (of_int c)))"
proof -
  have b: "ri_value_adm T (RI_C (of_int c)) D" by (rule ri_value_adm.Lit)
  show ?thesis unfolding ri_vcond_wf_rules ri_vatom_wf.simps
    by (rule exI[where x=D], rule conjI[OF a b])
qed

lemma ri_test_guard_subst:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and fr: "x \<notin> dom T" and a: "ri_value_adm T v D"
    and suc: "G s = Some (RIValueKind E)"
  shows "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v))
    (RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))
    (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
proof -
  let ?U = "T(x := Some D)"
  let ?t = "RI_X(x := v)"
  have nm: "ri_typed_map G G id" by (rule ri_typed_map_id[OF fg])
  have vm: "ri_typed_vsubst ?U T ?t" by (rule ri_value_receive_map[OF ft fr a])
  have pair: "ri_subst_pair G ?U G T id ?t" unfolding ri_subst_pair_def
    by (rule conjI[OF nm vm])
  have vx: "ri_value_adm ?U (RI_X x) D" by (rule ri_value_adm.Var, simp)
  have cond: "ri_vcond_wf ?U (ri_veq_atom (RI_X x) (RI_C (of_int c)))"
    by (rule ri_test_eq_guard_wf[OF vx])
  have zero: "ri_value_adm ?U (RI_C 0) E" by (rule ri_value_adm.Lit)
  have out: "ri_proc_subst G ?U G T id ?t (RIPVOut s (RI_C 0))
      (RIPVOut (id s) (ri_subst_expr ?t id (RI_C 0)))"
    by (rule ri_proc_subst.PSVOut, rule pair, rule suc, rule zero)
  have step: "ri_proc_subst G ?U G T id ?t
      (RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))
      (RIPVGuard (ri_vcond_subst ?t (ri_veq_atom (RI_X x) (RI_C (of_int c))))
        (RIPVOut (id s) (ri_subst_expr ?t id (RI_C 0))))"
    by (rule ri_proc_subst.PSVGuard, rule pair, rule cond, rule out)
  have guard_eq: "ri_vcond_subst ?t (ri_veq_atom (RI_X x) (RI_C (of_int c))) =
      ri_veq_atom v (RI_C (of_int c))"
    by (simp only: ri_vcond_subst_def ri_guard_map.simps ri_vatom_subst.simps
        ri_subst_expr.simps fun_upd_same id_apply)
  have value_eq: "ri_subst_expr ?t id (RI_C (0::real) :: ri_value_expression) = RI_C 0"
    by (simp only: ri_subst_expr.simps id_apply)
  have name_eq: "id s = s" by (rule id_apply)
  from step show ?thesis by (simp only: guard_eq value_eq name_eq)
qed

text \<open>Local reflection for the selected integer payload. This is not
  the converse of operational adequacy: it assumes the actual matching
  has already been extracted from a reduction.\<close>
lemma ri_selected_guard_reflects_model:
  assumes inj: "inj_on i (ri_resources k e)"
    and img: "i ` ri_resources k e \<subseteq> Os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and ft: "finite (dom T)"
    and tr: "ri_vverdict T (ri_veq_atom
       (ri_aggregate k e (\<lambda>r. RI_C (of_int (z (i r))))) (RI_C (of_int c))) = RITrue"
  shows "ri_input_models k e Os subj z c"
proof -
  let ?v = "ri_aggregate k e (\<lambda>r. RI_C (of_int (z (i r))))"
  have cl0: "ri_expr_vars (ri_aggregate k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))) = {}"
    by (rule ri_integer_aggregate_closed)
  have cl: "ri_expr_vars ?v = {}" by (fact cl0[unfolded comp_apply])
  have ev: "ri_closed_eval ?v = of_int c"
    by (rule ri_test_closed_guard_true_iff[OF cl ft, THEN iffD1], rule tr)
  have val0: "ri_closed_eval (ri_aggregate k e (\<lambda>r. RI_C (of_int ((z \<circ> i) r)))) =
      of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
    by (rule ri_integer_aggregate_eval[where z="z \<circ> i" and k=k and e=e])
  have val: "ri_closed_eval ?v = of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
    using val0 by (simp only: comp_apply)
  have eq: "of_int (ri_eval (z \<circ> i) (ri_res_expr k e)) = (of_int c :: real)"
    by (rule trans[OF val[symmetric] ev])
  have result: "ri_eval (z \<circ> i) (ri_res_expr k e) = c" using eq by simp
  show ?thesis by (rule ri_pres_modelsI[where i=i], rule inj, rule img, rule inc, rule result)
qed

end
