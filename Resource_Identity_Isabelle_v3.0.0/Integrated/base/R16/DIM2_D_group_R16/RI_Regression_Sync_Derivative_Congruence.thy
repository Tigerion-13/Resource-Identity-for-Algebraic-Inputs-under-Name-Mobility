theory RI_Regression_Sync_Derivative_Congruence
  imports RI_Sync_Derivative_Congruence
begin

text \<open>Cancellation of an open payload is semantic, not syntactic.
The same receive comparison works under an arbitrary typed continuation,
including nested name and value binders.\<close>
lemma ri_open_cancellation_value_eq:
  assumes decl: "T y = Some D"
  shows "ri_value_eq T D (RI_Plus (RI_X y) (RI_Minus (RI_X y))) (RI_C 0)"
proof -
  have v: "ri_value_adm T (RI_X y) D" by (rule ri_value_adm.Var, rule decl)
  have nv: "ri_value_adm T (RI_Minus (RI_X y)) D" by (rule ri_value_adm.Neg, rule v)
  have av: "ri_value_adm T (RI_Plus (RI_X y) (RI_Minus (RI_X y))) D"
    by (rule ri_value_adm.Add, rule v, rule nv)
  show ?thesis unfolding ri_value_eq_def
    by (rule conjI, rule av, rule conjI, rule ri_value_adm.Lit, rule ri_poly_cancel)
qed

lemma ri_open_cancellation_under_value_binder:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx"
  assumes wf: "ri_proc_wf G (T(x := Some D)) (RIPVIn e b P)"
    and ft: "finite (dom T)" and fresh: "x \<notin> dom T"
    and decl: "T y = Some D"
  shows "ri_sc G T
    (ri_psubst G (T(x := Some D)) G T id
      (RI_X(x := RI_Plus (RI_X y) (RI_Minus (RI_X y)))) (RIPVIn e b P))
    (ri_psubst G (T(x := Some D)) G T id
      (RI_X(x := RI_C 0)) (RIPVIn e b P))"
proof -
  have eq: "ri_value_eq T D (RI_Plus (RI_X y) (RI_Minus (RI_X y))) (RI_C 0)"
    by (rule ri_open_cancellation_value_eq, rule decl)
  show ?thesis by (rule ri_psubst_value_receive_cong[
      where G=G and T=T and x=x and D=D and P="RIPVIn e b P"
        and v="RI_Plus (RI_X y) (RI_Minus (RI_X y))" and w="RI_C 0"],
      rule wf, rule ft, rule fresh, rule eq)
qed

end
