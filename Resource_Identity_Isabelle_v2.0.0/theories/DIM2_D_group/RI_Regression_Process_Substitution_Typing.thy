theory RI_Regression_Process_Substitution_Typing
  imports RI_Process_Substitution_Typing
    DIM2_Grade_Instances
begin

text \<open>Two genuine capture hazards and an explicitly non-injective
  free-name replacement. These examples exercise the graph constructors
  rather than assume the expected substitution results.\<close>

lemma ri_name_capture_example:
  fixes a b c :: ri_name
  assumes ab: "a \<noteq> b" and cb: "c \<noteq> b"
  shows "ri_proc_subst ((Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)) Map.empty
    ((Map.empty :: int dim2_pure ri_nctx)(b := Some RINameKind)) Map.empty (\<lambda>_. b) RI_X
    (RIPNew b RINameKind (RIPNOut a b)) (RIPNew c RINameKind (RIPNOut b c))"
proof -
  let ?G = "(Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)"
  let ?H = "(Map.empty :: int dim2_pure ri_nctx)(b := Some RINameKind)"
  let ?T = "Map.empty :: int dim2_pure ri_vctx"
  let ?g = "\<lambda>_::ri_name. b"
  have fg: "finite (dom ?G)" by simp
  have fh: "finite (dom ?H)" by simp
  have ft: "finite (dom ?T)" by simp
  have at: "\<forall>x K. ?G x = Some K \<longrightarrow> ?H (?g x) = Some K"
  proof (intro allI impI)
    fix x K assume h: "?G x = Some K"
    have k: "K = RINameKind" using h by (auto split: if_splits)
    show "?H (?g x) = Some K" by (simp only: k fun_upd_same)
  qed
  have m: "ri_typed_map ?G ?H ?g" unfolding ri_typed_map_def
    by (rule conjI[OF fg conjI[OF fh at]])
  have s: "ri_typed_vsubst ?T ?T RI_X" by (rule ri_typed_vsubst_id[OF ft])
  have pair: "ri_subst_pair ?G ?T ?H ?T ?g RI_X"
    unfolding ri_subst_pair_def by (rule conjI[OF m s])
  have src: "b \<notin> dom ?G" using ab by auto
  have dst: "c \<notin> dom ?H" using cb by simp
  let ?G' = "?G(b := Some RINameKind)"
  let ?H' = "?H(c := Some RINameKind)"
  let ?g' = "?g(b := c)"
  have lifted: "ri_subst_pair ?G' ?T ?H' ?T ?g' RI_X"
    by (rule ri_subst_pair_name_lift, rule pair, rule src, rule dst)
  have step: "ri_proc_subst ?G' ?T ?H' ?T ?g' RI_X (RIPNOut a b)
    (RIPNOut (?g' a) (?g' b))"
    by (rule ri_proc_subst.PSNOut[where K=RINameKind], rule lifted, simp add: ab, simp)
  have aa: "?g' a = b" using ab by simp
  have bb: "?g' b = c" by simp
  have body: "ri_proc_subst ?G' ?T ?H' ?T ?g' RI_X (RIPNOut a b) (RIPNOut b c)"
    by (rule step[unfolded aa bb])
  show ?thesis by (rule ri_proc_subst.PSNew, rule pair, rule src, rule dst, rule body)
qed

lemma ri_value_capture_example:
  fixes a :: ri_name and x y z :: ri_vvar and D :: "int dim2_pure ri_dim"
  assumes xy: "x \<noteq> y" and zy: "z \<noteq> y"
  shows "ri_proc_subst ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D)))
    ((Map.empty :: int dim2_pure ri_vctx)(x := Some D))
    ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D)))
    ((Map.empty :: int dim2_pure ri_vctx)(y := Some D)) id (\<lambda>_. RI_X y)
    (RIPVIn (RILeaf a) y (RIPVOut a (RI_Plus (RI_X x) (RI_X y))))
    (RIPVIn (RILeaf a) z (RIPVOut a (RI_Plus (RI_X y) (RI_X z))))"
proof -
  let ?G = "(Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D))"
  let ?T = "(Map.empty :: int dim2_pure ri_vctx)(x := Some D)"
  let ?U = "(Map.empty :: int dim2_pure ri_vctx)(y := Some D)"
  let ?s = "\<lambda>_::ri_vvar. (RI_X y :: ri_value_expression)"
  have fg: "finite (dom ?G)" by simp
  have ft: "finite (dom ?T)" by simp
  have fu: "finite (dom ?U)" by simp
  have m: "ri_typed_map ?G ?G id" by (rule ri_typed_map_id[OF fg])
  have at: "\<forall>w E. ?T w = Some E \<longrightarrow> ri_value_adm ?U (?s w) E"
  proof (intro allI impI)
    fix w E assume h: "?T w = Some E"
    have eq: "E = D" using h by (auto split: if_splits)
    show "ri_value_adm ?U (?s w) E" by (rule ri_value_adm.Var, simp add: eq)
  qed
  have s: "ri_typed_vsubst ?T ?U ?s" unfolding ri_typed_vsubst_def
    by (rule conjI[OF ft conjI[OF fu at]])
  have pair: "ri_subst_pair ?G ?T ?G ?U id ?s"
    unfolding ri_subst_pair_def by (rule conjI[OF m s])
  have src: "y \<notin> dom ?T" using xy by auto
  have dst: "z \<notin> dom ?U" using zy by simp
  let ?T' = "?T(y := Some D)"
  let ?U' = "?U(z := Some D)"
  let ?s' = "?s(y := RI_X z)"
  have lifted: "ri_subst_pair ?G ?T' ?G ?U' id ?s'"
    by (rule ri_subst_pair_value_lift, rule pair, rule src, rule dst)
  have vx: "ri_value_adm ?T' (RI_X x) D" by (rule ri_value_adm.Var, simp add: xy)
  have vy: "ri_value_adm ?T' (RI_X y) D" by (rule ri_value_adm.Var, simp)
  have v: "ri_value_adm ?T' (RI_Plus (RI_X x) (RI_X y)) D"
    by (rule ri_value_adm.Add, rule vx, rule vy)
  have step: "ri_proc_subst ?G ?T' ?G ?U' id ?s'
    (RIPVOut a (RI_Plus (RI_X x) (RI_X y)))
    (RIPVOut (id a) (ri_subst_expr ?s' id (RI_Plus (RI_X x) (RI_X y))))"
    by (rule ri_proc_subst.PSVOut[where D=D], rule lifted, simp, rule v)
  have body: "ri_proc_subst ?G ?T' ?G ?U' id ?s'
    (RIPVOut a (RI_Plus (RI_X x) (RI_X y)))
    (RIPVOut a (RI_Plus (RI_X y) (RI_X z)))"
    using step xy by simp
  have dim: "ri_input_dim ?G (RILeaf a) D" by (rule ri_input_dim.Leaf, simp)
  have whole: "ri_proc_subst ?G ?T ?G ?U id ?s
    (RIPVIn (RILeaf a) y (RIPVOut a (RI_Plus (RI_X x) (RI_X y))))
    (RIPVIn (ri_rename id (RILeaf a)) z (RIPVOut a (RI_Plus (RI_X y) (RI_X z))))"
    by (rule ri_proc_subst.PSVIn, rule pair, rule dim, rule src, rule dst, rule body)
  show ?thesis by (rule whole[unfolded ri_rename_id])
qed

lemma ri_noninjective_output_example:
  fixes G H :: "'d::{fs,ab_group_add} ri_nctx" and T U :: "'d ri_vctx"
  assumes p: "ri_subst_pair G T H U g s"
    and a: "G a = Some RINameKind" and b: "G b = Some RINameKind"
    and ne: "a \<noteq> b" and collapse: "g a = g b"
  shows "ri_proc_subst G T H U g s (RIPNOut a b) (RIPNOut (g a) (g a))"
proof -
  have step: "ri_proc_subst G T H U g s (RIPNOut a b) (RIPNOut (g a) (g b))"
    by (rule ri_proc_subst.PSNOut[where K=RINameKind], rule p, rule a, rule b)
  show ?thesis by (rule step[unfolded collapse[symmetric]])
qed

end
