theory RI_Regression_Substitution_Function
  imports RI_Substitution_Composition_Properties
    RI_Regression_Substitution_Functionality
begin

text \<open>Two actual successive capture-avoiding substitutions, with the
second free image colliding with the first chosen binder. These regressions
use the actual graph composition theorem and the graph-to-function bridge.
The weakening regression also adds a declaration that collides with the
old private binder (with an arbitrary kind).\<close>

lemma ri_name_capture_twice:
  fixes a b c d :: ri_name
  assumes ab: "a \<noteq> b" and bc: "b \<noteq> c" and dc: "d \<noteq> c"
  shows "ri_psubst ((Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)) Map.empty
      ((Map.empty :: int dim2_pure ri_nctx)(c := Some RINameKind)) Map.empty (\<lambda>_. c) RI_X
      (RIPNew b RINameKind (RIPNOut a b)) = RIPNew d RINameKind (RIPNOut c d)"
proof -
  let ?G = "(Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)"
  let ?H = "(Map.empty :: int dim2_pure ri_nctx)(b := Some RINameKind)"
  let ?J = "(Map.empty :: int dim2_pure ri_nctx)(c := Some RINameKind)"
  let ?T = "Map.empty :: int dim2_pure ri_vctx"
  let ?P = "RIPNew b RINameKind (RIPNOut a b)"
  let ?Q = "RIPNew c RINameKind (RIPNOut b c)"
  let ?R = "RIPNew d RINameKind (RIPNOut c d)"
  have cb: "c \<noteq> b" using bc by auto
  have r: "ri_proc_subst ?G ?T ?H ?T (\<lambda>_. b) RI_X ?P ?Q"
    by (rule ri_name_capture_example[OF ab cb])
  have r': "ri_proc_subst ?H ?T ?J ?T (\<lambda>_. c) RI_X ?Q ?R"
    by (rule ri_name_capture_example[OF bc dc])
  have comp: "ri_proc_subst ?G ?T ?J ?T ((\<lambda>_::ri_name. c) \<circ> (\<lambda>_::ri_name. b))
      (ri_vmap_comp RI_X RI_X) ?P ?R"
    by (rule ri_proc_subst_comp[OF r r'])
  have ne: "((\<lambda>_::ri_name. c) \<circ> (\<lambda>_::ri_name. b)) = (\<lambda>_::ri_name. c)"
    by (rule ext) simp
  show ?thesis by (rule ri_psubst_eq[OF comp[unfolded ne ri_vmap_comp_left_id]])
qed

lemma ri_value_capture_twice:
  fixes a :: ri_name and x y z w :: ri_vvar and D :: "int dim2_pure ri_dim"
  assumes xy: "x \<noteq> y" and yz: "y \<noteq> z" and wz: "w \<noteq> z"
  shows "ri_psubst ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D)))
      ((Map.empty :: int dim2_pure ri_vctx)(x := Some D))
      ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D)))
      ((Map.empty :: int dim2_pure ri_vctx)(z := Some D)) id (\<lambda>_. RI_X z)
      (RIPVIn (RILeaf a) y (RIPVOut a (RI_Plus (RI_X x) (RI_X y)))) =
      RIPVIn (RILeaf a) w (RIPVOut a (RI_Plus (RI_X z) (RI_X w)))"
proof -
  let ?G = "(Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D))"
  let ?T = "(Map.empty :: int dim2_pure ri_vctx)(x := Some D)"
  let ?U = "(Map.empty :: int dim2_pure ri_vctx)(y := Some D)"
  let ?W = "(Map.empty :: int dim2_pure ri_vctx)(z := Some D)"
  let ?P = "RIPVIn (RILeaf a) y (RIPVOut a (RI_Plus (RI_X x) (RI_X y)))"
  let ?Q = "RIPVIn (RILeaf a) z (RIPVOut a (RI_Plus (RI_X y) (RI_X z)))"
  let ?R = "RIPVIn (RILeaf a) w (RIPVOut a (RI_Plus (RI_X z) (RI_X w)))"
  have zy: "z \<noteq> y" using yz by auto
  have r: "ri_proc_subst ?G ?T ?G ?U id (\<lambda>_. RI_X y) ?P ?Q"
    by (rule ri_value_capture_example[OF xy zy])
  have r': "ri_proc_subst ?G ?U ?G ?W id (\<lambda>_. RI_X z) ?Q ?R"
    by (rule ri_value_capture_example[OF yz wz])
  have comp: "ri_proc_subst ?G ?T ?G ?W (id \<circ> id)
      (ri_vmap_comp (\<lambda>_. RI_X z) (\<lambda>_. RI_X y)) ?P ?R"
    by (rule ri_proc_subst_comp[OF r r'])
  have ve: "ri_vmap_comp (\<lambda>_. RI_X z) (\<lambda>_. RI_X y) = (\<lambda>_. RI_X z)"
    by (rule ext) (simp add: ri_vmap_comp_def)
  show ?thesis by (rule ri_psubst_eq[OF comp[unfolded ve id_comp]])
qed

lemma ri_weaken_private_collision:
  fixes a b :: ri_name and K :: "int dim2_pure ri_kind"
  assumes ab: "a \<noteq> b"
  shows "ri_proc_wf (((Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind))(b := Some K)) Map.empty
      (RIPNew b RINameKind (RIPNOut a b))"
proof -
  let ?G = "(Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)"
  let ?T = "Map.empty :: int dim2_pure ri_vctx"
  let ?P = "RIPNew b RINameKind (RIPNOut a b)"
  have fin: "finite (dom ?G)" by simp
  have b: "b \<notin> dom ?G" using ab by auto
  have inner: "ri_proc_wf (?G(b := Some RINameKind)) ?T (RIPNOut a b)"
    by (rule ri_proc_wf.WFNOut[where K=RINameKind]) (use ab in auto)
  have wf: "ri_proc_wf ?G ?T ?P"
    by (rule ri_proc_wf.WFNew, rule fin, simp, rule b, rule inner)
  have ext: "ri_ctx_extends ?G (?G(b := Some K))" by (rule ri_ctx_fresh_extend[OF b])
  have extT: "ri_ctx_extends ?T ?T" unfolding ri_ctx_extends_def by simp
  show ?thesis by (rule ri_proc_wf_weaken, rule wf, simp, simp, rule ext, rule extT)
qed

end
