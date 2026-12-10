theory RI_Regression_Substitution_Functionality
  imports RI_Substitution_Properties
    RI_Regression_Process_Substitution_Typing
begin

text \<open>The earlier capture examples now specify the unique alpha
  class, not merely an allowed result. A different declared-domain map
  representative also yields that class.\<close>

lemma ri_name_capture_unique:
  fixes a b c :: ri_name
  assumes ab: "a \<noteq> b" and cb: "c \<noteq> b"
    and r: "ri_proc_subst ((Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)) Map.empty
      ((Map.empty :: int dim2_pure ri_nctx)(b := Some RINameKind)) Map.empty (\<lambda>_. b) RI_X
      (RIPNew b RINameKind (RIPNOut a b)) R"
  shows "R = RIPNew c RINameKind (RIPNOut b c)"
proof -
  have witness: "ri_proc_subst ((Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)) Map.empty
      ((Map.empty :: int dim2_pure ri_nctx)(b := Some RINameKind)) Map.empty (\<lambda>_. b) RI_X
      (RIPNew b RINameKind (RIPNOut a b)) (RIPNew c RINameKind (RIPNOut b c))"
    by (rule ri_name_capture_example[OF ab cb])
  show ?thesis by (rule ri_proc_subst_unique[OF r witness])
qed

lemma ri_value_capture_unique:
  fixes a :: ri_name and x y z :: ri_vvar and D :: "int dim2_pure ri_dim"
  assumes xy: "x \<noteq> y" and zy: "z \<noteq> y"
    and r: "ri_proc_subst ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D)))
      ((Map.empty :: int dim2_pure ri_vctx)(x := Some D))
      ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D)))
      ((Map.empty :: int dim2_pure ri_vctx)(y := Some D)) id (\<lambda>_. RI_X y)
      (RIPVIn (RILeaf a) y (RIPVOut a (RI_Plus (RI_X x) (RI_X y)))) R"
  shows "R = RIPVIn (RILeaf a) z (RIPVOut a (RI_Plus (RI_X y) (RI_X z)))"
proof -
  have witness: "ri_proc_subst ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D)))
      ((Map.empty :: int dim2_pure ri_vctx)(x := Some D))
      ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D)))
      ((Map.empty :: int dim2_pure ri_vctx)(y := Some D)) id (\<lambda>_. RI_X y)
      (RIPVIn (RILeaf a) y (RIPVOut a (RI_Plus (RI_X x) (RI_X y))))
      (RIPVIn (RILeaf a) z (RIPVOut a (RI_Plus (RI_X y) (RI_X z))))"
    by (rule ri_value_capture_example[OF xy zy])
  show ?thesis by (rule ri_proc_subst_unique[OF r witness])
qed

lemma ri_capture_domain_agreement:
  fixes a b c :: ri_name
    and h :: "ri_name \<Rightarrow> ri_name" and t :: "ri_vvar \<Rightarrow> ri_value_expression"
  assumes ab: "a \<noteq> b" and cb: "c \<noteq> b" and ha: "h a = b"
  shows "ri_proc_subst ((Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)) Map.empty
      ((Map.empty :: int dim2_pure ri_nctx)(b := Some RINameKind)) Map.empty h t
      (RIPNew b RINameKind (RIPNOut a b)) (RIPNew c RINameKind (RIPNOut b c))"
proof -
  let ?G = "(Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)"
  let ?T = "Map.empty :: int dim2_pure ri_vctx"
  let ?H = "(Map.empty :: int dim2_pure ri_nctx)(b := Some RINameKind)"
  let ?g = "\<lambda>_::ri_name. b"
  have witness: "ri_proc_subst ?G ?T ?H ?T ?g RI_X
      (RIPNew b RINameKind (RIPNOut a b)) (RIPNew c RINameKind (RIPNOut b c))"
    by (rule ri_name_capture_example[OF ab cb])
  have ag: "ri_maps_agree ?G ?T ?g RI_X h t"
    unfolding ri_maps_agree_def using ha by simp
  show ?thesis by (rule ri_proc_subst_agree[OF witness ag])
qed

end
