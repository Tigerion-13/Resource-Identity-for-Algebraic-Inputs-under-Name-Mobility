theory RI_Regression_SC_Transport
  imports RI_SC_Transport
    RI_Regression_Substitution_Function
begin

text \<open>Regression: extrusion past a public spectator and a private
self-send, and extensional output equality despite different value support.\<close>
lemma ri_extrusion_example:
  fixes a b :: ri_name
  assumes ab: "a \<noteq> b"
  shows "ri_sc ((Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)) Map.empty
     (RIPNew b RINameKind (RIPPar (RIPNOut a a) (RIPNOut b b)))
     (RIPPar (RIPNOut a a) (RIPNew b RINameKind (RIPNOut b b)))"
proof -
  let ?G = "(Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)"
  let ?T = "Map.empty :: int dim2_pure ri_vctx"
  let ?E = "?G(b := Some RINameKind)"
  have fr: "b \<notin> dom ?G" using ab by auto
  have unused: "b \<notin> ri_proc_names (RIPNOut a a :: int dim2_pure ri_proc)"
    using ab by (simp add: ri_names_nout)
  have p: "ri_proc_wf ?E ?T (RIPNOut a a)"
    by (rule ri_proc_wf.WFNOut[where K=RINameKind]) (use ab in auto)
  have q: "ri_proc_wf ?E ?T (RIPNOut b b)"
    by (rule ri_proc_wf.WFNOut[where K=RINameKind]) auto
  show ?thesis by (rule ri_sc_extrusion[OF fr unused p q])
qed

lemma ri_sc_value_cancellation_support:
  fixes a :: ri_name and x :: ri_vvar and D :: "int dim2_pure ri_dim"
  shows "ri_sc ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D)))
          ((Map.empty :: int dim2_pure ri_vctx)(x := Some D))
          (RIPVOut a (RI_Plus (RI_X x) (RI_Minus (RI_X x)))) (RIPVOut a (RI_C 0))
      \<and> supp (RIPVOut a (RI_Plus (RI_X x) (RI_Minus (RI_X x))) :: int dim2_pure ri_proc)
         \<noteq> supp (RIPVOut a (RI_C 0) :: int dim2_pure ri_proc)"
proof -
  let ?G = "(Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D))"
  let ?T = "(Map.empty :: int dim2_pure ri_vctx)(x := Some D)"
  let ?v = "RI_Plus (RI_X x) (RI_Minus (RI_X x)) :: ri_value_expression"
  have decl: "?G a = Some (RIValueKind D)" by simp
  have x: "ri_value_adm ?T (RI_X x) D" by (rule ri_value_adm.Var) simp
  have adm: "ri_value_adm ?T ?v D"
    by (rule ri_value_adm.Add, rule x, rule ri_value_adm.Neg, rule x)
  have z: "ri_value_adm ?T (RI_C 0) D" by (rule ri_value_adm.Lit)
  have eq: "ri_value_eq ?T D ?v (RI_C 0)"
    unfolding ri_value_eq_def by (rule conjI, rule adm, rule conjI, rule z, rule ri_poly_cancel)
  have lhs: "ri_proc_wf ?G ?T (RIPVOut a ?v)"
    by (rule ri_proc_wf.WFVOut[where D=D], simp, simp, rule decl, rule adm)
  have rhs: "ri_proc_wf ?G ?T (RIPVOut a (RI_C 0))"
    by (rule ri_proc_wf.WFVOut[where D=D], simp, simp, rule decl, rule z)
  have sc: "ri_sc ?G ?T (RIPVOut a ?v) (RIPVOut a (RI_C 0))"
    by (rule ri_sc.SCAlgOut[OF decl eq lhs rhs])
  have ne: "supp (RIPVOut a ?v :: int dim2_pure ri_proc) \<noteq> supp (RIPVOut a (RI_C 0) :: int dim2_pure ri_proc)"
    by (simp add: ri_proc_supp_vout)
  show ?thesis by (rule conjI[OF sc ne])
qed

end
