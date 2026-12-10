theory RI_Regression_SC_Substitution
  imports RI_SC_Substitution
    RI_Regression_SC_Transport
begin

text \<open>Two distinct public names collapse to the old private binder.
The new private binder must be refreshed. Both actual substitutions are
constructed, and the general SC transport theorem is applied to them.\<close>
lemma ri_sc_extrusion_alias_capture:
  fixes a b c d :: ri_name
  assumes ab: "a \<noteq> b" and ac: "a \<noteq> c" and bc: "b \<noteq> c" and dc: "d \<noteq> c"
  shows "ri_sc ((Map.empty :: int dim2_pure ri_nctx)(c := Some RINameKind)) Map.empty
    (RIPNew d RINameKind (RIPPar (RIPNOut c c) (RIPNOut d d)))
    (RIPPar (RIPNOut c c) (RIPNew d RINameKind (RIPNOut d d)))"
proof -
  let ?G = "((Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind))(b := Some RINameKind)"
  let ?H = "(Map.empty :: int dim2_pure ri_nctx)(c := Some RINameKind)"
  let ?T = "Map.empty :: int dim2_pure ri_vctx"
  let ?g = "\<lambda>_::ri_name. c"
  let ?G' = "?G(c := Some RINameKind)"
  let ?H' = "?H(d := Some RINameKind)"
  let ?g' = "?g(c := d)"
  have src: "c \<notin> dom ?G" using ac bc by auto
  have dst: "d \<notin> dom ?H" using dc by simp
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
  have v: "ri_typed_vsubst ?T ?T RI_X" by (rule ri_typed_vsubst_id[OF ft])
  have pair: "ri_subst_pair ?G ?T ?H ?T ?g RI_X" unfolding ri_subst_pair_def
    by (rule conjI[OF m v])
  have lifted: "ri_subst_pair ?G' ?T ?H' ?T ?g' RI_X"
    by (rule ri_subst_pair_name_lift[OF pair src dst])
  have p0: "ri_proc_subst ?G ?T ?H ?T ?g RI_X (RIPNOut a b) (RIPNOut c c)"
    by (rule ri_proc_subst.PSNOut[where K=RINameKind], rule pair, simp, simp)
  have p1: "ri_proc_subst ?G' ?T ?H' ?T ?g' RI_X (RIPNOut a b) (RIPNOut (?g' a) (?g' b))"
    by (rule ri_proc_subst.PSNOut[where K=RINameKind], rule lifted, simp add: ac, simp add: bc)
  have pa: "?g' a = c" using ac by simp
  have pb: "?g' b = c" using bc by simp
  have p: "ri_proc_subst ?G' ?T ?H' ?T ?g' RI_X (RIPNOut a b) (RIPNOut c c)"
    by (rule p1[unfolded pa pb])
  have q1: "ri_proc_subst ?G' ?T ?H' ?T ?g' RI_X (RIPNOut c c) (RIPNOut (?g' c) (?g' c))"
    by (rule ri_proc_subst.PSNOut[where K=RINameKind], rule lifted, simp, simp)
  have pc: "?g' c = d" by simp
  have q: "ri_proc_subst ?G' ?T ?H' ?T ?g' RI_X (RIPNOut c c) (RIPNOut d d)"
    by (rule q1[unfolded pc])
  have unused: "c \<notin> ri_proc_names (RIPNOut a b :: int dim2_pure ri_proc)"
    using ac bc by (auto simp: ri_names_nout)
  have sc: "ri_sc ?G ?T (RIPNew c RINameKind (RIPPar (RIPNOut a b) (RIPNOut c c)))
    (RIPPar (RIPNOut a b) (RIPNew c RINameKind (RIPNOut c c)))"
    by (rule ri_sc_extrusion[OF src unused ri_proc_subst_source[OF p] ri_proc_subst_source[OF q]])
  have body: "ri_proc_subst ?G' ?T ?H' ?T ?g' RI_X (RIPPar (RIPNOut a b) (RIPNOut c c))
    (RIPPar (RIPNOut c c) (RIPNOut d d))" by (rule ri_proc_subst.PSPar[OF lifted p q])
  have lhs: "ri_proc_subst ?G ?T ?H ?T ?g RI_X (RIPNew c RINameKind (RIPPar (RIPNOut a b) (RIPNOut c c)))
    (RIPNew d RINameKind (RIPPar (RIPNOut c c) (RIPNOut d d)))"
    by (rule ri_proc_subst.PSNew[OF pair src dst body])
  have inner: "ri_proc_subst ?G ?T ?H ?T ?g RI_X (RIPNew c RINameKind (RIPNOut c c)) (RIPNew d RINameKind (RIPNOut d d))"
    by (rule ri_proc_subst.PSNew[OF pair src dst q])
  have rhs: "ri_proc_subst ?G ?T ?H ?T ?g RI_X (RIPPar (RIPNOut a b) (RIPNew c RINameKind (RIPNOut c c)))
    (RIPPar (RIPNOut c c) (RIPNew d RINameKind (RIPNOut d d)))"
    by (rule ri_proc_subst.PSPar[OF pair p0 inner])
  show ?thesis by (rule ri_sc_subst[OF sc lhs rhs])
qed

text \<open>Context extension may collide with the original bound name;
SC weakening does not demand that the old representative remain fresh.\<close>
lemma ri_sc_weaken_binder_collision:
  fixes a b :: ri_name
  assumes ab: "a \<noteq> b"
  shows "ri_sc (((Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind))(b := Some RINameKind)) Map.empty
     (RIPNew b RINameKind (RIPPar (RIPNOut a a) (RIPNOut b b)))
     (RIPPar (RIPNOut a a) (RIPNew b RINameKind (RIPNOut b b)))"
proof -
  let ?G = "(Map.empty :: int dim2_pure ri_nctx)(a := Some RINameKind)"
  let ?H = "?G(b := Some RINameKind)"
  let ?T = "Map.empty :: int dim2_pure ri_vctx"
  have fr: "b \<notin> dom ?G" using ab by auto
  have eg: "ri_ctx_extends ?G ?H" by (rule ri_ctx_fresh_extend[OF fr])
  have et: "ri_ctx_extends ?T ?T" unfolding ri_ctx_extends_def by simp
  show ?thesis by (rule ri_sc_weaken[OF ri_extrusion_example[OF ab]], simp, simp, rule eg, rule et)
qed

end
