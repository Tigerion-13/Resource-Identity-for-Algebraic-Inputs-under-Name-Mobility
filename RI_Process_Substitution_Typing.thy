theory RI_Process_Substitution_Typing
  imports RI_Process_Substitution
begin

text \<open>Source and target typing are consequences of the relational
  clauses. These are two separate inductions over actual derivations;
  no result-typing premise is hidden in the relation.\<close>
lemma ri_proc_subst_source:
  assumes r: "ri_proc_subst G T H U g s P Q"
  shows "ri_proc_wf G T P"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case
    by (rule ri_proc_wf.WFZero,
        rule ri_subst_pair_finite(1), rule PSZero.hyps(1),
        rule ri_subst_pair_finite(2), rule PSZero.hyps(1))
next
  case PSPar
  show ?case
    by (rule ri_proc_wf.WFPar,
        rule ri_subst_pair_finite(1), rule PSPar.hyps(1),
        rule ri_subst_pair_finite(2), rule PSPar.hyps(1),
        rule PSPar.IH(1),
        rule PSPar.IH(2))
next
  case PSRep
  show ?case
    by (rule ri_proc_wf.WFRep,
        rule ri_subst_pair_finite(1), rule PSRep.hyps(1),
        rule ri_subst_pair_finite(2), rule PSRep.hyps(1),
        rule PSRep.IH)
next
  case PSNew
  show ?case
    by (rule ri_proc_wf.WFNew,
        rule ri_subst_pair_finite(1), rule PSNew.hyps(1),
        rule ri_subst_pair_finite(2), rule PSNew.hyps(1),
        rule PSNew.hyps(2),
        rule PSNew.IH)
next
  case PSNIn
  show ?case
    by (rule ri_proc_wf.WFNIn,
        rule ri_subst_pair_finite(1), rule PSNIn.hyps(1),
        rule ri_subst_pair_finite(2), rule PSNIn.hyps(1),
        rule PSNIn.hyps(2),
        rule PSNIn.hyps(3),
        rule PSNIn.IH)
next
  case PSNOut
  show ?case
    by (rule ri_proc_wf.WFNOut,
        rule ri_subst_pair_finite(1), rule PSNOut.hyps(1),
        rule ri_subst_pair_finite(2), rule PSNOut.hyps(1),
        rule PSNOut.hyps(2),
        rule PSNOut.hyps(3))
next
  case PSVIn
  show ?case
    by (rule ri_proc_wf.WFVIn,
        rule ri_subst_pair_finite(1), rule PSVIn.hyps(1),
        rule ri_subst_pair_finite(2), rule PSVIn.hyps(1),
        rule PSVIn.hyps(2),
        rule PSVIn.hyps(3),
        rule PSVIn.IH)
next
  case PSVOut
  show ?case
    by (rule ri_proc_wf.WFVOut,
        rule ri_subst_pair_finite(1), rule PSVOut.hyps(1),
        rule ri_subst_pair_finite(2), rule PSVOut.hyps(1),
        rule PSVOut.hyps(2),
        rule PSVOut.hyps(3))
next
  case PSNGuard
  show ?case
    by (rule ri_proc_wf.WFNGuard,
        rule ri_subst_pair_finite(1), rule PSNGuard.hyps(1),
        rule ri_subst_pair_finite(2), rule PSNGuard.hyps(1),
        rule PSNGuard.hyps(2),
        rule PSNGuard.IH)
next
  case PSVGuard
  show ?case
    by (rule ri_proc_wf.WFVGuard,
        rule ri_subst_pair_finite(1), rule PSVGuard.hyps(1),
        rule ri_subst_pair_finite(2), rule PSVGuard.hyps(1),
        rule PSVGuard.hyps(2),
        rule PSVGuard.IH)
qed

lemma ri_proc_subst_target:
  assumes r: "ri_proc_subst G T H U g s P Q"
  shows "ri_proc_wf H U Q"
  using r
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case
    by (rule ri_proc_wf.WFZero,
        rule ri_subst_pair_finite(3), rule PSZero.hyps(1),
        rule ri_subst_pair_finite(4), rule PSZero.hyps(1))
next
  case PSPar
  show ?case
    by (rule ri_proc_wf.WFPar,
        rule ri_subst_pair_finite(3), rule PSPar.hyps(1),
        rule ri_subst_pair_finite(4), rule PSPar.hyps(1),
        rule PSPar.IH(1),
        rule PSPar.IH(2))
next
  case PSRep
  show ?case
    by (rule ri_proc_wf.WFRep,
        rule ri_subst_pair_finite(3), rule PSRep.hyps(1),
        rule ri_subst_pair_finite(4), rule PSRep.hyps(1),
        rule PSRep.IH)
next
  case PSNew
  show ?case
    by (rule ri_proc_wf.WFNew,
        rule ri_subst_pair_finite(3), rule PSNew.hyps(1),
        rule ri_subst_pair_finite(4), rule PSNew.hyps(1),
        rule PSNew.hyps(3),
        rule PSNew.IH)
next
  case PSNIn
  show ?case
    by (rule ri_proc_wf.WFNIn,
        rule ri_subst_pair_finite(3), rule PSNIn.hyps(1),
        rule ri_subst_pair_finite(4), rule PSNIn.hyps(1),
        rule ri_typed_map_kind,
        rule ri_subst_pair_name,
        rule PSNIn.hyps(1),
        rule PSNIn.hyps(2),
        rule PSNIn.hyps(4),
        rule PSNIn.IH)
next
  case PSNOut
  show ?case
    by (rule ri_proc_wf.WFNOut,
        rule ri_subst_pair_finite(3), rule PSNOut.hyps(1),
        rule ri_subst_pair_finite(4), rule PSNOut.hyps(1),
        rule ri_typed_map_kind,
        rule ri_subst_pair_name,
        rule PSNOut.hyps(1),
        rule PSNOut.hyps(2),
        rule ri_typed_map_kind,
        rule ri_subst_pair_name,
        rule PSNOut.hyps(1),
        rule PSNOut.hyps(3))
next
  case PSVIn
  show ?case
    by (rule ri_proc_wf.WFVIn,
        rule ri_subst_pair_finite(3), rule PSVIn.hyps(1),
        rule ri_subst_pair_finite(4), rule PSVIn.hyps(1),
        rule ri_input_dim_rename,
        rule PSVIn.hyps(2),
        rule ri_subst_pair_name,
        rule PSVIn.hyps(1),
        rule PSVIn.hyps(4),
        rule PSVIn.IH)
next
  case PSVOut
  show ?case
    by (rule ri_proc_wf.WFVOut,
        rule ri_subst_pair_finite(3), rule PSVOut.hyps(1),
        rule ri_subst_pair_finite(4), rule PSVOut.hyps(1),
        rule ri_typed_map_kind,
        rule ri_subst_pair_name,
        rule PSVOut.hyps(1),
        rule PSVOut.hyps(2),
        rule ri_value_adm_subst,
        rule PSVOut.hyps(3),
        rule ri_subst_pair_value,
        rule PSVOut.hyps(1))
next
  case PSNGuard
  show ?case
    by (rule ri_proc_wf.WFNGuard,
        rule ri_subst_pair_finite(3), rule PSNGuard.hyps(1),
        rule ri_subst_pair_finite(4), rule PSNGuard.hyps(1),
        rule ri_ncond_wf_rename,
        rule PSNGuard.hyps(2),
        rule ri_subst_pair_name,
        rule PSNGuard.hyps(1),
        rule PSNGuard.IH)
next
  case PSVGuard
  show ?case
    by (rule ri_proc_wf.WFVGuard,
        rule ri_subst_pair_finite(3), rule PSVGuard.hyps(1),
        rule ri_subst_pair_finite(4), rule PSVGuard.hyps(1),
        rule ri_vcond_wf_subst,
        rule PSVGuard.hyps(2),
        rule ri_subst_pair_value,
        rule PSVGuard.hyps(1),
        rule PSVGuard.IH)
qed

text \<open>Any target name or value variable outside its declared
  context is fresh for the result. These are useful for refreshing
  both sides of a binder comparison without imposing support bounds
  on the total substitution functions.\<close>
lemma ri_proc_subst_target_name_fresh:
  assumes r: "ri_proc_subst G T H U g s P Q" and a: "a \<notin> dom H"
  shows "atom a \<sharp> Q"
proof -
  have wf: "ri_proc_wf H U Q" by (rule ri_proc_subst_target[OF r])
  have sub: "ri_proc_names Q \<subseteq> dom H" by (rule ri_proc_wf_names[OF wf])
  have absent: "a \<notin> ri_proc_names Q" using sub a by auto
  show ?thesis by (rule ri_proc_name_fresh[THEN iffD2], rule absent)
qed
lemma ri_proc_subst_target_value_fresh:
  assumes r: "ri_proc_subst G T H U g s P Q" and x: "x \<notin> dom U"
  shows "atom x \<sharp> Q"
proof -
  have wf: "ri_proc_wf H U Q" by (rule ri_proc_subst_target[OF r])
  have sub: "ri_proc_vars Q \<subseteq> dom U" by (rule ri_proc_wf_vars[OF wf])
  have absent: "x \<notin> ri_proc_vars Q" using sub x by auto
  show ?thesis by (rule ri_proc_var_fresh[THEN iffD2], rule absent)
qed

text \<open>Totality is an induction on source typing, with target contexts
  and both maps generalized. In binder cases the recursive call is at the
  extended environments, not at the original environments. Freshness of
  the target binder follows from finite target contexts.\<close>
lemma ri_proc_subst_total:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "\<exists>Q. ri_proc_subst G T H U g s P Q"
  using wf pair
proof (induction arbitrary: H U g s rule: ri_proc_wf.induct)
  case WFZero
  show ?case by (rule exI[where x=RIPZero], rule ri_proc_subst.PSZero, rule WFZero.prems)
next
  case (WFPar G T P Q)
  have exists_p: "\<exists>P'. ri_proc_subst G T H U g s P P'"
    by (rule WFPar.IH(1), rule WFPar.prems)
  obtain P' where p: "ri_proc_subst G T H U g s P P'"
    using exists_p by (elim exE)
  have exists_q: "\<exists>Q'. ri_proc_subst G T H U g s Q Q'"
    by (rule WFPar.IH(2), rule WFPar.prems)
  obtain Q' where q: "ri_proc_subst G T H U g s Q Q'"
    using exists_q by (elim exE)
  show ?case by (rule exI[where x="RIPPar P' Q'"], rule ri_proc_subst.PSPar,
      rule WFPar.prems, rule p, rule q)
next
  case (WFRep G T P)
  have exists_p: "\<exists>P'. ri_proc_subst G T H U g s P P'"
    by (rule WFRep.IH, rule WFRep.prems)
  obtain P' where p: "ri_proc_subst G T H U g s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPRep P'"], rule ri_proc_subst.PSRep,
      rule WFRep.prems, rule p)
next
  case (WFNew G T n K P)
  have fin: "finite (dom H)" by (rule ri_subst_pair_finite(3)[OF WFNew.prems])
  obtain b :: ri_name where b: "b \<notin> dom H"
    using ri_subst_fresh_decl[OF fin] by (elim exE)
  have lifted: "ri_subst_pair (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s"
    by (rule ri_subst_pair_name_lift, rule WFNew.prems, rule WFNew.hyps(3), rule b)
  have exists_p: "\<exists>P'. ri_proc_subst (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s P P'"
    by (rule WFNew.IH, rule lifted)
  obtain P' where p: "ri_proc_subst (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPNew b K P'"], rule ri_proc_subst.PSNew,
      rule WFNew.prems, rule WFNew.hyps(3), rule b, rule p)
next
  case (WFNIn G T a n K P)
  have fin: "finite (dom H)" by (rule ri_subst_pair_finite(3)[OF WFNIn.prems])
  obtain b :: ri_name where b: "b \<notin> dom H"
    using ri_subst_fresh_decl[OF fin] by (elim exE)
  have lifted: "ri_subst_pair (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s"
    by (rule ri_subst_pair_name_lift, rule WFNIn.prems, rule WFNIn.hyps(4), rule b)
  have exists_p: "\<exists>P'. ri_proc_subst (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s P P'"
    by (rule WFNIn.IH, rule lifted)
  obtain P' where p: "ri_proc_subst (G(n := Some K)) T (H(b := Some K)) U (g(n := b)) s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPNIn (g a) b K P'"], rule ri_proc_subst.PSNIn,
      rule WFNIn.prems, rule WFNIn.hyps(3), rule WFNIn.hyps(4), rule b, rule p)
next
  case (WFNOut G T a n K)
  show ?case by (rule exI[where x="RIPNOut (g a) (g n)"], rule ri_proc_subst.PSNOut,
      rule WFNOut.prems, rule WFNOut.hyps(3), rule WFNOut.hyps(4))
next
  case (WFVIn G T e D x P)
  have fin: "finite (dom U)" by (rule ri_subst_pair_finite(4)[OF WFVIn.prems])
  obtain y :: ri_vvar where y: "y \<notin> dom U"
    using ri_subst_fresh_decl[OF fin] by (elim exE)
  have lifted: "ri_subst_pair G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y))"
    by (rule ri_subst_pair_value_lift, rule WFVIn.prems, rule WFVIn.hyps(4), rule y)
  have exists_p: "\<exists>P'. ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P'"
    by (rule WFVIn.IH, rule lifted)
  obtain P' where p: "ri_proc_subst G (T(x := Some D)) H (U(y := Some D)) g (s(x := RI_X y)) P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPVIn (ri_rename g e) y P'"], rule ri_proc_subst.PSVIn,
      rule WFVIn.prems, rule WFVIn.hyps(3), rule WFVIn.hyps(4), rule y, rule p)
next
  case (WFVOut G T a D v)
  show ?case by (rule exI[where x="RIPVOut (g a) (ri_subst_expr s id v)"], rule ri_proc_subst.PSVOut,
      rule WFVOut.prems, rule WFVOut.hyps(3), rule WFVOut.hyps(4))
next
  case (WFNGuard G T c P)
  have exists_p: "\<exists>P'. ri_proc_subst G T H U g s P P'"
    by (rule WFNGuard.IH, rule WFNGuard.prems)
  obtain P' where p: "ri_proc_subst G T H U g s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPNGuard (ri_ncond_rename g c) P'"], rule ri_proc_subst.PSNGuard,
      rule WFNGuard.prems, rule WFNGuard.hyps(3), rule p)
next
  case (WFVGuard G T c P)
  have exists_p: "\<exists>P'. ri_proc_subst G T H U g s P P'"
    by (rule WFVGuard.IH, rule WFVGuard.prems)
  obtain P' where p: "ri_proc_subst G T H U g s P P'"
    using exists_p by (elim exE)
  show ?case by (rule exI[where x="RIPVGuard (ri_vcond_subst s c) P'"], rule ri_proc_subst.PSVGuard,
      rule WFVGuard.prems, rule WFVGuard.hyps(3), rule p)
qed

lemma ri_proc_subst_total_typed:
  assumes wf: "ri_proc_wf G T P" and pair: "ri_subst_pair G T H U g s"
  shows "\<exists>Q. ri_proc_subst G T H U g s P Q \<and> ri_proc_wf H U Q"
proof -
  obtain Q where r: "ri_proc_subst G T H U g s P Q"
    using ri_proc_subst_total[OF wf pair] by (elim exE)
  have wf': "ri_proc_wf H U Q" by (rule ri_proc_subst_target[OF r])
  show ?thesis by (rule exI[where x=Q], rule conjI[OF r wf'])
qed

text \<open>These are the substitution obligations in the continuation of
  N-Com and V-Sync, respectively. They do not yet assert a reduction.\<close>
lemma ri_proc_name_receive:
  assumes wf: "ri_proc_wf (G(a := Some K)) T P"
    and fg: "finite (dom G)" and fresh: "a \<notin> dom G" and decl: "G b = Some K"
  shows "\<exists>Q. ri_proc_subst (G(a := Some K)) T G T (id(a := b)) RI_X P Q \<and> ri_proc_wf G T Q"
proof -
  have both: "finite (dom (G(a := Some K))) \<and> finite (dom T)"
    by (rule ri_proc_wf_finite[OF wf])
  have ft: "finite (dom T)" by (rule conjunct2[OF both])
  have m: "ri_typed_map (G(a := Some K)) G (id(a := b))"
    by (rule ri_name_receive_map[OF fg fresh decl])
  have s: "ri_typed_vsubst T T RI_X" by (rule ri_typed_vsubst_id[OF ft])
  have pair: "ri_subst_pair (G(a := Some K)) T G T (id(a := b)) RI_X"
    unfolding ri_subst_pair_def by (rule conjI[OF m s])
  show ?thesis by (rule ri_proc_subst_total_typed[OF wf pair])
qed
lemma ri_proc_value_receive:
  assumes wf: "ri_proc_wf G (T(x := Some D)) P"
    and ft: "finite (dom T)" and fresh: "x \<notin> dom T" and adm: "ri_value_adm T v D"
  shows "\<exists>Q. ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P Q \<and> ri_proc_wf G T Q"
proof -
  have both: "finite (dom G) \<and> finite (dom (T(x := Some D)))"
    by (rule ri_proc_wf_finite[OF wf])
  have fg: "finite (dom G)" by (rule conjunct1[OF both])
  have m: "ri_typed_map G G id" by (rule ri_typed_map_id[OF fg])
  have s: "ri_typed_vsubst (T(x := Some D)) T (RI_X(x := v))"
    by (rule ri_value_receive_map, rule ft, rule fresh, rule adm)
  have pair: "ri_subst_pair G (T(x := Some D)) G T id (RI_X(x := v))"
    unfolding ri_subst_pair_def by (rule conjI[OF m s])
  show ?thesis by (rule ri_proc_subst_total_typed[OF wf pair])
qed

end
