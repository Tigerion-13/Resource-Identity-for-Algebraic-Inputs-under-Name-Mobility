theory RI_Regression_Reduction
  imports RI_Reduction
    RI_Regression_SC_Substitution
    RI_Resource_Examples
    RI_Regression_Typed_Aggregation
begin

text \<open>A future test can be completed even when the smaller source
  and test target are empty and a removed kind is entirely absent.\<close>
lemma ri_test_completion_missing_kind:
  fixes a :: ri_name and K :: "int dim2_pure ri_kind"
  shows "\<exists>L k. ri_typed_map ((Map.empty :: int dim2_pure ri_nctx)(a := Some K)) L k"
proof -
  let ?H = "Map.empty :: int dim2_pure ri_nctx"
  let ?G = "?H(a := Some K)"
  have fg: "finite (dom ?G)" by simp
  have ext: "ri_ctx_extends ?H ?G" unfolding ri_ctx_extends_def by simp
  have f: "finite (dom ?H)" by simp
  have test: "ri_typed_map ?H ?H id" by (rule ri_typed_map_id[OF f])
  obtain L k where typed: "ri_typed_map ?G L k" and ag: "\<forall>b\<in>dom ?H. k b = id b"
    by (rule ri_test_completion[OF fg ext test])
  show ?thesis by (rule exI[where x=L], rule exI[where x=k], rule typed)
qed

text \<open>The particular large derivation deliberately uses an
  intermediate term with a value variable missing from both small
  endpoints. Strengthening is applied to that derivation.\<close>
lemma ri_sc_strengthen_cancellation_detour:
  fixes a b :: ri_name and x :: ri_vvar and D :: "int dim2_pure ri_dim"
  assumes ab: "a \<noteq> b"
  shows "ri_sc ((Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D))) Map.empty
    (RIPVOut a (RI_C 0)) (RIPPar (RIPVOut a (RI_C 0)) RIPZero)"
proof -
  let ?H = "(Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D))"
  let ?G = "?H(b := Some RINameKind)"
  let ?U = "Map.empty :: int dim2_pure ri_vctx"
  let ?T = "?U(x := Some D)"
  let ?P = "RIPVOut a (RI_C 0) :: int dim2_pure ri_proc"
  let ?M = "RIPVOut a (RI_Plus (RI_X x) (RI_Minus (RI_X x))) :: int dim2_pure ri_proc"
  let ?Q = "RIPPar ?P RIPZero"
  have sc: "ri_sc ?H ?T ?M ?P" by (rule ri_sc_value_cancellation_support[THEN conjunct1])
  have eg: "ri_ctx_extends ?H ?G" by (rule ri_ctx_fresh_extend, use ab in auto)
  have et: "ri_ctx_extends ?U ?T" by (rule ri_ctx_fresh_extend, simp)
  have rt: "ri_ctx_extends ?T ?T" unfolding ri_ctx_extends_def by simp
  have sc': "ri_sc ?G ?T ?M ?P" by (rule ri_sc_weaken[OF sc], simp, simp, rule eg, rule rt)
  have step1: "ri_sc ?G ?T ?P ?M" by (rule ri_sc.SCSym[OF sc'])
  have unit: "ri_sc ?G ?T (RIPPar ?M RIPZero) ?M" by (rule ri_sc_par_unit[OF ri_sc_source[OF sc']])
  have zero: "ri_proc_wf ?G ?T RIPZero" by (rule ri_proc_wf.WFZero, simp, simp)
  have step2: "ri_sc ?G ?T ?M (RIPPar ?M RIPZero)" by (rule ri_sc.SCSym[OF unit])
  have step3: "ri_sc ?G ?T (RIPPar ?M RIPZero) ?Q" by (rule ri_sc_par_left[OF sc' zero])
  have big: "ri_sc ?G ?T ?P ?Q" by (rule ri_sc.SCTrans[OF step1 ri_sc.SCTrans[OF step2 step3]])
  have p: "ri_proc_wf ?H ?U ?P" by (rule ri_proc_wf.WFVOut[where D=D], simp, simp, simp, rule ri_value_adm.Lit)
  have q: "ri_proc_wf ?H ?U ?Q" by (rule ri_proc_wf.WFPar, simp, simp, rule p, rule ri_proc_wf.WFZero, simp, simp)
  show ?thesis by (rule ri_sc_strengthen[OF big eg et p q])
qed

lemma ri_provider_repeated_subject_sizes:
  fixes a :: ri_name
  defines "e \<equiv> RIAdd (RILeaf a) (RILeaf a)"
  shows "ri_provider_enum Occurrence e [{[False]}, {[True]}]"
    and "ri_provider_enum Sharing e [{[False], [True]}]"
    and "length [{[False]}, {[True]}] = 2"
proof -
  show "ri_provider_enum Occurrence e [{[False]}, {[True]}]"
    unfolding ri_provider_enum_def e_def ri_two_occ_resources by simp
  show "ri_provider_enum Sharing e [{[False], [True]}]"
    unfolding ri_provider_enum_def e_def ri_two_sharing_merged by simp
  show "length [{[False]}, {[True]}] = 2" by simp
qed

text \<open>Actual V-Sync witnesses with the same syntactic input but
  two providers for Occurrence and one provider for Sharing.\<close>
lemma ri_vsync_zero_repeated_subject:
  fixes a :: ri_name and x :: ri_vvar and D :: "int dim2_pure ri_dim"
  defines "e \<equiv> RIAdd (RILeaf a) (RILeaf a)"
    and "G \<equiv> (Map.empty :: int dim2_pure ri_nctx)(a := Some (RIValueKind D))"
    and "u \<equiv> (\<lambda>r::ri_role set. RI_C (0::real))"
  assumes en: "ri_provider_enum k e rs"
  shows "\<exists>Q. ri_red k G Map.empty (RIPPar (ri_provider_list e u rs) (RIPVIn e x RIPZero)) Q"
proof -
  let ?T = "Map.empty :: int dim2_pure ri_vctx"
  have d: "ri_input_dim G (RILeaf a) D" unfolding G_def by (rule ri_input_dim.Leaf, simp)
  have dim: "ri_input_dim G e D" unfolding e_def by (rule ri_input_dim.Add[OF d d])
  have pay: "ri_payload_resources G ?T k e u"
  proof (unfold ri_payload_resources_def, intro ballI)
    fix r assume r: "r \<in> ri_resources k e"
    have "r \<in> ri_mu k e ` ri_roles e" using r by (simp only: ri_mu_image)
    then obtain p where p: "p \<in> ri_roles e" and rp: "r = ri_mu k e p" by (elim imageE)
    obtain E where decl: "G (ri_incidence e p) = Some (RIValueKind E)" using ri_input_role_kind[OF dim p] by (elim exE)
    have kind: "G (ri_rho e r) = Some (RIValueKind E)" unfolding rp ri_rho_mu[OF p] by (rule decl)
    have adm: "ri_value_adm ?T (u r) E" unfolding u_def by (rule ri_value_adm.Lit)
    show "\<exists>E. G (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm ?T (u r) E"
      by (rule exI[where x=E], rule conjI[OF kind adm])
  qed
  have ft: "finite (dom ?T)" by simp
  have fr: "x \<notin> dom ?T" by simp
  have wf: "ri_proc_wf G (?T(x := Some D)) RIPZero" unfolding G_def by (rule ri_proc_wf.WFZero, simp, simp)
  obtain Q where step: "ri_prim k G ?T (RIPPar (ri_provider_list e u rs) (RIPVIn e x RIPZero)) Q"
    using ri_prim_vsync_exists[OF ft en pay dim fr wf] by (elim exE)
  show ?thesis by (rule exI[where x=Q], rule ri_red.Prim[OF step])
qed

end
