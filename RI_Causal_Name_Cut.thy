theory RI_Causal_Name_Cut
  imports RI_Causal_Name_Boundary RI_Name_Output_Exposure
begin

lemma ri_causal_nout_root:
  assumes root: "[] \<in> ri_prefix_positions RITagNOut B"
  shows "\<exists>a m. B = RIPNOut a m"
proof -
  have pos: "ri_prefix_position RITagNOut B []" using root unfolding ri_prefix_positions_def by simp
  from pos show ?thesis by (cases rule: ri_prefix_position.cases) auto
qed

text \<open>Extrude a fully public name-output at a typed selected hole.
The residual is literally the same context filled with zero.\<close>
lemma ri_causal_nout_context_expose:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and w: "ri_proc_wf H U (RIPNOut a m)"
    and aa: "a \<notin> ri_boundary_binders C" and mm: "m \<notin> ri_boundary_binders C"
  shows "ri_sc G T (ri_act_plug C (RIPNOut a m)) (RIPPar (RIPNOut a m) (ri_act_plug C RIPZero))"
  using ctx w aa mm
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact AHole.prems(1))
next
  case (ALeft G T C H U Q)
  have sc: "ri_sc G T (ri_act_plug C (RIPNOut a m)) (RIPPar (RIPNOut a m) (ri_act_plug C RIPZero))"
    by (rule ALeft.IH, fact ALeft.prems(1), fact ALeft.prems(2)[unfolded ri_boundary_binders.simps], fact ALeft.prems(3)[unfolded ri_boundary_binders.simps])
  show ?case unfolding ri_act_plug.simps by (rule ri_nout_exposure_par, fact sc, fact ALeft.hyps(2))
next
  case (ARight G T Q C H U)
  have sc: "ri_sc G T (ri_act_plug C (RIPNOut a m)) (RIPPar (RIPNOut a m) (ri_act_plug C RIPZero))"
    by (rule ARight.IH, fact ARight.prems(1), fact ARight.prems(2)[unfolded ri_boundary_binders.simps], fact ARight.prems(3)[unfolded ri_boundary_binders.simps])
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF sc]]
  have first: "ri_sc G T (RIPPar Q (ri_act_plug C (RIPNOut a m))) (RIPPar (ri_act_plug C (RIPNOut a m)) Q)"
    by (rule ri_sc_par_comm_wf, fact ARight.hyps(1), rule ri_sc_source, fact sc)
  have mid: "ri_sc G T (RIPPar (ri_act_plug C (RIPNOut a m)) Q) (RIPPar (RIPNOut a m) (RIPPar (ri_act_plug C RIPZero) Q))"
    by (rule ri_nout_exposure_par, fact sc, fact ARight.hyps(1))
  have last: "ri_sc G T (RIPPar (RIPNOut a m) (RIPPar (ri_act_plug C RIPZero) Q)) (RIPPar (RIPNOut a m) (RIPPar Q (ri_act_plug C RIPZero)))"
    by (rule ri_sc_par_right, fact parts[THEN conjunct1], rule ri_sc_par_comm_wf, fact parts[THEN conjunct2], fact ARight.hyps(1))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_sc.SCTrans, fact first, rule ri_sc.SCTrans, fact mid, fact last)
next
  case (ANew G T n K C H U)
  have absent: "a \<notin> ri_boundary_binders C" "m \<notin> ri_boundary_binders C"
    using ANew.prems(2,3) by simp_all
  have ne: "n \<noteq> a" "n \<noteq> m" using ANew.prems(2,3) by auto
  have sc: "ri_sc (G(n := Some K)) T (ri_act_plug C (RIPNOut a m)) (RIPPar (RIPNOut a m) (ri_act_plug C RIPZero))"
    by (rule ANew.IH, fact ANew.prems(1), fact absent(1), fact absent(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_nout_exposure_res, fact sc, fact ANew.hyps(3), fact ne(1), fact ne(2), fact ANew.hyps(1), fact ANew.hyps(2))
qed

lemma ri_causal_selected_nout_cut:
  assumes wf: "ri_proc_wf G T F" and at: "i \<in> ri_prefix_positions RITagNOut F"
    and ca: "ri_nport_public F i False a" and cm: "ri_nport_public F i True m"
  shows "\<exists>F0. ri_all_cut G T F i F0 \<and> ri_sc G T F (RIPPar (RIPNOut a m) F0)"
proof -
  from ri_prefix_exposed_total[OF wf at] obtain C J U B where ctx: "ri_act_wf G T C J U" and w: "ri_proc_wf J U B"
    and root: "[] \<in> ri_prefix_positions RITagNOut B" and f: "F = ri_act_plug C B" and ix: "i = ri_active_address C"
    unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  from ri_causal_nout_root[OF root] obtain a0 m0 where be: "B = RIPNOut a0 m0" by (elim exE)
  have addr_eq: "ri_active_address C @ [] = ri_active_address C"
    by simp
  have pp: "ri_nport_public (ri_act_plug C B) (ri_active_address C @ []) False a"
    unfolding addr_eq by (rule ca[unfolded f ix])
  have pm: "ri_nport_public (ri_act_plug C B) (ri_active_address C @ []) True m"
    unfolding addr_eq by (rule cm[unfolded f ix])
  have aa: "ri_nport_public B [] False a \<and> a \<notin> ri_boundary_binders C"
    by (rule ri_nport_public_plug_iff[THEN iffD1], fact pp)
  have mm: "ri_nport_public B [] True m \<and> m \<notin> ri_boundary_binders C"
    by (rule ri_nport_public_plug_iff[THEN iffD1], fact pm)
  have ae: "a = a0" using aa unfolding be by simp
  have me: "m = m0" using mm unfolding be by simp
  have b: "B = RIPNOut a m" unfolding ae me by (fact be)
  let ?F0 = "ri_act_plug C RIPZero"
  have cut: "ri_all_cut G T F i ?F0" unfolding ri_all_cut_def
    by (rule exI[where x=C], rule exI[where x=J], rule exI[where x=U], rule exI[where x=B],
      rule conjI, fact ctx, rule conjI, fact w, rule conjI, simp add: b,
      rule conjI, fact f, rule conjI, fact ix, rule refl)
  have sc: "ri_sc G T F (RIPPar (RIPNOut a m) ?F0)"
    unfolding f b by (rule ri_causal_nout_context_expose, fact ctx, fact w[unfolded b], fact aa[THEN conjunct2], fact mm[THEN conjunct2])
  show ?thesis by (rule exI[where x="?F0"], rule conjI, fact cut, fact sc)
qed

end
