theory RI_Value_Output_Exposure
  imports RI_NWSS_Seal_BOut_Field
begin

text \<open>Exact value-output exposure with the literal LTS label and endpoint. SCAlgOut is retained within Cong.\<close>

lemma ri_vout_exposure_par:
  fixes G :: "'d::fs ri_nctx"
  assumes sc_at: "ri_sc G T P (RIPPar (RIPVOut a b) A)"
    and q_at: "ri_proc_wf G T Q"
  shows "ri_sc G T (RIPPar P Q) (RIPPar (RIPVOut a b) (RIPPar A Q))"
proof -
  have both_at: "ri_proc_wf G T (RIPPar (RIPVOut a b) A)"
    by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF both_at]
  have first_at: "ri_sc G T (RIPPar P Q) (RIPPar (RIPPar (RIPVOut a b) A) Q)"
    by (rule ri_sc_par_left, fact sc_at, fact q_at)
  have second_at: "ri_sc G T (RIPPar (RIPPar (RIPVOut a b) A) Q)
      (RIPPar (RIPVOut a b) (RIPPar A Q))"
    by (rule ri_sc_par_assoc_wf, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2], fact q_at)
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, fact second_at)
qed

lemma ri_vout_exposure_res:
  fixes G :: "'d::fs ri_nctx"
  assumes sc_at: "ri_sc (G(n := Some K)) T P (RIPPar (RIPVOut a b) A)"
    and nf: "n \<notin> dom G" and an: "n \<noteq> a" 
    and fg: "finite (dom G)" and ft: "finite (dom T)"
  shows "ri_sc G T (RIPNew n K P) (RIPPar (RIPVOut a b) (RIPNew n K A))"
proof -
  have both_at: "ri_proc_wf (G(n := Some K)) T (RIPPar (RIPVOut a b) A)"
    by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF both_at]
  have unused_at: "n \<notin> ri_proc_names (RIPVOut a b :: 'd ri_proc)"
    using an unfolding ri_names_vout by simp
  have first_at: "ri_sc G T (RIPNew n K P) (RIPNew n K (RIPPar (RIPVOut a b) A))"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact nf, fact sc_at)
  have second_at: "ri_sc G T (RIPNew n K (RIPPar (RIPVOut a b) A))
      (RIPPar (RIPVOut a b) (RIPNew n K A))"
    by (rule ri_sc_extrusion, fact nf, fact unused_at, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2])
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, fact second_at)
qed

lemma ri_vout_exposure_cong:
  fixes G :: "'d::fs ri_nctx"
  assumes pre_at: "ri_sc G T P U"
    and mid_at: "ri_sc G T U (RIPPar (RIPVOut a b) V)"
    and post_at: "ri_sc G T V Q"
  shows "ri_sc G T P (RIPPar (RIPVOut a b) Q)"
proof -
  have both_at: "ri_proc_wf G T (RIPPar (RIPVOut a b) V)"
    by (rule ri_sc_target, fact mid_at)
  have out_at: "ri_proc_wf G T (RIPVOut a b)"
    by (rule ri_completion_wf_par_components[THEN conjunct1], fact both_at)
  have end_at: "ri_sc G T (RIPPar (RIPVOut a b) V) (RIPPar (RIPVOut a b) Q)"
    by (rule ri_sc_par_right, fact out_at, fact post_at)
  show ?thesis by (rule ri_sc.SCTrans, fact pre_at, rule ri_sc.SCTrans, fact mid_at, fact end_at)
qed

lemma ri_lts_vout_exposure_aux:
  fixes G :: "'d::fs ri_nctx"
  assumes edge_at: "ri_lts k G T P l Q" and eq_at: "l = RIAVOut a b"
  shows "ri_sc G T P (RIPPar (RIPVOut a b) Q)"
  using edge_at eq_at
proof (induction arbitrary: a b rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn then show ?case by simp
next
  case LVOut
  note wf_at = LVOut.hyps(3)[THEN ri_lts_ok_source]
  note sc_at = ri_sc.SCSym[OF ri_sc_par_unit[OF wf_at]]
  show ?case using sc_at LVOut.prems by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  show ?case by (rule ri_vout_exposure_par, rule LPar.IH, fact LPar.prems, fact LPar.hyps(2))
next
  case (LRes G0 T0 n0 k0 K0 P0 l0 P1)
  note avoid_at = LRes.hyps(5)[unfolded LRes.prems ri_action_names.simps]
  have an: "n0 \<noteq> a" using avoid_at by simp
  show ?case by (rule ri_vout_exposure_res, rule LRes.IH, fact LRes.prems,
      fact LRes.hyps(3), fact an, fact LRes.hyps(1), fact LRes.hyps(2))
next
  case LOpen then show ?case by simp
next
  case LCong
  note post_at = LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps]
  show ?case by (rule ri_vout_exposure_cong, fact LCong.hyps(1), rule LCong.IH, fact LCong.prems, fact post_at)
next
  case LTau then show ?case by simp
next
  case LVFill then show ?case by simp
qed

lemma ri_lts_vout_exposure:
  assumes edge_at: "ri_lts k G T P (RIAVOut a b) Q"
  shows "ri_sc G T P (RIPPar (RIPVOut a b) Q)"
  by (rule ri_lts_vout_exposure_aux, fact edge_at, rule refl)

lemma ri_vout_exposure_lts:
  fixes G :: "'d::fs ri_nctx"
  assumes sc_at: "ri_sc G T P (RIPPar (RIPVOut a b) Q)"
  shows "ri_lts k G T P (RIAVOut a b) Q"
proof -
  have both_at: "ri_proc_wf G T (RIPPar (RIPVOut a b) Q)" by (rule ri_sc_target, fact sc_at)
  note parts_at = ri_completion_wf_par_components[OF both_at]
  have out_at: "ri_proc_wf G T (RIPVOut a b)" by (fact parts_at[THEN conjunct1])
  have q_at: "ri_proc_wf G T Q" by (fact parts_at[THEN conjunct2])
  obtain D where chan_at: "G a = Some (RIValueKind D)" and obj_at: "ri_value_adm T b D"
    using out_at by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
  note fin_at = ri_proc_wf_finite[OF q_at]
  have zero_at: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2])
  have form_at: "ri_lts_ok G T (RIPVOut a b) (RIAVOut a b) RIPZero"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact out_at, rule conjI, rule exI[where x=D], rule conjI, fact chan_at, fact obj_at, fact zero_at)
  have leaf_at: "ri_lts k G T (RIPVOut a b) (RIAVOut a b) RIPZero"
    by (rule ri_lts.LVOut, fact chan_at, fact obj_at, fact form_at)
  have mid_at: "ri_lts k G T (RIPPar (RIPVOut a b) Q) (RIAVOut a b) (RIPPar RIPZero Q)"
    by (rule ri_lts_par_intro, fact leaf_at, fact q_at)
  have post_at: "ri_sc G T (RIPPar RIPZero Q) Q"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact zero_at, fact q_at, rule ri_sc_par_unit, fact q_at)
  have form_end: "ri_lts_ok G T P (RIAVOut a b) Q"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, rule ri_sc_source, fact sc_at, rule conjI, rule exI[where x=D], rule conjI, fact chan_at, fact obj_at, fact q_at)
  have post_typed: "ri_sc (ri_action_nctx G (RIAVOut a b)) (ri_action_vctx G T (RIAVOut a b)) (RIPPar RIPZero Q) Q"
    unfolding ri_action_nctx.simps ri_action_vctx.simps by (fact post_at)
  show ?thesis by (rule ri_lts.LCong, fact sc_at, fact mid_at, fact post_typed, fact form_end)
qed

lemma ri_lts_vout_exposure_iff:
  "ri_lts k G T P (RIAVOut a b) Q \<longleftrightarrow> ri_sc G T P (RIPPar (RIPVOut a b) Q)"
  by (rule iffI, rule ri_lts_vout_exposure, assumption, rule ri_vout_exposure_lts, assumption)

end
