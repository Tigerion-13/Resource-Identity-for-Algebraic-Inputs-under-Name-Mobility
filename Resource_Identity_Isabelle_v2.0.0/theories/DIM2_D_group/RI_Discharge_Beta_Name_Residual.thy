theory RI_Discharge_Beta_Name_Residual
  imports RI_Discharge_Beta_Isolation
    RI_Pack_Acquisition_Outer
    RI_NWSS_Seal_Tau_Field
begin

text \<open>The singleton acquisition packet is an existing exact inversion
principle for an isolated name sender and receiver. The spectator is zero.
Opening the private owner first handles arbitrary surrounding RedCong.\<close>

lemma ri_rc_a_nbeta_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "n \<notin> dom G" and df: "d \<notin> dom G" and dn: "d \<noteq> n"
    and dec: "G b = Some K"
    and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := b)) RI_X P A"
    and red: "ri_red k G T (ri_rc_a_nbeta d b n K P) V"
  shows "ri_sc G T V A"
proof -
  let ?J = "G(d := Some RINameKind)"
  let ?O = "RIPNOut d b :: 'd ri_proc"
  let ?I = "RIPNIn d n K P"
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  note fin = ri_proc_wf_finite[OF aw]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have fj: "finite (dom ?J)" by (rule ri_ctx_update_finite, fact fg)
  have ext: "ri_ctx_extends G ?J" by (rule ri_ctx_fresh_extend, fact df)
  have nj: "n \<notin> dom ?J" using nf dn by simp
  have bj: "?J b = Some K" by (rule ri_ctx_extends_at, fact ext, fact dec)
  have g: "ri_proc_subst (?J(n := Some K)) T ?J T (id(n := b)) RI_X P A"
    by (rule ri_name_receive_weaken, fact graph, fact fj, fact ft, fact ext,
        simp add: ri_ctx_extends_def, fact nj, fact bj)
  have ow: "ri_proc_wf ?J T ?O" by (rule ri_proc_wf.WFNOut, fact fj, fact ft, simp, fact bj)
  have iw: "ri_proc_wf ?J T ?I" by (rule ri_proc_wf.WFNIn, fact fj, fact ft, simp, fact nj, rule ri_proc_subst_source, fact g)
  have bw: "ri_proc_wf ?J T (RIPPar ?O ?I)" by (rule ri_proc_wf.WFPar, fact fj, fact ft, fact ow, fact iw)
  have own: "ri_owner_extract G T d RINameKind (ri_rc_a_nbeta d b n K P) (RIPPar ?O ?I)"
    unfolding ri_rc_a_nbeta_def by (rule ri_owner_extract.OEHere, fact df, fact bw)
  from ri_owner_red_transport_at[OF ri_owner_red_transport_all[OF red] own]
  obtain B where step: "ri_red k ?J T (RIPPar ?O ?I) B" and outer: "ri_sc G T V (RIPNew d RINameKind B)"
    by (elim exE conjE)
  have zw: "ri_proc_wf ?J T (RIPZero :: 'd ri_proc)" by (rule ri_proc_wf.WFZero, fact fj, fact ft)
  have oz: "ri_proc_wf ?J T (RIPPar ?O RIPZero)" by (rule ri_proc_wf.WFPar, fact fj, fact ft, fact ow, fact zw)
  have p1: "ri_sc ?J T (RIPPar (RIPPar ?O RIPZero) RIPZero) (RIPPar ?O RIPZero)" by (rule ri_sc_par_unit, fact oz)
  have p2: "ri_sc ?J T (RIPPar ?O RIPZero) ?O" by (rule ri_sc_par_unit, fact ow)
  have p3: "ri_sc ?J T (RIPPar (RIPPar (RIPPar ?O RIPZero) RIPZero) ?I) (RIPPar ?O ?I)"
    by (rule ri_sc_par_left, rule ri_sc.SCTrans[OF p1 p2], fact iw)
  fix h :: ri_handle
  let ?c = "\<lambda>(_::ri_handle). b"
  let ?t = "\<lambda>(_::ri_handle). d"
  have packet: "ri_red k ?J T (RIPPar (RIPPar (ri_pack_outputs ?c ?t [h]) RIPZero) (RIPNIn (?t h) n K P)) B"
    by (simp only: ri_pack_outputs.simps, rule ri_red.RedCong, fact p3, fact step, rule ri_sc.SCRef, rule ri_red_subject, fact step)
  have fresh: "?t ` set [h] \<inter> ri_proc_names (RIPZero :: 'd ri_proc) = {}" by (simp add: ri_names_zero)
  have inj: "inj_on ?t (set [h])" by simp
  have hm: "h \<in> set [h]" by simp
  have dist: "distinct [h]" by simp
  have cases: "(\<exists>Z. ri_red k ?J T RIPZero Z \<and>
      ri_sc ?J T (RIPPar (RIPPar (ri_pack_outputs ?c ?t [h]) Z) ?I) B) \<or>
      (\<exists>m X Y. ri_lts k ?J T ?I (RIANIn d m K) X \<and>
      ri_proc_subst (?J(m := Some K)) T ?J T (id(m := b)) RI_X X Y \<and>
      ri_sc ?J T (RIPPar (RIPPar RIPZero RIPZero) Y) B)"
    using ri_pack_pending_step[OF packet fresh inj hm dist] by simp
  from cases obtain m X Y where receive: "ri_lts k ?J T ?I (RIANIn d m K) X"
    and actual: "ri_proc_subst (?J(m := Some K)) T ?J T (id(m := b)) RI_X X Y"
    and finish: "ri_sc ?J T (RIPPar (RIPPar RIPZero RIPZero) Y) B"
    by (auto dest: ri_red_required_tag)
  have ya: "ri_sc ?J T Y A" by (rule ri_isolated_nin_receive_exact[OF receive nj bj g actual])
  have yw: "ri_proc_wf ?J T Y" by (rule ri_proc_subst_target, fact actual)
  have zz: "ri_sc ?J T (RIPPar RIPZero RIPZero) (RIPZero :: 'd ri_proc)" by (rule ri_sc_par_unit, fact zw)
  have zu: "ri_sc ?J T (RIPPar (RIPPar RIPZero RIPZero) Y) (RIPPar RIPZero Y)" by (rule ri_sc_par_left, fact zz, fact yw)
  have zy: "ri_sc ?J T (RIPPar RIPZero Y) Y"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact zw, fact yw, rule ri_sc_par_unit, fact yw)
  have ba: "ri_sc ?J T B A"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact finish, rule ri_sc.SCTrans, fact zu, rule ri_sc.SCTrans, fact zy, fact ya)
  have wrap: "ri_sc G T (RIPNew d RINameKind B) (RIPNew d RINameKind A)"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact df, fact ba)
  show ?thesis by (rule ri_sc.SCTrans, fact outer, rule ri_sc.SCTrans, fact wrap, rule ri_sc_vacuous_new, fact aw, fact df)
qed

end
