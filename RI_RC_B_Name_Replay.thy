theory RI_RC_B_Name_Replay
  imports RI_RC_B_Free_Name
begin

lemma ri_rc_b_name_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes out: "ri_lts k G T P (RIANOut a v) R"
    and decl: "G a = Some RINameKind" and adm: "G v = Some K"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and gm: "G (c h) = Some RINameKind"
  shows "ri_red_star k G T
    (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K (ri_name_eq_atom x v) (t h) b None))
    (RIPPar (ri_pack_outputs c t hs) R)"
proof -
  let ?Packet = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?OldPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b RINameKind (RIPZero :: 'd ri_proc)"
  let ?Body = "RIPNGuard (ri_name_eq_atom x v) ?Gate"
  let ?Received = "RIPNGuard (ri_name_eq_atom v v) ?Gate"
  let ?Input = "RIPNIn a x K ?Body"
  let ?Provider = "RIPNOut a v :: 'd ri_proc"
  have expose: "ri_sc G T P (RIPPar ?Provider R)" by (rule ri_lts_nout_exposure, fact out)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF expose]]
  have ow: "ri_proc_wf G T ?Provider" by (fact parts[THEN conjunct1])
  have rw: "ri_proc_wf G T R" by (fact parts[THEN conjunct2])
  note fin = ri_proc_wf_finite[OF rw]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have lock: "G (t h) = Some RINameKind" using rows by simp
  have fw: "ri_proc_wf G T ?Packet" by (rule ri_pack_outputs_wf[OF fg ft rows])
  have vx: "v \<noteq> x" using adm xf by auto
  have guard: "ri_ncond_wf (G(x := Some K)) (ri_name_eq_atom x v)" using adm vx by auto
  have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have trigger: "\<forall>s. None = Some s \<longrightarrow> G s = Some RINameKind" by simp
  note graph0 = ri_rc_b_name_guard_graph[OF fg fg ft ext xf bf bx adm lock bf guard trigger]
  have graph: "ri_proc_subst (G(x := Some K)) T G T (id(x := v)) RI_X ?Body ?Received"
    by (fact graph0[unfolded ri_rc_b_name_tail.simps ri_rc_b_name_eq_receive[OF vx]])
  have recv: "ri_red k G T (RIPPar ?Provider ?Input) ?Received"
    by (rule ri_red.Prim, rule ri_prim.NCom[OF decl adm xf graph])
  have iw: "ri_proc_wf G T ?Input" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_red_source, fact recv)
  have pw: "ri_proc_wf G T P" by (rule ri_sc_source, fact expose)
  have fpw: "ri_proc_wf G T (RIPPar ?Packet P)" by (rule ri_colour_par_wf[OF fw pw])
  have frw: "ri_proc_wf G T (RIPPar ?Packet R)" by (rule ri_colour_par_wf[OF fw rw])
  have pre0: "ri_sc G T (RIPPar (RIPPar ?Packet P) ?Input) (RIPPar (RIPPar ?Packet (RIPPar ?Provider R)) ?Input)"
    by (rule ri_sc_par_left, rule ri_sc_par_right, fact fw, fact expose, fact iw)
  have pre1: "ri_sc G T (RIPPar (RIPPar ?Packet (RIPPar ?Provider R)) ?Input) (RIPPar (RIPPar (RIPPar ?Provider ?Packet) R) ?Input)"
    by (rule ri_sc_par_left, rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF fw ow rw],
        rule ri_sc_par_left, rule ri_sc_par_comm_wf[OF fw ow], fact rw, fact iw)
  have pre2: "ri_sc G T (RIPPar (RIPPar (RIPPar ?Provider ?Packet) R) ?Input) (RIPPar (RIPPar ?Provider ?Input) (RIPPar ?Packet R))"
    by (rule ri_pack_acquire_shuffle[OF ow fw rw iw])
  have mix: "ri_red k G T (RIPPar (RIPPar ?Provider ?Input) (RIPPar ?Packet R)) (RIPPar ?Received (RIPPar ?Packet R))"
    by (rule ri_red.ActLeft[OF recv frw])
  have rev: "ri_sc G T (RIPPar ?Received (RIPPar ?Packet R)) (RIPPar (RIPPar ?Packet R) ?Received)"
    by (rule ri_sc_par_comm_wf, rule ri_red_subject, fact recv, fact frw)
  have first_step: "ri_red k G T (RIPPar (RIPPar ?Packet P) (ri_rc_b_name_observer a x K (ri_name_eq_atom x v) (t h) b None)) (RIPPar (RIPPar ?Packet R) ?Received)"
    unfolding ri_rc_b_name_observer_def ri_rc_b_name_tail.simps by (rule ri_red.RedCong, rule ri_sc.SCTrans, fact pre0, rule ri_sc.SCTrans, fact pre1, fact pre2, fact mix, fact rev)
  have cond: "ri_ncond_wf G (ri_name_eq_atom v v)" using adm by auto
  have truth: "ri_nverdict G (ri_name_eq_atom v v) = RITrue" by (rule ri_rc_b_name_guard_exact[THEN iffD2], rule refl)
  have zw: "ri_proc_wf (G(b := Some RINameKind)) T RIPZero" by (rule ri_proc_wf.WFZero, rule ri_ctx_update_finite, fact fg, fact ft)
  have gw: "ri_proc_wf G T ?Gate" by (rule ri_proc_wf.WFNIn, fact fg, fact ft, fact lock, fact bf, fact zw)
  have second_step: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Received) (RIPPar (RIPPar ?Packet R) ?Gate)"
    by (rule ri_red.ActRight, fact frw, rule ri_red.Prim, rule ri_prim.NGTrue[OF cond gw truth])
  have zg: "ri_proc_subst (G(b := Some RINameKind)) T G T (id(b := c h)) RI_X RIPZero RIPZero"
    by (rule ri_rc_b_zero_gate_graph[OF fg ft bf gm])
  have consume: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Gate) (RIPPar ?OldPacket (RIPPar RIPZero R))"
    by (rule ri_rc_b_gate_forward[where P=R and h=h and hs=hs and c=c and t=t, OF rw rows gm bf zg])
  have old_rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None" using rows by simp
  have old_wf: "ri_proc_wf G T ?OldPacket" by (rule ri_pack_outputs_wf[OF fg ft old_rows])
  have clean: "ri_sc G T (RIPPar ?OldPacket (RIPPar RIPZero R)) (RIPPar ?OldPacket R)"
    by (rule ri_sc_par_right, fact old_wf, rule ri_sc.SCSym, rule ri_colour_left_unit, fact rw)
  have third_step: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Gate) (RIPPar ?OldPacket R)"
    by (rule ri_red.RedCong, rule ri_sc.SCRef, rule ri_red_source, fact consume, fact consume, fact clean)
  show ?thesis by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_into_rtrancl,
      rule r_into_rtranclp, fact first_step, fact second_step, fact third_step)
qed

text \<open>Source replay through old handle acquisition, then the actual
three primitive phases of the name observer. No defender condition is
assumed.\<close>
lemma ri_rc_b_acquired_name_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t readers Z (ri_rc_b_name_observer a x K (ri_name_eq_atom x v) (t h) b None)"
    and out: "ri_lts k G T P (RIANOut a v) R"
    and decl: "G a = Some RINameKind" and adm: "G v = Some K"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and gm: "G (c h) = Some RINameKind" and sub: "set readers \<subseteq> set (h # hs)"
  shows "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) (RIPPar (ri_pack_outputs c t hs) R)"
proof -
  have pw: "ri_proc_wf G T P" by (rule ri_sc_source, rule ri_lts_nout_exposure, fact out)
  note acquire = ri_pack_acquire_plan_run[OF plan pw rows sub, where k=k]
  note replay = ri_rc_b_name_replay[OF out decl adm xf bf bx rows gm]
  show ?thesis by (rule rtranclp_trans, fact acquire, fact replay)
qed

end
