theory RI_RC_B_Value_Replay
  imports RI_RC_B_Value_Success
begin

text \<open>Use the original V-Sync with the actual singleton resource of
RILeaf a. This is a source replay, not an assumed matching field.\<close>
lemma ri_rc_b_leaf_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes decl: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T v D"
    and xf: "x \<notin> dom T"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P A"
  shows "ri_red k G T (RIPPar (RIPVOut a v) (RIPVIn (RILeaf a) x P)) A"
proof -
  let ?e = "RILeaf a"
  let ?u = "\<lambda>(_::ri_role set). v"
  let ?rs = "[{[]}] :: ri_role set list"
  note fin = ri_proc_wf_finite[OF ri_proc_subst_target[OF graph]]
  have en: "ri_provider_enum k ?e ?rs" unfolding ri_provider_enum_def ri_rc_a_leaf_resources by simp
  have rho: "ri_rho ?e {[]} = a" by (rule ri_rc_a_leaf_rho[where k=k], simp add: ri_rc_a_leaf_resources)
  have pay: "ri_payload_resources G T k ?e ?u"
    unfolding ri_payload_resources_def ri_rc_a_leaf_resources
    by (intro ballI, rule exI[where x=D], simp add: rho adm decl)
  have dim: "ri_input_dim G ?e D" by (rule ri_input_dim.Leaf, fact decl)
  have agg: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k ?e ?u)) P A"
    by (simp only: ri_rc_a_leaf_aggregate, fact graph)
  have red: "ri_red k G T (RIPPar (ri_provider_list ?e ?u ?rs) (RIPVIn ?e x P)) A"
    by (rule ri_red.Prim, rule ri_prim.VSync, fact en, fact pay, fact dim, fact xf, fact agg)
  have ow: "ri_proc_wf G T (RIPVOut a v)" by (rule ri_proc_wf.WFVOut, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact decl, fact adm)
  have iw: "ri_proc_wf G T (RIPVIn ?e x P)" by (rule ri_proc_wf.WFVIn, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact dim, fact xf, rule ri_proc_subst_source, fact graph)
  have pre: "ri_sc G T (RIPPar (RIPVOut a v) (RIPVIn ?e x P)) (RIPPar (ri_provider_list ?e ?u ?rs) (RIPVIn ?e x P))"
    unfolding ri_provider_list.simps rho by (rule ri_sc_par_left, rule ri_sc.SCSym, rule ri_sc_par_unit, fact ow, fact iw)
  show ?thesis by (rule ri_red.RedCong, fact pre, fact red, rule ri_sc.SCRef, rule ri_red_subject, fact red)
qed

lemma ri_rc_b_value_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes out: "ri_lts k G T P (RIAVOut a v) R"
    and decl: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T v D"
    and xf: "x \<notin> dom T" and bf: "b \<notin> dom G"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and gm: "G (c h) = Some RINameKind"
  shows "ri_red_star k G T
    (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_value_observer a x v (t h) b))
    (RIPPar (ri_pack_outputs c t hs) R)"
proof -
  let ?Packet = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?OldPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b RINameKind (RIPZero :: 'd ri_proc)"
  let ?Body = "RIPVGuard (ri_veq_atom (RI_X x) v) ?Gate"
  let ?Received = "RIPVGuard (ri_veq_atom v v) ?Gate"
  let ?Input = "RIPVIn (RILeaf a) x ?Body"
  let ?Provider = "RIPVOut a v :: 'd ri_proc"
  have expose: "ri_sc G T P (RIPPar ?Provider R)" by (rule ri_lts_vout_exposure, fact out)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF expose]]
  have ow: "ri_proc_wf G T ?Provider" by (fact parts[THEN conjunct1])
  have rw: "ri_proc_wf G T R" by (fact parts[THEN conjunct2])
  note fin = ri_proc_wf_finite[OF rw]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have lock: "G (t h) = Some RINameKind" using rows by simp
  have fw: "ri_proc_wf G T ?Packet" by (rule ri_pack_outputs_wf[OF fg ft rows])
  have graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) ?Body ?Received"
    by (rule ri_rc_b_value_guard_graph[OF fg ft xf bf lock adm adm])
  have recv: "ri_red k G T (RIPPar ?Provider ?Input) ?Received"
    by (rule ri_rc_b_leaf_replay[OF decl adm xf graph])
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
  have first_step: "ri_red k G T (RIPPar (RIPPar ?Packet P) (ri_rc_b_value_observer a x v (t h) b)) (RIPPar (RIPPar ?Packet R) ?Received)"
    unfolding ri_rc_b_value_observer_def by (rule ri_red.RedCong, rule ri_sc.SCTrans, fact pre0, rule ri_sc.SCTrans, fact pre1, fact pre2, fact mix, fact rev)
  have cond: "ri_vcond_wf T (ri_veq_atom v v)" unfolding ri_vcond_wf_rules ri_vatom_wf.simps by (rule exI[where x=D], rule conjI[OF adm adm])
  have equal: "ri_value_eq T D v v" by (rule ri_value_eq_self, fact adm)
  have truth: "ri_vverdict T (ri_veq_atom v v) = RITrue" by (rule ri_rc_b_value_guard_exact[OF ft adm adm, THEN iffD2], fact equal)
  have zw: "ri_proc_wf (G(b := Some RINameKind)) T RIPZero" by (rule ri_proc_wf.WFZero, rule ri_ctx_update_finite, fact fg, fact ft)
  have gw: "ri_proc_wf G T ?Gate" by (rule ri_proc_wf.WFNIn, fact fg, fact ft, fact lock, fact bf, fact zw)
  have second_step: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Received) (RIPPar (RIPPar ?Packet R) ?Gate)"
    by (rule ri_red.ActRight, fact frw, rule ri_red.Prim, rule ri_prim.VGTrue[OF cond gw truth])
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
three primitive phases of the value observer. No defender condition is
assumed.\<close>
lemma ri_rc_b_acquired_value_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t readers Z (ri_rc_b_value_observer a x v (t h) b)"
    and out: "ri_lts k G T P (RIAVOut a v) R"
    and decl: "G a = Some (RIValueKind D)" and adm: "ri_value_adm T v D"
    and xf: "x \<notin> dom T" and bf: "b \<notin> dom G"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and gm: "G (c h) = Some RINameKind" and sub: "set readers \<subseteq> set (h # hs)"
  shows "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) (RIPPar (ri_pack_outputs c t hs) R)"
proof -
  have pw: "ri_proc_wf G T P" by (rule ri_sc_source, rule ri_lts_vout_exposure, fact out)
  note acquire = ri_pack_acquire_plan_run[OF plan pw rows sub, where k=k]
  note replay = ri_rc_b_value_replay[OF out decl adm xf bf rows gm]
  show ?thesis by (rule rtranclp_trans, fact acquire, fact replay)
qed

end
