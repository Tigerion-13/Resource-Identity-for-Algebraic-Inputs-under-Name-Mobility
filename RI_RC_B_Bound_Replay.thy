theory RI_RC_B_Bound_Replay
  imports RI_RC_B_Bound_Name RI_Causal_Bound_Replay
begin

lemma ri_rc_b_name_trigger_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes out: "ri_lts k G T P (RIANOut a v) R"
    and decl: "G a = Some RINameKind" and adm: "G v = Some K"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and gm: "G (c h) = Some RINameKind"
    and guard: "ri_ncond_wf (G(x := Some K)) g" and trig: "G s = Some RINameKind"
    and truth: "ri_nverdict G (ri_ncond_rename (id(x := v)) g) = RITrue" and jf: "j \<notin> set hs"
  shows "ri_red_star k G T
    (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K g (t h) b (Some s)))
    (RIPPar (ri_pack_outputs (c(j := v)) (t(j := s)) (j # hs)) R)"
proof -
  let ?Packet = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?OldPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b RINameKind (RIPNOut s v :: 'd ri_proc)"
  let ?Body = "RIPNGuard g (RIPNIn (t h) b RINameKind (RIPNOut s x))"
  let ?Received = "RIPNGuard (ri_ncond_rename (id(x := v)) g) ?Gate"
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
  have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have trigger: "\<forall>n. Some s = Some n \<longrightarrow> G n = Some RINameKind" using trig by simp
  note graph0 = ri_rc_b_name_guard_graph[OF fg fg ft ext xf bf bx adm lock bf guard trigger]
  have graph: "ri_proc_subst (G(x := Some K)) T G T (id(x := v)) RI_X ?Body ?Received"
    by (fact graph0[unfolded ri_rc_b_name_tail.simps])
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
  have first_step: "ri_red k G T (RIPPar (RIPPar ?Packet P) (ri_rc_b_name_observer a x K g (t h) b (Some s))) (RIPPar (RIPPar ?Packet R) ?Received)"
    unfolding ri_rc_b_name_observer_def ri_rc_b_name_tail.simps by (rule ri_red.RedCong, rule ri_sc.SCTrans, fact pre0, rule ri_sc.SCTrans, fact pre1, fact pre2, fact mix, fact rev)
  have cond: "ri_ncond_wf G (ri_ncond_rename (id(x := v)) g)"
  proof -
    note pair = ri_rc_b_name_receive_pair[OF fg fg ft ext xf adm]
    have typed: "ri_typed_map (G(x := Some K)) G (id(x := v))" by (fact pair[unfolded ri_subst_pair_def, THEN conjunct1])
    show ?thesis by (rule ri_ncond_wf_rename[OF guard typed])
  qed
  have gate_wf: "ri_proc_wf G T ?Gate"
  proof -
    have sd: "s \<noteq> b" and vd: "v \<noteq> b" using trig adm bf by auto+
    have tw: "ri_proc_wf (G(b := Some RINameKind)) T (RIPNOut s v)" by (rule ri_proc_wf.WFNOut, rule ri_ctx_update_finite, fact fg, fact ft, use sd trig in simp, use vd adm in simp)
    show ?thesis by (rule ri_proc_wf.WFNIn[OF fg ft lock bf tw])
  qed
  have second_step: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Received) (RIPPar (RIPPar ?Packet R) ?Gate)"
    by (rule ri_red.ActRight, fact frw, rule ri_red.Prim, rule ri_prim.NGTrue[OF cond gate_wf truth])
  have tail_wf: "ri_proc_wf G T (ri_rc_b_name_tail (Some s) v)" by (rule ri_rc_b_name_tail_wf[OF fg ft adm trigger])
  note zg = ri_rc_b_name_tail_gate_graph[OF tail_wf bf gm, unfolded ri_rc_b_name_tail.simps]
  have consume: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Gate) (RIPPar ?OldPacket (RIPPar (RIPNOut s v) R))"
    by (rule ri_rc_b_gate_forward[where P=R and h=h and hs=hs and c=c and t=t, OF rw rows gm bf zg])
  have old_rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None" using rows by simp
  have old_wf: "ri_proc_wf G T ?OldPacket" by (rule ri_pack_outputs_wf[OF fg ft old_rows])
  have old: "ri_pack_outputs (c(j := v)) (t(j := s)) hs = ?OldPacket" using jf by (induction hs) auto
  have packet: "ri_pack_outputs (c(j := v)) (t(j := s)) (j # hs) = RIPPar (RIPNOut s v) ?OldPacket" by (simp only: ri_pack_outputs.simps fun_upd_same old)
  have tw: "ri_proc_wf G T (RIPNOut s v)" by (fact tail_wf[unfolded ri_rc_b_name_tail.simps])
  have clean: "ri_sc G T (RIPPar ?OldPacket (RIPPar (RIPNOut s v) R)) (RIPPar (ri_pack_outputs (c(j := v)) (t(j := s)) (j # hs)) R)"
    unfolding packet by (rule ri_sc.SCTrans, rule ri_sc_par_swap_heads[OF old_wf tw rw], rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF tw old_wf rw])
  have third_step: "ri_red k G T (RIPPar (RIPPar ?Packet R) ?Gate) (RIPPar (ri_pack_outputs (c(j := v)) (t(j := s)) (j # hs)) R)"
    by (rule ri_red.RedCong, rule ri_sc.SCRef, rule ri_red_source, fact consume, fact consume, fact clean)
  show ?thesis by (rule rtranclp.rtrancl_into_rtrancl, rule rtranclp.rtrancl_into_rtrancl,
      rule r_into_rtranclp, fact first_step, fact second_step, fact third_step)
qed


text \<open>Source-only replay at a refreshed bound payload. First acquire
and restore the old packet in the old environment. Open the restriction
only in the construction of the mixed step, and close the whole success
path again. The source Body residual is exactly the given LTS residual.\<close>
lemma ri_rc_b_bound_replay:
  fixes G :: "'d::fs ri_nctx"
  assumes out: "ri_lts k G T P (RIABOut a m K) R"
    and decl: "G a = Some RINameKind" and trig: "G s = Some RINameKind"
    and xf: "x \<notin> dom (G(m := Some K))" and bf: "b \<notin> dom (G(m := Some K))" and bx: "b \<noteq> x"
    and enum: "set names = {n. G n = Some K}"
    and rows: "\<forall>i\<in>set (h # hs). G (t i) = Some RINameKind \<and> G (c i) \<noteq> None"
    and gm: "G (c h) = Some RINameKind" and jf: "j \<notin> set hs"
  shows "\<exists>W. ri_red_star k G T
    (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s)))
    W \<and> ri_sc G T W (RIPNew m K (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) R))"
proof -
  let ?Opened = "G(m := Some K)"
  let ?F = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?Obs = "ri_rc_b_name_observer a x K (ri_rc_b_fresh_test x names) (t h) b (Some s)"
  let ?Prov = "RIPNOut a m :: 'd ri_proc"
  let ?End = "RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) R"
  have mf: "m \<notin> dom G" by (fact ri_lts_label[OF out, unfolded ri_action_wf.simps, THEN conjunct2])
  have expose: "ri_sc G T P (RIPNew m K (RIPPar ?Prov R))" by (rule ri_lts_bout_exposure, fact out)
  have pw: "ri_proc_wf G T P" by (rule ri_lts_source, fact out)
  note fin = ri_proc_wf_finite[OF pw]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have fo: "finite (dom ?Opened)" by (rule ri_ctx_update_finite, fact fg)
  have ext: "ri_ctx_extends G ?Opened" by (rule ri_ctx_fresh_extend, fact mf)
  have lock: "G (t h) = Some RINameKind" using rows by simp
  have xold: "x \<notin> dom G" and bold: "b \<notin> dom G" using xf bf by (auto simp: ri_scope_dom_update)+
  have xnot: "x \<notin> set names" using xold enum by auto
  have guard: "ri_ncond_wf (G(x := Some K)) (ri_rc_b_fresh_test x names)"
    by (rule ri_rc_b_fresh_test_wf, simp, use enum xnot in auto)
  have trig_at: "\<forall>n. Some s = Some n \<longrightarrow> G n = Some RINameKind" using trig by simp
  have obs_w: "ri_proc_wf G T ?Obs" by (rule ri_rc_b_name_observer_wf[OF fg ft xold bold bx decl lock guard trig_at])
  have fw: "ri_proc_wf G T ?F" by (rule ri_pack_outputs_wf[OF fg ft rows])
  have obs_open: "ri_proc_wf ?Opened T ?Obs" by (rule ri_owner_weaken_one[OF obs_w mf])
  have fw_open: "ri_proc_wf ?Opened T ?F" by (rule ri_owner_weaken_one[OF fw mf])
  have whole: "ri_proc_wf ?Opened T (RIPPar ?Prov R)" by (rule ri_bout_exposure_body_wf, fact out)
  have ow: "ri_proc_wf ?Opened T ?Prov" and rw: "ri_proc_wf ?Opened T R" using ri_completion_wf_par_components[OF whole] by blast+
  have qo: "ri_proc_wf G T (RIPPar ?F ?Obs)" by (rule ri_colour_par_wf[OF fw obs_w])
  have pre0: "ri_sc G T (RIPPar (RIPPar ?F P) ?Obs) (RIPPar P (RIPPar ?F ?Obs))"
    by (rule ri_sc.SCTrans, rule ri_sc_par_assoc_wf[OF fw pw obs_w], rule ri_sc_par_swap_heads[OF fw pw obs_w])
  have pre1: "ri_sc G T (RIPPar P (RIPPar ?F ?Obs)) (RIPPar (RIPNew m K (RIPPar ?Prov R)) (RIPPar ?F ?Obs))"
    by (rule ri_sc_par_left, fact expose, fact qo)
  have pre2: "ri_sc G T (RIPPar (RIPNew m K (RIPPar ?Prov R)) (RIPPar ?F ?Obs)) (RIPNew m K (RIPPar (RIPPar ?Prov R) (RIPPar ?F ?Obs)))"
    by (rule ri_owner_hoist_left[OF mf whole qo])
  have arrange: "ri_sc ?Opened T (RIPPar (RIPPar ?Prov R) (RIPPar ?F ?Obs)) (RIPPar (RIPPar ?F (RIPPar ?Prov R)) ?Obs)"
    by (rule ri_sc.SCTrans, rule ri_sc_par_swap_heads, fact whole, fact fw_open, fact obs_open,
        rule ri_sc.SCSym, rule ri_sc_par_assoc_wf[OF fw_open whole obs_open])
  have pre: "ri_sc G T (RIPPar (RIPPar ?F P) ?Obs) (RIPNew m K (RIPPar (RIPPar ?F (RIPPar ?Prov R)) ?Obs))"
    by (rule ri_sc.SCTrans, fact pre0, rule ri_sc.SCTrans, fact pre1, rule ri_sc.SCTrans, fact pre2,
        rule ri_sc.SCNew[OF fg ft mf arrange])
  have aopen: "?Opened a = Some RINameKind" by (rule ri_ctx_extends_at[OF ext decl])
  have sopen: "?Opened s = Some RINameKind" by (rule ri_ctx_extends_at[OF ext trig])
  have gm_open: "?Opened (c h) = Some RINameKind" by (rule ri_ctx_extends_at[OF ext gm])
  have rows_open: "\<forall>i\<in>set (h # hs). ?Opened (t i) = Some RINameKind \<and> ?Opened (c i) \<noteq> None" using rows ri_ctx_extends_at[OF ext] by (auto simp: dom_def)
  have guard_open: "ri_ncond_wf (?Opened(x := Some K)) (ri_rc_b_fresh_test x names)"
    by (rule ri_rc_b_fresh_test_wf, simp, use enum xnot mf in auto)
  have mdecl: "?Opened m = Some K" by simp
  have truth: "ri_nverdict ?Opened (ri_ncond_rename (id(x := m)) (ri_rc_b_fresh_test x names)) = RITrue"
    unfolding ri_rc_b_fresh_test_receive[OF xnot] by (rule ri_rc_b_typed_fresh_test[OF ext mdecl enum, THEN iffD2], fact mf)
  have edge_at: "ri_lts k ?Opened T (RIPPar ?Prov R) (RIANOut a m) R" by (rule ri_nout_exposure_lts, rule ri_sc.SCRef, fact whole)
  have inside: "ri_red_star k ?Opened T (RIPPar (RIPPar ?F (RIPPar ?Prov R)) ?Obs) ?End"
    by (rule ri_rc_b_name_trigger_replay[OF edge_at aopen mdecl xf bf bx rows_open gm_open guard_open sopen truth jf])
  have close_path: "ri_red_star k G T (RIPNew m K (RIPPar (RIPPar ?F (RIPPar ?Prov R)) ?Obs)) (RIPNew m K ?End)"
    by (rule ri_seal_red_star_new[OF fg ft mf inside])
  show ?thesis by (rule ri_rc_b_star_from_sc[OF pre close_path])
qed

end
