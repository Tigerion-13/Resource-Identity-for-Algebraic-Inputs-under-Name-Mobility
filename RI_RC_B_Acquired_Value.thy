theory RI_RC_B_Acquired_Value
  imports RI_RC_B_Value_Replay
begin

text \<open>Compose acquisition, actual receipt, actual true guard, gate,
and the terminal body suffix on one supplied open record list. Keep the
original acquisition prefix and all three selected records. This is an
open-environment theorem; no claim about projecting a sealed record
list through arbitrary alpha changes is made here.\<close>
theorem ri_rc_b_acquired_value_success:
  fixes G :: "'d::fs ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t readers Z (ri_rc_b_value_observer a x v (t h) b)"
    and pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set (h # hs). G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set readers \<subseteq> set (h # hs)"
    and dim: "ri_input_dim G (RILeaf a) D" and xf: "x \<notin> dom T" and bf: "b \<notin> dom G"
    and va: "ri_value_adm T v D" and gm: "G (c h) = Some RINameKind"
    and initial_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) Start"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>P0 Released acq rest Q R w A S W pre r between rg middle rl post GuardEnd GateStart GateEnd Qg Ql Y ss.
    rs = acq @ rest \<and> rest = pre @ [r] @ between @ [rg] @ middle @ [rl] @ post \<and>
    ri_rc_b_record_path k G T Start acq Released \<and> ri_rc_b_record_path k G T Released rest V \<and>
    ri_red_star k G T P P0 \<and>
    rtranclp (ri_pack_acquire_next G T c t) (readers,Z) ([],ri_rc_b_value_observer a x v (t h) b) \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P0) (ri_rc_b_value_observer a x v (t h) b)) Released \<and>
    ri_rc_b_record_path k G T Released pre S \<and> ri_red_cert k G T S W r \<and>
    ri_rc_b_packet_value_event k G T c t (h # hs) P0 Q R a x
      (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn (t h) b RINameKind RIPZero)) D w A S W r \<and>
    A = RIPVGuard (ri_veq_atom w v) (RIPNIn (t h) b RINameKind RIPZero) \<and> ri_value_eq T D w v \<and>
    (\<exists>GuardStart. ri_rc_b_record_path k G T W between GuardStart \<and> ri_red_cert k G T GuardStart GuardEnd rg \<and>
      ri_rc_b_guard_event k G T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v)) (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg) \<and>
    ri_rc_b_record_path k G T GuardEnd middle GateStart \<and> ri_red_cert k G T GateStart GateEnd rl \<and>
    ri_rc_b_gate_event k G T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart GateEnd rl \<and>
    ri_rc_b_record_path k G T GateEnd post V \<and> ri_rc_b_record_path k G T Ql ss Y \<and> map ri_red_leaf ss = map ri_red_leaf post \<and>
    ri_red_star k G T P Q \<and> ri_lts k G T Q (RIAVOut a v) R \<and> ri_red_star k G T R Y \<and>
    ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V"
proof -
  let ?Obs = "ri_rc_b_value_observer a x v (t h) b :: 'd ri_proc"
  let ?Packet = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  from ri_rc_b_acquisition_record_release[OF plan pw rows fresh inj dist sub initial_sc run]
  have released: "\<exists>P0 Released acq rest. rs = acq @ rest \<and>
    ri_rc_b_record_path k G T Start acq Released \<and> ri_rc_b_record_path k G T Released rest V \<and>
    ri_red_star k G T P P0 \<and> rtranclp (ri_pack_acquire_next G T c t) (readers,Z) ([],?Obs) \<and>
    ri_sc G T (RIPPar (RIPPar ?Packet P0) ?Obs) Released"
  proof (elim disjE)
    assume pending: "\<exists>Q rem Z'. rem \<noteq> [] \<and> set rem \<subseteq> set (h # hs) \<and>
      ri_red_star k G T P Q \<and> rtranclp (ri_pack_acquire_next G T c t) (readers,Z) (rem,Z') \<and>
      ri_pack_acquire_plan G T c t rem Z' ?Obs \<and> ri_sc G T (RIPPar (RIPPar ?Packet Q) Z') V"
    from pending obtain Q Z' where sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) Z') V" by (elim exE conjE)
    have hit: "ri_barb G T V (t h)" by (rule ri_rc_b_pending_lock_barb[OF sc])
    from absent hit show ?thesis by contradiction
  next
    assume success: "\<exists>P0 Released acq rest. rs = acq @ rest \<and>
      ri_rc_b_record_path k G T Start acq Released \<and> ri_rc_b_record_path k G T Released rest V \<and>
      ri_red_star k G T P P0 \<and> rtranclp (ri_pack_acquire_next G T c t) (readers,Z) ([],?Obs) \<and>
      ri_sc G T (RIPPar (RIPPar ?Packet P0) ?Obs) Released"
    show ?thesis by (fact success)
  qed
  from released obtain P0 Released acq rest where split_acq: "rs = acq @ rest"
    and acquire_path: "ri_rc_b_record_path k G T Start acq Released" and rest_path: "ri_rc_b_record_path k G T Released rest V"
    and body_acquire: "ri_red_star k G T P P0" and phases: "rtranclp (ri_pack_acquire_next G T c t) (readers,Z) ([],?Obs)"
    and sc: "ri_sc G T (RIPPar (RIPPar ?Packet P0) ?Obs) Released" by (elim exE conjE)
  note fin = ri_proc_wf_finite[OF pw]
  have lock: "G (t h) = Some RINameKind" using rows by simp
  have f0: "t ` set (h # hs) \<inter> ri_proc_names P0 = {}" using fresh ri_red_star_names_subset[OF body_acquire] by blast
  from ri_rc_b_open_value_success[OF fin[THEN conjunct1] fin[THEN conjunct2] dim xf bf va lock gm f0 inj dist sc rest_path absent]
  obtain Q R w A S W pre r between rg middle rl post GuardStart GuardEnd GateStart GateEnd Qg Ql Y ss where
    split_tail: "rest = pre @ [r] @ between @ [rg] @ middle @ [rl] @ post"
    and prefix_at: "ri_rc_b_record_path k G T Released pre S" and receipt: "ri_red_cert k G T S W r"
    and received: "ri_rc_b_packet_value_event k G T c t (h # hs) P0 Q R a x
      (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn (t h) b RINameKind RIPZero)) D w A S W r"
    and received_shape: "A = RIPVGuard (ri_veq_atom w v) (RIPNIn (t h) b RINameKind RIPZero)"
    and equal: "ri_value_eq T D w v" and body_pre: "ri_red_star k G T P0 Q" and visible: "ri_lts k G T Q (RIAVOut a v) R"
    and guard_path: "ri_rc_b_record_path k G T W between GuardStart"
    and guard_edge: "ri_red_cert k G T GuardStart GuardEnd rg"
    and guard_event: "ri_rc_b_guard_event k G T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v)) (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg"
    and guard_body: "ri_red_star k G T R Qg" and gate_body: "ri_red_star k G T Qg Ql"
    and gate_path: "ri_rc_b_record_path k G T GuardEnd middle GateStart" and gate_edge: "ri_red_cert k G T GateStart GateEnd rl"
    and gate_at: "ri_rc_b_gate_event k G T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart GateEnd rl"
    and suffix_at: "ri_rc_b_record_path k G T GateEnd post V" and projected: "ri_rc_b_record_path k G T Ql ss Y"
    and leaves: "map ri_red_leaf ss = map ri_red_leaf post" and body_post: "ri_red_star k G T R Y"
    and terminal: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V" by (elim exE conjE)
  have guard_at: "\<exists>GuardStart. ri_rc_b_record_path k G T W between GuardStart \<and>
      ri_red_cert k G T GuardStart GuardEnd rg \<and>
      ri_rc_b_guard_event k G T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v))
        (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg"
    by (rule exI[where x=GuardStart], rule conjI, fact guard_path, rule conjI, fact guard_edge, fact guard_event)
  have before: "ri_red_star k G T P Q" by (rule rtranclp_trans[OF body_acquire body_pre])
  show ?thesis
    by (rule exI[where x=P0], rule exI[where x=Released], rule exI[where x=acq], rule exI[where x=rest],
        rule exI[where x=Q], rule exI[where x=R], rule exI[where x=w], rule exI[where x=A], rule exI[where x=S], rule exI[where x=W],
        rule exI[where x=pre], rule exI[where x=r], rule exI[where x=between], rule exI[where x=rg], rule exI[where x=middle], rule exI[where x=rl],
        rule exI[where x=post], rule exI[where x=GuardEnd], rule exI[where x=GateStart], rule exI[where x=GateEnd], rule exI[where x=Qg],
        rule exI[where x=Ql], rule exI[where x=Y], rule exI[where x=ss], rule conjI, fact split_acq, rule conjI, fact split_tail,
        rule conjI, fact acquire_path, rule conjI, fact rest_path, rule conjI, fact body_acquire, rule conjI, fact phases, rule conjI, fact sc,
        rule conjI, fact prefix_at, rule conjI, fact receipt, rule conjI, fact received, rule conjI, fact received_shape, rule conjI, fact equal,
        rule conjI, fact guard_at, rule conjI, fact gate_path, rule conjI, fact gate_edge, rule conjI, fact gate_at, rule conjI, fact suffix_at,
        rule conjI, fact projected, rule conjI, fact leaves, rule conjI, fact before, rule conjI, fact visible, rule conjI, fact body_post, fact terminal)
qed

end
