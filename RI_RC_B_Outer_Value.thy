theory RI_RC_B_Outer_Value
  imports RI_RC_B_Sealed_Record_Path
begin

text \<open>One chosen sealed defender path, with the same terminal, is
  transported into the acquired-value reflection theorem. The projected
  event sequence is related pointwise by the protected primitive core
  relation. The final comparison uses SC at that very outer terminal.\<close>
theorem ri_rc_b_outer_value_success:
  fixes J :: "'d::fs ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and pub: "t h \<in> dom J"
    and plan: "ri_pack_acquire_plan L T c t readers Z (ri_rc_b_value_observer a x v (t h) b)"
    and pw: "ri_proc_wf L T P" and zw: "ri_proc_wf L T Z"
    and rows: "\<forall>j\<in>set (h # hs). L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set readers \<subseteq> set (h # hs)"
    and dim: "ri_input_dim L (RILeaf a) D" and xf: "x \<notin> dom T" and bf: "b \<notin> dom L"
    and va: "ri_value_adm T v D" and gm: "L (c h) = Some RINameKind"
    and pre: "ri_sc J T (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)) S"
    and path: "ri_rc_b_record_path k J T S rs V"
    and ew: "ri_ewbc k J T U V" and uf: "t h \<notin> ri_proc_names U"
  shows "\<exists>W ss Q R Y acq before r between rg middle rl after.
    ri_rc_b_record_path k L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) ss W \<and>
    list_all2 (ri_rc_b_leaf_core (dom J)) (map ri_red_leaf rs) (map ri_red_leaf ss) \<and>
    ss = acq @ (before @ [r] @ between @ [rg] @ middle @ [rl] @ after) \<and>
    ri_red_star k L T P Q \<and> ri_lts k L T Q (RIAVOut a v) R \<and> ri_red_star k L T R Y \<and>
    ri_sc J T (ri_pack_process H c t hs Y) V \<and> ri_ewbc k J T U (ri_pack_process H c t hs Y) \<and>
    (\<exists>P0 Released w A S0 W0 GuardStart GuardEnd GateStart GateEnd Qg Ql tail.
      ri_rc_b_record_path k L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) acq Released \<and>
      ri_rc_b_record_path k L T Released before S0 \<and> ri_red_cert k L T S0 W0 r \<and>
      ri_rc_b_packet_value_event k L T c t (h # hs) P0 Q R a x
        (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn (t h) b RINameKind RIPZero)) D w A S0 W0 r \<and>
      ri_value_eq T D w v \<and>
      ri_rc_b_record_path k L T W0 between GuardStart \<and> ri_red_cert k L T GuardStart GuardEnd rg \<and>
      ri_rc_b_guard_event k L T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v)) (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg \<and>
      ri_rc_b_record_path k L T GuardEnd middle GateStart \<and> ri_red_cert k L T GateStart GateEnd rl \<and>
      ri_rc_b_gate_event k L T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart GateEnd rl \<and>
      ri_rc_b_record_path k L T GateEnd after W \<and> ri_rc_b_record_path k L T Ql tail Y \<and>
      map ri_red_leaf tail = map ri_red_leaf after)"
proof -
  let ?Start = "RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z"
  from ri_rc_b_restrict_record_path[OF fj ft dc ic dis decl pre path subset_refl] obtain W ss where
    run0: "ri_rc_b_record_path k (ri_pack_open_env J H c hs) T ?Start ss W"
    and cores: "list_all2 (ri_rc_b_leaf_core (dom J)) (map ri_red_leaf rs) (map ri_red_leaf ss)"
    and post: "ri_sc J T (ri_pack_restrict H c hs W) V" by (elim exE conjE)
  have run: "ri_rc_b_record_path k L T ?Start ss W" unfolding le by (fact run0)
  have absent: "\<not> ri_barb J T V (t h)" by (rule ri_rc_b_ewbc_no_barb[OF ew uf])
  have noW: "\<not> ri_barb L T W (t h)"
  proof
    assume hit: "ri_barb L T W (t h)"
    have closed: "ri_barb J T (ri_pack_restrict H c hs W) (t h)"
      by (rule ri_rc_b_restrict_barb[OF fj ft dc ic dis decl pub], fact hit[unfolded le])
    have bad: "ri_barb J T V (t h)" by (rule ri_barb_sc[OF post closed])
    show False by (rule notE[OF absent bad])
  qed
  have ref: "ri_sc L T ?Start ?Start"
  proof -
    note fin = ri_proc_wf_finite[OF pw]
    have fw: "ri_proc_wf L T (ri_pack_outputs c t (h # hs))" by (rule ri_pack_outputs_wf[OF fin[THEN conjunct1] ft rows])
    show ?thesis by (rule ri_sc.SCRef, rule ri_colour_par_wf, rule ri_colour_par_wf, fact fw, fact pw, fact zw)
  qed
  from ri_rc_b_acquired_value_success[OF plan pw rows fresh inj dist sub dim xf bf va gm ref run noW]
  obtain Q R Y acq rest before r between rg middle rl after P0 Released w A S0 W0 GuardStart GuardEnd GateStart GateEnd Qg Ql tail where
    split_at: "ss = acq @ rest" and split_tail: "rest = before @ [r] @ between @ [rg] @ middle @ [rl] @ after"
    and body_pre: "ri_red_star k L T P Q" and visible: "ri_lts k L T Q (RIAVOut a v) R"
    and body_post: "ri_red_star k L T R Y" and terminal: "ri_sc L T (RIPPar (ri_pack_outputs c t hs) Y) W"
    and acq_path: "ri_rc_b_record_path k L T ?Start acq Released"
    and prefix_path: "ri_rc_b_record_path k L T Released before S0" and recv_edge: "ri_red_cert k L T S0 W0 r"
    and recv_event: "ri_rc_b_packet_value_event k L T c t (h # hs) P0 Q R a x
      (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn (t h) b RINameKind RIPZero)) D w A S0 W0 r"
    and equal: "ri_value_eq T D w v"
    and guard_path: "ri_rc_b_record_path k L T W0 between GuardStart" and guard_edge: "ri_red_cert k L T GuardStart GuardEnd rg"
    and guard_event: "ri_rc_b_guard_event k L T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v)) (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg"
    and gate_path: "ri_rc_b_record_path k L T GuardEnd middle GateStart" and gate_edge: "ri_red_cert k L T GateStart GateEnd rl"
    and gate_event: "ri_rc_b_gate_event k L T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart GateEnd rl"
    and suffix_path: "ri_rc_b_record_path k L T GateEnd after W" and tail_path: "ri_rc_b_record_path k L T Ql tail Y"
    and leaf_tail: "map ri_red_leaf tail = map ri_red_leaf after"
    by (elim exE conjE)
  have split_full: "ss = acq @ (before @ [r] @ between @ [rg] @ middle @ [rl] @ after)" by (fact split_at[unfolded split_tail])
  have lift: "ri_sc J T (ri_pack_process H c t hs Y) (ri_pack_restrict H c hs W)" unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc[OF fj ft dc ic dis decl], fact terminal[unfolded le])
  have end_at: "ri_sc J T (ri_pack_process H c t hs Y) V" by (rule ri_sc.SCTrans[OF lift post])
  have related: "ri_ewbc k J T U (ri_pack_process H c t hs Y)"
    by (rule ri_weak_equiv_trans, fact ew, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact end_at)
  have events: "(\<exists>P0 Released w A S0 W0 GuardStart GuardEnd GateStart GateEnd Qg Ql tail.
      ri_rc_b_record_path k L T ?Start acq Released \<and>
      ri_rc_b_record_path k L T Released before S0 \<and> ri_red_cert k L T S0 W0 r \<and>
      ri_rc_b_packet_value_event k L T c t (h # hs) P0 Q R a x
        (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn (t h) b RINameKind RIPZero)) D w A S0 W0 r \<and>
      ri_value_eq T D w v \<and>
      ri_rc_b_record_path k L T W0 between GuardStart \<and> ri_red_cert k L T GuardStart GuardEnd rg \<and>
      ri_rc_b_guard_event k L T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v)) (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg \<and>
      ri_rc_b_record_path k L T GuardEnd middle GateStart \<and> ri_red_cert k L T GateStart GateEnd rl \<and>
      ri_rc_b_gate_event k L T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart GateEnd rl \<and>
      ri_rc_b_record_path k L T GateEnd after W \<and> ri_rc_b_record_path k L T Ql tail Y \<and>
      map ri_red_leaf tail = map ri_red_leaf after)"
    by (rule exI[where x=P0], rule exI[where x=Released], rule exI[where x=w], rule exI[where x=A], rule exI[where x=S0], rule exI[where x=W0],
        rule exI[where x=GuardStart], rule exI[where x=GuardEnd], rule exI[where x=GateStart], rule exI[where x=GateEnd], rule exI[where x=Qg], rule exI[where x=Ql], rule exI[where x=tail],
        rule conjI, fact acq_path, rule conjI, fact prefix_path, rule conjI, fact recv_edge, rule conjI, fact recv_event, rule conjI, fact equal,
        rule conjI, fact guard_path, rule conjI, fact guard_edge, rule conjI, fact guard_event, rule conjI, fact gate_path, rule conjI, fact gate_edge,
        rule conjI, fact gate_event, rule conjI, fact suffix_path, rule conjI, fact tail_path, fact leaf_tail)
  show ?thesis by (rule exI[where x=W], rule exI[where x=ss], rule exI[where x=Q], rule exI[where x=R], rule exI[where x=Y],
    rule exI[where x=acq], rule exI[where x=before], rule exI[where x=r], rule exI[where x=between], rule exI[where x=rg], rule exI[where x=middle], rule exI[where x=rl], rule exI[where x=after],
    rule conjI, fact run, rule conjI, fact cores, rule conjI, fact split_full, rule conjI, fact body_pre, rule conjI, fact visible, rule conjI, fact body_post, rule conjI, fact end_at, rule conjI, fact related, fact events)
qed

end
