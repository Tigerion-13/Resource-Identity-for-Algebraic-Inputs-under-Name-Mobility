theory RI_RC_B_Guard_Lock
  imports RI_RC_B_Record_Phases RI_RC_B_Guard_Phase RI_RC_B_Lock_Repack
begin

text \<open>The lock packet cannot disappear after the guard has failed.
The terminal SC is preserved even for an empty suffix.\<close>
lemma ri_rc_b_inert_head_barb_star:
  fixes G :: "'d::fs ri_nctx"
  assumes sc: "ri_sc G T (RIPPar (ri_pack_outputs c t (h # hs)) P) S"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and run: "ri_red_star k G T S V"
  shows "ri_barb G T V (t h)"
proof -
  from ri_rc_b_star_from_sc[OF sc run] obtain E where
    path: "ri_red_star k G T (RIPPar (ri_pack_outputs c t (h # hs)) P) E"
    and ev: "ri_sc G T E V" by (elim exE conjE)
  from ri_rc_b_inert_packet_star[OF ri_sc_source[OF sc] fresh path] obtain Q where
    eq: "ri_sc G T (RIPPar (ri_pack_outputs c t (h # hs)) Q) E" by (elim exE conjE)
  have full: "ri_sc G T (RIPPar (ri_pack_outputs c t (h # hs)) Q) V"
    by (rule ri_sc.SCTrans, fact eq, fact ev)
  have unit: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) RIPZero)
      (RIPPar (ri_pack_outputs c t (h # hs)) Q)"
    by (rule ri_sc_par_unit, rule ri_sc_source, fact full)
  have full_zero: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) RIPZero) V"
    by (rule ri_sc.SCTrans, fact unit, fact full)
  show ?thesis by (rule ri_rc_b_pending_lock_barb[OF full_zero])
qed

text \<open>Before the guard fires, the left hand packet is inert and every
internal edge projects to the original body. Once the guard fires, its
actual record, verdict and exact mixed target are kept together.\<close>
definition ri_rc_b_guard_event where
  "ri_rc_b_guard_event k G T c t hs P Q a A S W r \<longleftrightarrow>
    (\<exists>sc_cert pre_route post_cert post_route J U L W0 p tag i j B.
      ri_red_star k G T P Q \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (ri_guard_wrap a A)) S \<and>
      ri_red_cert k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (ri_guard_wrap a A)) W
        (RIBRCong sc_cert pre_route r post_cert post_route) \<and>
      ri_red_leaf (RIBRCong sc_cert pre_route r post_cert post_route) = (J,U,L,W0,p) \<and>
      ri_primitive_slots p = [(tag,i)] \<and>
      ri_record_prefix_origin (RIBRCong sc_cert pre_route r post_cert post_route) tag i = RIBRight # j \<and>
      ri_red k G T (ri_guard_wrap a A) B \<and> ri_guard_verdict G T a \<noteq> RIUnknown \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q)
        (if ri_guard_verdict G T a = RITrue then A else RIPZero)) W)"

lemma ri_rc_b_guard_packet_step:
  fixes G :: "'d::fs ri_nctx"
  assumes pending: "\<exists>Q. ri_red_star k G T P Q \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (ri_guard_wrap a A)) S"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and edge: "ri_red_cert k G T S W r"
  shows "(\<exists>Q. ri_red_star k G T P Q \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (ri_guard_wrap a A)) W) \<or>
    (\<exists>Q. ri_rc_b_guard_event k G T c t hs P Q a A S W r)"
proof -
  let ?Packet = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Guard = "ri_guard_wrap a A"
  from pending obtain Q where body: "ri_red_star k G T P Q"
    and sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) ?Guard) S" by (elim exE conjE)
  from ri_rc_b_record_pre_sc[OF sc edge] obtain sc_cert pre_route post_cert post_route where
    moved: "ri_red_cert k G T (RIPPar (RIPPar ?Packet Q) ?Guard) W
      (RIBRCong sc_cert pre_route r post_cert post_route)" by (elim exE)
  from ri_rc_b_guard_phase_step[OF moved] show ?thesis
  proof (elim disjE)
    assume internal: "\<exists>B. ri_red k G T (RIPPar ?Packet Q) B \<and> ri_sc G T (RIPPar B ?Guard) W"
    from internal obtain B where red: "ri_red k G T (RIPPar ?Packet Q) B"
      and post_sc: "ri_sc G T (RIPPar B ?Guard) W" by (elim exE conjE)
    have qf: "t ` set hs \<inter> ri_proc_names Q = {}"
      using ri_red_star_names_subset[OF body] fresh by blast
    from ri_pack_outputs_red_reflect[OF red qf] obtain R where
      body_step: "ri_red k G T Q R" and left_sc: "ri_sc G T (RIPPar ?Packet R) B" by (elim exE conjE)
    have more: "ri_red_star k G T P R" by (rule rtranclp.rtrancl_into_rtrancl, fact body, fact body_step)
    have gw: "ri_proc_wf G T ?Guard" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_source, fact post_sc)
    have terminal_sc: "ri_sc G T (RIPPar (RIPPar ?Packet R) ?Guard) W"
      by (rule ri_sc.SCTrans, rule ri_sc_par_left, fact left_sc, fact gw, fact post_sc)
    show ?thesis by (rule disjI1, rule exI[where x=R], rule conjI, fact more, fact terminal_sc)
  next
    assume selected: "\<exists>J U L W0 p tag i j B.
      ri_red_leaf (RIBRCong sc_cert pre_route r post_cert post_route) = (J,U,L,W0,p) \<and>
      ri_primitive_slots p = [(tag,i)] \<and>
      ri_record_prefix_origin (RIBRCong sc_cert pre_route r post_cert post_route) tag i = RIBRight # j \<and>
      ri_red k G T ?Guard B \<and> ri_guard_verdict G T a \<noteq> RIUnknown \<and>
      ri_sc G T (RIPPar (RIPPar ?Packet Q) (if ri_guard_verdict G T a = RITrue then A else RIPZero)) W"
    from selected obtain J U L W0 p tag i j B where
      leaf: "ri_red_leaf (RIBRCong sc_cert pre_route r post_cert post_route) = (J,U,L,W0,p)"
      and slots: "ri_primitive_slots p = [(tag,i)]"
      and origin: "ri_record_prefix_origin (RIBRCong sc_cert pre_route r post_cert post_route) tag i = RIBRight # j"
      and control: "ri_red k G T ?Guard B" and verdict: "ri_guard_verdict G T a \<noteq> RIUnknown"
      and post_sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) (if ri_guard_verdict G T a = RITrue then A else RIPZero)) W"
      by (elim exE conjE)
    show ?thesis unfolding ri_rc_b_guard_event_def
      by (rule disjI2, rule exI[where x=Q], rule exI[where x=sc_cert], rule exI[where x=pre_route],
          rule exI[where x=post_cert], rule exI[where x=post_route], rule exI[where x=J], rule exI[where x=U],
          rule exI[where x=L], rule exI[where x=W0], rule exI[where x=p], rule exI[where x=tag],
          rule exI[where x=i], rule exI[where x=j], rule exI[where x=B], rule conjI, fact body,
          rule conjI, fact sc, rule conjI, fact moved, rule conjI, fact leaf, rule conjI, fact slots,
          rule conjI, fact origin, rule conjI, fact control, rule conjI, fact verdict, fact post_sc)
  qed
qed

text \<open>On the actual supplied record list, no unexecuted guard or false
verdict can reach an endpoint without the head lock barb. The successful
branch retains the actual guard event and its unchanged suffix. The
continuation is not assumed to have executed yet.\<close>
theorem ri_rc_b_guard_lock_success:
  fixes G :: "'d::fs ri_nctx"
  assumes initial_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_guard_wrap a A)) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and run: "ri_rc_b_record_path k G T Start rs V"
    and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>pre r post S W Q. rs = pre @ [r] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W r \<and>
    ri_rc_b_guard_event k G T c t (h # hs) P Q a A S W r \<and>
    ri_guard_verdict G T a = RITrue \<and> ri_red_star k G T P Q \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) A) W \<and>
    ri_rc_b_record_path k G T W post V"
proof -
  let ?Packet = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?Guard = "ri_guard_wrap a A"
  let ?Pending = "\<lambda>Z. \<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar ?Packet Q) ?Guard) Z"
  let ?Selected = "\<lambda>S W r. \<exists>Q. ri_rc_b_guard_event k G T c t (h # hs) P Q a A S W r"
  have init: "?Pending Start" by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, fact initial_sc)
  have phase_step: "\<And>S W r. ?Pending S \<Longrightarrow> ri_red_cert k G T S W r \<Longrightarrow> ?Pending W \<or> ?Selected S W r"
  proof -
    fix S W r
    assume pending_at: "?Pending S" and edge_at: "ri_red_cert k G T S W r"
    note reflected = ri_rc_b_guard_packet_step[
      where k=k and G=G and T=T and c=c and t=t and hs="h # hs" and P=P and a=a and A=A
        and S=S and W=W and r=r, OF pending_at fresh edge_at]
    show "?Pending W \<or> ?Selected S W r" by (fact reflected)
  qed
  have classified_path: "?Pending V \<or> (\<exists>pre r post S W. rs = pre @ [r] @ post \<and>
      ri_rc_b_record_path k G T Start pre S \<and> ?Pending S \<and> ri_red_cert k G T S W r \<and>
      ?Selected S W r \<and> ri_rc_b_record_path k G T W post V)"
  proof (rule ri_rc_b_record_first_event[where I="?Pending" and D="?Selected"
        and k=k and G=G and T=T and P=Start and rs=rs and V=V])
    show "?Pending Start" by (fact init)
    show "\<And>S W r. ?Pending S \<Longrightarrow> ri_red_cert k G T S W r \<Longrightarrow> ?Pending W \<or> ?Selected S W r"
      by (fact phase_step)
    show "ri_rc_b_record_path k G T Start rs V" by (fact run)
  qed
  from classified_path show ?thesis
  proof (elim disjE)
    assume pend: "?Pending V"
    from pend obtain Q where sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) ?Guard) V" by (elim exE conjE)
    have hit: "ri_barb G T V (t h)" by (rule ri_rc_b_pending_lock_barb[OF sc])
    have impossible: False by (rule notE[OF absent hit])
    show ?thesis by (rule FalseE[OF impossible])
  next
    assume selected: "\<exists>pre r post S W. rs = pre @ [r] @ post \<and>
      ri_rc_b_record_path k G T Start pre S \<and> ?Pending S \<and> ri_red_cert k G T S W r \<and>
      ?Selected S W r \<and> ri_rc_b_record_path k G T W post V"
    from selected obtain pre r post S W Qpending Q where
      split_at: "rs = pre @ [r] @ post"
      and prefix_path: "ri_rc_b_record_path k G T Start pre S"
      and pending_body: "ri_red_star k G T P Qpending"
      and pending_sc: "ri_sc G T (RIPPar (RIPPar ?Packet Qpending) ?Guard) S"
      and edge: "ri_red_cert k G T S W r"
      and event: "ri_rc_b_guard_event k G T c t (h # hs) P Q a A S W r"
      and suffix: "ri_rc_b_record_path k G T W post V"
      by (elim exE conjE)
    from event have body: "ri_red_star k G T P Q"
      and residual_sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) (if ri_guard_verdict G T a = RITrue then A else RIPZero)) W"
      unfolding ri_rc_b_guard_event_def by blast+
    have truth: "ri_guard_verdict G T a = RITrue"
    proof (rule ccontr)
      assume not_true: "ri_guard_verdict G T a \<noteq> RITrue"
      have zero_sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) RIPZero) W" using residual_sc not_true by simp
      have wf: "ri_proc_wf G T (RIPPar ?Packet Q)"
        by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_source, fact zero_sc)
      have sc: "ri_sc G T (RIPPar ?Packet Q) W"
        by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_sc_par_unit, fact wf, fact zero_sc)
      have qf: "t ` set (h # hs) \<inter> ri_proc_names Q = {}" using ri_red_star_names_subset[OF body] fresh by blast
      have hit: "ri_barb G T V (t h)"
        by (rule ri_rc_b_inert_head_barb_star[OF sc qf ri_rc_b_record_path_forget[OF suffix]])
      show False by (rule notE[OF absent hit])
    qed
    have opened_sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) A) W" using residual_sc truth by simp
    show ?thesis
      by (rule exI[where x=pre], rule exI[where x=r], rule exI[where x=post],
          rule exI[where x=S], rule exI[where x=W], rule exI[where x=Q],
          rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact edge,
          rule conjI, fact event, rule conjI, fact truth, rule conjI, fact body,
          rule conjI, fact opened_sc, fact suffix)
  qed
qed

end
