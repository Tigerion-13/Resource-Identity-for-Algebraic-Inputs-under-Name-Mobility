theory RI_Completion_Packet_Record
  imports RI_Completion_Record_Phases
    RI_Completion_Guard_Phase
    RI_Completion_Input_Fields
begin

section \<open>Guard Lock\<close>

(* Source theory: RI_RC_B_Guard_Lock (v1.1.0). Original body follows. *)

text \<open>The lock packet cannot disappear after the guard has failed.
The terminal SC is preserved even for an empty suffix.\<close>
lemma ri_rc_b_inert_head_barb_star:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Gate Phase\<close>

(* Source theory: RI_RC_B_Gate_Phase (v1.1.0). Original body follows. *)

text \<open>The selected lock edge is an actual N-Com of the supplied
record list. The primitive payload is forced to be the head packet's
payload by the existing selection theorem. The exact receive theorem,
not EWBC contraction, establishes the typed terminal SC.\<close>
definition ri_rc_b_gate_event where
  "ri_rc_b_gate_event k G T c t h hs P Q b K Body A S W r \<longleftrightarrow>
    (\<exists>sc_cert pre_route post_cert post_route J U L W0 n B C i j X Y.
      ri_red_star k G T P Q \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (RIPNIn (t h) b K Body)) S \<and>
      ri_red_cert k G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (RIPNIn (t h) b K Body)) W
        (RIBRCong sc_cert pre_route r post_cert post_route) \<and>
      ri_red_leaf (RIBRCong sc_cert pre_route r post_cert post_route) = (J,U,L,W0,RIBPNCom (t h) (c h) n K B C) \<and>
      ri_record_prefix_origin (RIBRCong sc_cert pre_route r post_cert post_route) RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin (RIBRCong sc_cert pre_route r post_cert post_route) RITagNIn [RIBRight] = RIBRight # j \<and>
      ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T Y A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) A) W)"

lemma ri_rc_b_gate_packet_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pending: "\<exists>Q. ri_red_star k G T P Q \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (RIPNIn (t h) b K Body)) S"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and bf: "b \<notin> dom G" and gm: "G (c h) = Some K"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
    and edge: "ri_red_cert k G T S W r"
  shows "(\<exists>Q. ri_red_star k G T P Q \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (RIPNIn (t h) b K Body)) W) \<or>
    (\<exists>Q. ri_rc_b_gate_event k G T c t h hs P Q b K Body A S W r)"
proof -
  let ?FullPacket = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?OldPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b K Body"
  from pending obtain Q where body: "ri_red_star k G T P Q"
    and sc: "ri_sc G T (RIPPar (RIPPar ?FullPacket Q) ?Gate) S" by (elim exE conjE)
  have qf: "t ` set (h # hs) \<inter> ri_proc_names Q = {}" using ri_red_star_names_subset[OF body] fresh by blast
  from ri_rc_b_record_pre_sc[OF sc edge] obtain sc_cert pre_route post_cert post_route where
    moved: "ri_red_cert k G T (RIPPar (RIPPar ?FullPacket Q) ?Gate) W
      (RIBRCong sc_cert pre_route r post_cert post_route)" by (elim exE)
  let ?Record = "RIBRCong sc_cert pre_route r post_cert post_route"
  from ri_red_cert_normalize[OF moved] obtain J U L W0 prim where
    leaf: "ri_red_leaf ?Record = (J,U,L,W0,prim)"
    unfolding ri_red_routed_exposure_def by blast
  from ri_pack_pending_record_cases[OF moved leaf] show ?thesis
  proof (elim disjE)
    assume left: "\<forall>(tag,i)\<in>set (ri_primitive_slots prim). \<exists>j. ri_record_prefix_origin ?Record tag i = RIBLeft # j"
    from ri_pack_pending_internal[OF moved leaf left qf] obtain R where
      step_at: "ri_red k G T Q R" and post_sc: "ri_sc G T (RIPPar (RIPPar ?FullPacket R) ?Gate) W" by (elim exE conjE)
    have more: "ri_red_star k G T P R" by (rule rtranclp.rtrancl_into_rtrancl, fact body, fact step_at)
    show ?thesis by (rule disjI1, rule exI[where x=R], rule conjI, fact more, fact post_sc)
  next
    assume cross: "\<exists>u m n D B C i j. prim = RIBPNCom u m n D B C \<and>
      ri_record_prefix_origin ?Record RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin ?Record RITagNIn [RIBRight] = RIBRight # j"
    from cross obtain u m n D B C i j where pe: "prim = RIBPNCom u m n D B C"
      and sender: "ri_record_prefix_origin ?Record RITagNOut [RIBLeft] = RIBLeft # i"
      and recv: "ri_record_prefix_origin ?Record RITagNIn [RIBRight] = RIBRight # j" by (elim exE conjE)
    have actual_leaf: "ri_red_leaf ?Record = (J,U,L,W0,RIBPNCom u m n D B C)" by (fact leaf[unfolded pe])
    have tf: "t h \<notin> ri_proc_names Q" using qf by auto
    have hm: "h \<in> set (h # hs)" by simp
    from ri_pack_pending_cross_actual[OF moved actual_leaf sender recv tf inj hm dist] obtain X Y where
      ue: "u = t h" and me: "m = c h" and dk: "D = K"
      and receive_step: "ri_lts k G T ?Gate (RIANIn (t h) n K) X"
      and actual_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
      and post_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h (h # hs))) Q) Y) W"
      by (elim exE conjE)
    have selected_leaf: "ri_red_leaf ?Record = (J,U,L,W0,RIBPNCom (t h) (c h) n K B C)"
      by (fact actual_leaf[unfolded ue me dk])
    have rm: "remove1 h (h # hs) = hs" by simp
    have old_sc: "ri_sc G T (RIPPar (RIPPar ?OldPacket Q) Y) W" by (fact post_sc[unfolded rm])
    have receive_sc: "ri_sc G T Y A" by (rule ri_isolated_nin_receive_exact[OF receive_step bf gm graph actual_graph])
    have left_wf: "ri_proc_wf G T (RIPPar ?OldPacket Q)"
      by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_source, fact old_sc)
    have terminal_sc: "ri_sc G T (RIPPar (RIPPar ?OldPacket Q) A) W"
      by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact left_wf, rule ri_sc.SCSym, fact receive_sc, fact old_sc)
    show ?thesis unfolding ri_rc_b_gate_event_def
      by (rule disjI2, rule exI[where x=Q], rule exI[where x=sc_cert], rule exI[where x=pre_route],
          rule exI[where x=post_cert], rule exI[where x=post_route], rule exI[where x=J], rule exI[where x=U],
          rule exI[where x=L], rule exI[where x=W0], rule exI[where x=n], rule exI[where x=B], rule exI[where x=C],
          rule exI[where x=i], rule exI[where x=j], rule exI[where x=X], rule exI[where x=Y],
          rule conjI, fact body, rule conjI, fact sc, rule conjI, fact moved, rule conjI, fact selected_leaf,
          rule conjI, fact sender, rule conjI, fact recv, rule conjI, fact receive_step,
          rule conjI, fact actual_graph, rule conjI, fact receive_sc, fact terminal_sc)
  qed
qed

text \<open>The same suffix of the original record path contains a real
lock-consuming edge. Old trigger outputs and the supplied continuation
remain in its exact post-presentation.\<close>
theorem ri_rc_b_gate_lock_success:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes initial_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (RIPNIn (t h) b K Body)) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and bf: "b \<notin> dom G" and gm: "G (c h) = Some K"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
    and run: "ri_rc_b_record_path k G T Start rs V"
    and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>pre r post S W Q. rs = pre @ [r] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W r \<and>
    ri_rc_b_gate_event k G T c t h hs P Q b K Body A S W r \<and>
    ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) A) W \<and>
    ri_rc_b_record_path k G T W post V"
proof -
  let ?FullPacket = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?OldPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b K Body"
  let ?Pending = "\<lambda>Z. \<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar ?FullPacket Q) ?Gate) Z"
  let ?Selected = "\<lambda>S W r. \<exists>Q. ri_rc_b_gate_event k G T c t h hs P Q b K Body A S W r"
  have init: "?Pending Start" by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, fact initial_sc)
  have phase_step: "\<And>S W r. ?Pending S \<Longrightarrow> ri_red_cert k G T S W r \<Longrightarrow> ?Pending W \<or> ?Selected S W r"
  proof -
    fix S W r
    assume pending_at: "?Pending S" and edge_at: "ri_red_cert k G T S W r"
    note reflected = ri_rc_b_gate_packet_step[
      where k=k and G=G and T=T and c=c and t=t and h=h and hs=hs and P=P and b=b and K=K and Body=Body and A=A
        and S=S and W=W and r=r, OF pending_at fresh inj dist bf gm graph edge_at]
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
    from pend obtain Q where sc: "ri_sc G T (RIPPar (RIPPar ?FullPacket Q) ?Gate) V" by (elim exE conjE)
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
      and pending_sc: "ri_sc G T (RIPPar (RIPPar ?FullPacket Qpending) ?Gate) S"
      and edge: "ri_red_cert k G T S W r"
      and event: "ri_rc_b_gate_event k G T c t h hs P Q b K Body A S W r"
      and suffix: "ri_rc_b_record_path k G T W post V"
      by (elim exE conjE)
    from event have body: "ri_red_star k G T P Q"
      and terminal_sc: "ri_sc G T (RIPPar (RIPPar ?OldPacket Q) A) W"
      unfolding ri_rc_b_gate_event_def by blast+
    show ?thesis
      by (rule exI[where x=pre], rule exI[where x=r], rule exI[where x=post],
          rule exI[where x=S], rule exI[where x=W], rule exI[where x=Q],
          rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact edge,
          rule conjI, fact event, rule conjI, fact body, rule conjI, fact terminal_sc, fact suffix)
  qed
qed

text \<open>Guard and lock consume in order on a single supplied record
list. This is the common open-environment post-reception component
for both free and bound output. It does not assume a successful
alternative path, nor any Pack condition.\<close>
theorem ri_rc_b_guard_gate_success:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes initial_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P)
      (ri_guard_wrap a (RIPNIn (t h) b K Body))) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and bf: "b \<notin> dom G" and gm: "G (c h) = Some K"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
    and run: "ri_rc_b_record_path k G T Start rs V"
    and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>pre rg middle rl post S W U Z Q R.
    rs = pre @ [rg] @ middle @ [rl] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W rg \<and>
    ri_rc_b_guard_event k G T c t (h # hs) P Q a (RIPNIn (t h) b K Body) S W rg \<and>
    ri_guard_verdict G T a = RITrue \<and> ri_red_star k G T P Q \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (RIPNIn (t h) b K Body)) W \<and>
    ri_rc_b_record_path k G T W middle U \<and> ri_red_cert k G T U Z rl \<and>
    ri_rc_b_gate_event k G T c t h hs Q R b K Body A U Z rl \<and>
    ri_red_star k G T Q R \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) A) Z \<and>
    ri_rc_b_record_path k G T Z post V"
proof -
  from ri_rc_b_guard_lock_success[OF initial_sc fresh run absent] obtain pre rg rest S W Q where
    split_guard: "rs = pre @ [rg] @ rest"
    and prefix_path: "ri_rc_b_record_path k G T Start pre S" and guard_edge: "ri_red_cert k G T S W rg"
    and guard_event: "ri_rc_b_guard_event k G T c t (h # hs) P Q a (RIPNIn (t h) b K Body) S W rg"
    and truth: "ri_guard_verdict G T a = RITrue" and body_pre: "ri_red_star k G T P Q"
    and gate_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (RIPNIn (t h) b K Body)) W"
    and rest_path: "ri_rc_b_record_path k G T W rest V" by (elim exE conjE)
  have qf: "t ` set (h # hs) \<inter> ri_proc_names Q = {}" using ri_red_star_names_subset[OF body_pre] fresh by blast
  from ri_rc_b_gate_lock_success[OF gate_sc qf inj dist bf gm graph rest_path absent] obtain middle rl post U Z R where
    split_gate: "rest = middle @ [rl] @ post" and middle_path: "ri_rc_b_record_path k G T W middle U"
    and lock_edge: "ri_red_cert k G T U Z rl" and lock_event: "ri_rc_b_gate_event k G T c t h hs Q R b K Body A U Z rl"
    and body_more: "ri_red_star k G T Q R"
    and terminal_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) A) Z"
    and suffix: "ri_rc_b_record_path k G T Z post V" by (elim exE conjE)
  have split_all: "rs = pre @ [rg] @ middle @ [rl] @ post" by (simp only: split_guard split_gate append_assoc)
  show ?thesis
    by (rule exI[where x=pre], rule exI[where x=rg], rule exI[where x=middle], rule exI[where x=rl],
        rule exI[where x=post], rule exI[where x=S], rule exI[where x=W], rule exI[where x=U],
        rule exI[where x=Z], rule exI[where x=Q], rule exI[where x=R], rule conjI, fact split_all,
        rule conjI, fact prefix_path, rule conjI, fact guard_edge, rule conjI, fact guard_event,
        rule conjI, fact truth, rule conjI, fact body_pre, rule conjI, fact gate_sc,
        rule conjI, fact middle_path, rule conjI, fact lock_edge, rule conjI, fact lock_event,
        rule conjI, fact body_more, rule conjI, fact terminal_sc, fact suffix)
qed


section \<open>Packet Record\<close>

(* Source theory: RI_RC_B_Packet_Record (v1.1.0). Original body follows. *)

text \<open>Packet erasure at the actual supplied certificate. The local
primitive is the same leaf package, not a certificate recovered from a
new endpoint-only reduction. No packet output is consumed.\<close>
lemma ri_rc_b_packet_record_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) P) S"
    and edge: "ri_red_cert k G T S V r"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
  shows "\<exists>Q s. ri_red_cert k G T P Q s \<and> ri_red_leaf s = ri_red_leaf r \<and>
    ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) V"
proof -
  let ?Packet = "ri_pack_outputs c t hs :: 'd ri_proc"
  from ri_rc_b_record_pre_sc[OF sc edge] obtain d M e N where
    moved: "ri_red_cert k G T (RIPPar ?Packet P) V (RIBRCong d M r e N)" by (elim exE)
  let ?Record = "RIBRCong d M r e N"
  from ri_red_cert_normalize[OF moved] obtain H U L W p a b where
    leaf: "ri_red_leaf ?Record = (H,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by blast
  have origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin ?Record tag i = RIBRight # j"
    by (rule ri_pack_all_slots_right[OF moved leaf fresh])
  from ri_cpar_actual_internal_right[OF moved leaf origins] obtain C Q where
    ctx: "ri_act_wf G T C H U" and pre: "ri_sc G T P (ri_act_plug C L)"
    and qeq: "Q = ri_act_plug C W" and post: "ri_sc G T (RIPPar ?Packet Q) V"
    by (elim exE conjE)
  from ri_red_cert_joint_normalize_fixed_leaf[OF moved leaf] obtain a b where
    prim: "ri_prim_cert k H U L W p" by (elim exE conjE)
  have root: "ri_red_cert k H U L W (RIBRPrim (H,U,L,W,p))"
    by (rule ri_red_cert.RecPrim, fact prim)
  have act: "ri_red_cert k G T (ri_act_plug C L) Q (RIBRAct C (RIBRPrim (H,U,L,W,p)))"
    unfolding qeq by (rule ri_red_cert.RecAct, fact ctx, fact root)
  from ri_rc_b_record_pre_sc[OF pre act] obtain f I g J where
    inner: "ri_red_cert k G T P Q (RIBRCong f I (RIBRAct C (RIBRPrim (H,U,L,W,p))) g J)" by (elim exE)
  let ?Inner = "RIBRCong f I (RIBRAct C (RIBRPrim (H,U,L,W,p))) g J"
  have le: "ri_red_leaf ?Inner = ri_red_leaf r" using leaf by simp
  show ?thesis by (rule exI[where x=Q], rule exI[where x="?Inner"], rule conjI, fact inner, rule conjI, fact le, fact post)
qed

text \<open>All actual suffix edges are retained, one for one, in the
packet-erased body path. This records equality of complete primitive
packages (including local contexts, redex and reduct). It does not
claim equality of source addresses across an arbitrary SC route.\<close>
theorem ri_rc_b_packet_record_path:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pre: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) P) Start"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and run: "ri_rc_b_record_path k G T Start rs V"
  shows "\<exists>Q ss. ri_rc_b_record_path k G T P ss Q \<and>
    map ri_red_leaf ss = map ri_red_leaf rs \<and>
    ri_sc G T (RIPPar (ri_pack_outputs c t hs) Q) V"
  using run
proof (induction rule: ri_rc_b_record_path.induct)
  case PathNil
  show ?case by (rule exI[where x=P], rule exI[where x="[]"], rule conjI,
      rule ri_rc_b_record_path.PathNil, rule conjI, rule refl, fact pre)
next
  case (PathSnoc rs Q V r)
  from PathSnoc.IH obtain A ss where body: "ri_rc_b_record_path k G T P ss A"
    and leaves: "map ri_red_leaf ss = map ri_red_leaf rs"
    and at: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) A) Q" by (elim exE conjE)
  have names: "ri_proc_names A \<subseteq> ri_proc_names P"
    by (rule ri_red_star_names_subset, rule ri_rc_b_record_path_forget, fact body)
  have af: "t ` set hs \<inter> ri_proc_names A = {}" using fresh names by blast
  from ri_rc_b_packet_record_step[OF at PathSnoc.hyps(2) af] obtain B s where
    child: "ri_red_cert k G T A B s" and leaf: "ri_red_leaf s = ri_red_leaf r"
    and terminal: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) B) V" by (elim exE conjE)
  have more: "ri_rc_b_record_path k G T P (ss @ [s]) B"
    by (rule ri_rc_b_record_path.PathSnoc, fact body, fact child)
  have same: "map ri_red_leaf (ss @ [s]) = map ri_red_leaf (rs @ [r])"
    by (simp only: map_append list.map leaves leaf)
  show ?case by (rule exI[where x=B], rule exI[where x="ss @ [s]"], rule conjI, fact more, rule conjI, fact same, fact terminal)
qed

end
