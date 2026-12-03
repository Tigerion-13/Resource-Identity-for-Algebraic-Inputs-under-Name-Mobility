theory RI_RC_B_Gate_Phase
  imports RI_RC_B_Guard_Lock
begin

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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
