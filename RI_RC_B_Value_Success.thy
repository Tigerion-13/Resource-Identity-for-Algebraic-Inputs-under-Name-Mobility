theory RI_RC_B_Value_Success
  imports RI_RC_B_Value_Observer
begin

text \<open>Phase event for the actual selected body V-Out. The original
edge r occurs under a RecCong wrapper, and the physical provider cut is
in the body Q, not in the trigger packet. The supplied record is not
recovered from an endpoint-only red-star fact.\<close>
definition ri_rc_b_packet_value_event where
  "ri_rc_b_packet_value_event k G T c t hs P Q R a x Body D w A S W r \<longleftrightarrow>
    ri_red_star k G T P Q \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (RIPVIn (RILeaf a) x Body)) S \<and>
    (\<exists>f M g N j rs J U L W0 e E y C B v i q.
      ri_rc_b_selected_leaf k G T (RIPPar (ri_pack_outputs c t hs) Q) a x Body D W (RIBRCong f M r g N) \<and>
      ri_red_leaf r = (J,U,L,W0,RIBPVSync e E y C B rs v) \<and>
      ri_causal_external_indices (RIBRCong f M r g N) rs = [j] \<and>
      ri_record_prefix_origin (RIBRCong f M r g N) RITagVOut (ri_boundary_slot j) = RIBLeft # RIBRight # q \<and>
      ri_record_prefix_origin (RIBRCong f M r g N) RITagVIn [RIBRight] = RIBRight # i \<and>
      ri_boundary_cut G T Q q R \<and> ri_public_output_at Q q a w \<and>
      ri_value_eq T D w (v (rs ! j)) \<and> ri_lts k G T Q (RIAVOut a w) R \<and>
      ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) Body A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) A) W)"

lemma ri_rc_b_packet_value_step:
  fixes G :: "'d::fs ri_nctx"
  assumes pending: "\<exists>Q. ri_red_star k G T P Q \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (RIPVIn (RILeaf a) x Body)) S"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and dim: "ri_input_dim G (RILeaf a) D" and xf: "x \<notin> dom T"
    and pw: "ri_proc_wf G (T(x := Some D)) Body"
    and edge: "ri_red_cert k G T S W r"
  shows "(\<exists>Q. ri_red_star k G T P Q \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (RIPVIn (RILeaf a) x Body)) W) \<or>
    (\<exists>Q R w A. ri_rc_b_packet_value_event k G T c t hs P Q R a x Body D w A S W r)"
proof -
  let ?Packet = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Input = "RIPVIn (RILeaf a) x Body"
  from pending obtain Q where body: "ri_red_star k G T P Q"
    and pre: "ri_sc G T (RIPPar (RIPPar ?Packet Q) ?Input) S" by (elim exE conjE)
  from ri_rc_b_record_pre_sc[OF pre edge] obtain f M g N where
    moved: "ri_red_cert k G T (RIPPar (RIPPar ?Packet Q) ?Input) W (RIBRCong f M r g N)" by (elim exE)
  let ?Record = "RIBRCong f M r g N"
  from ri_rc_b_pending_leaf_step[OF moved dim xf pw] show ?thesis
  proof (elim disjE)
    assume internal: "\<exists>A. ri_red k G T (RIPPar ?Packet Q) A \<and> ri_sc G T (RIPPar A ?Input) W"
    from internal obtain A where ed: "ri_red k G T (RIPPar ?Packet Q) A"
      and sc: "ri_sc G T (RIPPar A ?Input) W" by (elim exE conjE)
    have qf: "t ` set hs \<inter> ri_proc_names Q = {}" using fresh ri_red_star_names_subset[OF body] by blast
    from ri_pack_outputs_red_reflect[OF ed qf] obtain R where child: "ri_red k G T Q R"
      and post: "ri_sc G T (RIPPar ?Packet R) A" by (elim exE conjE)
    have more: "ri_red_star k G T P R" by (rule rtranclp.rtrancl_into_rtrancl[OF body child])
    have iw: "ri_proc_wf G T ?Input" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_source, fact sc)
    have terminal: "ri_sc G T (RIPPar (RIPPar ?Packet R) ?Input) W"
      by (rule ri_sc.SCTrans, rule ri_sc_par_left, fact post, fact iw, fact sc)
    show ?thesis by (rule disjI1, rule exI[where x=R], rule conjI, fact more, fact terminal)
  next
    assume selected: "ri_rc_b_selected_leaf k G T (RIPPar ?Packet Q) a x Body D W ?Record"
    from ri_rc_b_selected_leaf_packet[OF selected] obtain R w A j rs J U L W0 e E y C B v i q where
      leaf: "ri_red_leaf ?Record = (J,U,L,W0,RIBPVSync e E y C B rs v)"
      and one: "ri_causal_external_indices ?Record rs = [j]"
      and send: "ri_record_prefix_origin ?Record RITagVOut (ri_boundary_slot j) = RIBLeft # RIBRight # q"
      and recv: "ri_record_prefix_origin ?Record RITagVIn [RIBRight] = RIBRight # i"
      and cut: "ri_boundary_cut G T Q q R" and pub: "ri_public_output_at Q q a w"
      and cmp: "ri_value_eq T D w (v (rs ! j))" and out: "ri_lts k G T Q (RIAVOut a w) R"
      and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) Body A"
      and terminal: "ri_sc G T (RIPPar (RIPPar ?Packet R) A) W" by (elim exE conjE)
    have original_leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e E y C B rs v)" using leaf by simp
    show ?thesis unfolding ri_rc_b_packet_value_event_def
      by (rule disjI2, rule exI[where x=Q], rule exI[where x=R], rule exI[where x=w], rule exI[where x=A],
          rule conjI, fact body, rule conjI, fact pre,
          rule exI[where x=f], rule exI[where x=M], rule exI[where x=g], rule exI[where x=N],
          rule exI[where x=j], rule exI[where x=rs], rule exI[where x=J], rule exI[where x=U],
          rule exI[where x=L], rule exI[where x=W0], rule exI[where x=e], rule exI[where x=E],
          rule exI[where x=y], rule exI[where x=C], rule exI[where x=B], rule exI[where x=v], rule exI[where x=i], rule exI[where x=q],
          rule conjI, fact selected, rule conjI, fact original_leaf, rule conjI, fact one, rule conjI, fact send,
          rule conjI, fact recv, rule conjI, fact cut, rule conjI, fact pub, rule conjI, fact cmp,
          rule conjI, fact out, rule conjI, fact graph, fact terminal)
  qed
qed

text \<open>Full value test after release of the restoring plan. No
success witness or successful matching path is assumed: absence of the
head lock at the actual end forces the selected reception, true guard
and gate communication in that order. The final suffix is the actual
remaining list and has a body projection with identical primitive leaf
packages. The environment still contains all old chart coordinates.\<close>
theorem ri_rc_b_open_value_success:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G (RILeaf a) D" and xf: "x \<notin> dom T" and bf: "b \<notin> dom G"
    and va: "ri_value_adm T v D" and lock: "G (t h) = Some RINameKind" and gm: "G (c h) = Some RINameKind"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and initial_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P)
        (ri_rc_b_value_observer a x v (t h) b)) Start"
    and run: "ri_rc_b_record_path k G T Start rs V"
    and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>Q R w A S W pre r between rg middle rl post GuardEnd GateStart Z Qg Ql Y ss.
    rs = pre @ [r] @ between @ [rg] @ middle @ [rl] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W r \<and>
    ri_rc_b_packet_value_event k G T c t (h # hs) P Q R a x
      (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn (t h) b RINameKind RIPZero)) D w A S W r \<and>
    A = RIPVGuard (ri_veq_atom w v) (RIPNIn (t h) b RINameKind RIPZero) \<and>
    ri_value_eq T D w v \<and> ri_red_star k G T P Q \<and> ri_lts k G T Q (RIAVOut a v) R \<and>
    (\<exists>GuardStart. ri_rc_b_record_path k G T W between GuardStart \<and>
      ri_red_cert k G T GuardStart GuardEnd rg \<and>
      ri_rc_b_guard_event k G T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v))
        (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg) \<and>
    ri_rc_b_record_path k G T GuardEnd middle GateStart \<and> ri_red_cert k G T GateStart Z rl \<and>
    ri_rc_b_gate_event k G T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart Z rl \<and>
    ri_red_star k G T R Qg \<and> ri_red_star k G T Qg Ql \<and>
    ri_rc_b_record_path k G T Z post V \<and> ri_rc_b_record_path k G T Ql ss Y \<and>
    map ri_red_leaf ss = map ri_red_leaf post \<and>
    ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V"
proof -
  let ?Packet = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?OldPacket = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) b RINameKind (RIPZero :: 'd ri_proc)"
  let ?Body = "RIPVGuard (ri_veq_atom (RI_X x) v) ?Gate"
  let ?Input = "RIPVIn (RILeaf a) x ?Body"
  let ?Pending = "\<lambda>Z. \<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar ?Packet Q) ?Input) Z"
  let ?Selected = "\<lambda>S W r. \<exists>Q R w A. ri_rc_b_packet_value_event k G T c t (h # hs) P Q R a x ?Body D w A S W r"
  have body_wf: "ri_proc_wf G (T(x := Some D)) ?Body"
    by (rule ri_proc_subst_source, rule ri_rc_b_value_guard_graph[OF fg ft xf bf lock va va])
  have init_sc: "ri_sc G T (RIPPar (RIPPar ?Packet P) ?Input) Start"
    by (fact initial_sc[unfolded ri_rc_b_value_observer_def])
  have init: "?Pending Start" by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, fact init_sc)
  have phase_step: "\<And>S W r. ?Pending S \<Longrightarrow> ri_red_cert k G T S W r \<Longrightarrow> ?Pending W \<or> ?Selected S W r"
  proof -
    fix S W r
    assume pending_at: "?Pending S" and edge_at: "ri_red_cert k G T S W r"
    note reflected = ri_rc_b_packet_value_step[
      where k=k and G=G and T=T and c=c and t=t and hs="h # hs" and P=P and a=a and x=x and Body="?Body" and D=D
        and S=S and W=W and r=r, OF pending_at fresh dim xf body_wf edge_at]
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
  from classified_path
  have selected_path: "\<exists>pre r rest S W. rs = pre @ [r] @ rest \<and>
      ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W r \<and>
      ?Selected S W r \<and> ri_rc_b_record_path k G T W rest V"
  proof (elim disjE)
    assume pending: "?Pending V"
    from pending obtain Q where sc: "ri_sc G T (RIPPar (RIPPar ?Packet Q) ?Input) V" by (elim exE conjE)
    have hit: "ri_barb G T V (t h)" by (rule ri_rc_b_pending_lock_barb[OF sc])
    have impossible: False by (rule notE[OF absent hit])
    show ?thesis by (rule FalseE[OF impossible])
  next
    assume selected: "\<exists>pre r rest S W. rs = pre @ [r] @ rest \<and>
      ri_rc_b_record_path k G T Start pre S \<and> ?Pending S \<and> ri_red_cert k G T S W r \<and>
      ?Selected S W r \<and> ri_rc_b_record_path k G T W rest V"
    then show ?thesis by blast
  qed
  from selected_path obtain pre r rest S W Q R w A where split_receive: "rs = pre @ [r] @ rest"
    and pre_path: "ri_rc_b_record_path k G T Start pre S" and recv_edge: "ri_red_cert k G T S W r"
    and event: "ri_rc_b_packet_value_event k G T c t (h # hs) P Q R a x ?Body D w A S W r"
    and suffix: "ri_rc_b_record_path k G T W rest V" by (elim exE conjE)
  from event obtain q where before: "ri_red_star k G T P Q" and cut: "ri_boundary_cut G T Q q R"
    and pub: "ri_public_output_at Q q a w" and wa: "ri_value_adm T w D"
    and out: "ri_lts k G T Q (RIAVOut a w) R"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) ?Body A"
    and post: "ri_sc G T (RIPPar (RIPPar ?Packet R) A) W"
    unfolding ri_rc_b_packet_value_event_def ri_value_eq_def by blast
  have intended: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) ?Body
      (RIPVGuard (ri_veq_atom w v) ?Gate)"
    by (rule ri_rc_b_value_guard_graph[OF fg ft xf bf lock va wa])
  have received: "A = RIPVGuard (ri_veq_atom w v) ?Gate" by (rule ri_proc_subst_unique[OF graph intended])
  let ?Guard = "RIGValue (ri_veq_atom w v)"
  have guard_sc: "ri_sc G T (RIPPar (RIPPar ?Packet R) (ri_guard_wrap ?Guard ?Gate)) W"
    unfolding ri_guard_wrap.simps by (fact post[unfolded received])
  have expose: "ri_sc G T Q (RIPPar (RIPVOut a w) R)" by (rule ri_cpar_public_cut_exposure[OF cut pub])
  have rn: "ri_proc_names R \<subseteq> ri_proc_names Q" using ri_sc_names[OF expose] unfolding ri_names_par by blast
  have qn: "ri_proc_names Q \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset[OF before])
  have rf: "t ` set (h # hs) \<inter> ri_proc_names R = {}" using rn qn fresh by blast
  have zg: "ri_proc_subst (G(b := Some RINameKind)) T G T (id(b := c h)) RI_X RIPZero RIPZero"
    by (rule ri_rc_b_zero_gate_graph[OF fg ft bf gm])
  from ri_rc_b_guard_gate_success[where P=R and c=c and t=t and h=h and hs=hs and b=b and K=RINameKind and Body=RIPZero and A=RIPZero,
    OF guard_sc rf inj dist bf gm zg suffix absent] obtain between rg middle rl post_records GuardStart GuardEnd GateStart Z Qg Ql where
    split_guard: "rest = between @ [rg] @ middle @ [rl] @ post_records"
    and trace_guard: "ri_rc_b_record_path k G T W between GuardStart" and guard_edge: "ri_red_cert k G T GuardStart GuardEnd rg"
    and guard_event: "ri_rc_b_guard_event k G T c t (h # hs) R Qg ?Guard ?Gate GuardStart GuardEnd rg"
    and truth: "ri_guard_verdict G T ?Guard = RITrue" and body_guard: "ri_red_star k G T R Qg"
    and gate_path: "ri_rc_b_record_path k G T GuardEnd middle GateStart" and gate_edge: "ri_red_cert k G T GateStart Z rl"
    and gate_event: "ri_rc_b_gate_event k G T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart Z rl"
    and body_gate: "ri_red_star k G T Qg Ql" and terminal: "ri_sc G T (RIPPar (RIPPar ?OldPacket Ql) RIPZero) Z"
    and post_path: "ri_rc_b_record_path k G T Z post_records V" by (elim exE conjE)
  have verdict: "ri_vverdict T (ri_veq_atom w v) = RITrue" by (fact truth[unfolded ri_guard_verdict.simps])
  have equal: "ri_value_eq T D w v" by (rule ri_rc_b_value_guard_exact[OF ft va wa, THEN iffD1], fact verdict)
  have reversed: "ri_value_eq T D v w" using equal unfolding ri_value_eq_def by (blast intro: ri_poly_eq_sym)
  have decl: "G a = Some (RIValueKind D)" using dim by (cases rule: ri_input_dim.cases) auto
  have visible: "ri_lts k G T Q (RIAVOut a v) R" by (rule ri_causal_value_cut_output[OF cut pub decl reversed])
  have packet_wf: "ri_proc_wf G T (RIPPar ?OldPacket Ql)"
    by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_source, fact terminal)
  have clean: "ri_sc G T (RIPPar ?OldPacket Ql) Z"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_sc_par_unit, fact packet_wf, fact terminal)
  have qg: "ri_proc_names Qg \<subseteq> ri_proc_names R" by (rule ri_red_star_names_subset[OF body_guard])
  have ql: "ri_proc_names Ql \<subseteq> ri_proc_names Qg" by (rule ri_red_star_names_subset[OF body_gate])
  have tail_fresh: "t ` set hs \<inter> ri_proc_names Ql = {}" using qg ql rf by auto
  from ri_rc_b_packet_record_path[OF clean tail_fresh post_path] obtain Y ss where
    body_suffix: "ri_rc_b_record_path k G T Ql ss Y" and same: "map ri_red_leaf ss = map ri_red_leaf post_records"
    and packed: "ri_sc G T (RIPPar ?OldPacket Y) V" by (elim exE conjE)
  have body_final: "ri_red_star k G T R Y"
    by (rule rtranclp_trans, fact body_guard, rule rtranclp_trans, fact body_gate, rule ri_rc_b_record_path_forget, fact body_suffix)
  have split_all: "rs = pre @ [r] @ between @ [rg] @ middle @ [rl] @ post_records"
    by (simp only: split_receive split_guard append_assoc)
  show ?thesis
    by (rule exI[where x=Q], rule exI[where x=R], rule exI[where x=w], rule exI[where x=A], rule exI[where x=S], rule exI[where x=W],
        rule exI[where x=pre], rule exI[where x=r], rule exI[where x=between], rule exI[where x=rg], rule exI[where x=middle], rule exI[where x=rl],
        rule exI[where x=post_records], rule exI[where x=GuardEnd], rule exI[where x=GateStart], rule exI[where x=Z],
        rule exI[where x=Qg], rule exI[where x=Ql], rule exI[where x=Y], rule exI[where x=ss],
        rule conjI, fact split_all, rule conjI, fact pre_path, rule conjI, fact recv_edge, rule conjI, fact event,
        rule conjI, fact received, rule conjI, fact equal, rule conjI, fact before, rule conjI, fact visible,
        rule conjI, rule exI[where x=GuardStart], rule conjI, fact trace_guard, rule conjI, fact guard_edge, fact guard_event,
        rule conjI, fact gate_path, rule conjI, fact gate_edge, rule conjI, fact gate_event,
        rule conjI, fact body_guard, rule conjI, fact body_gate, rule conjI, fact post_path,
        rule conjI, fact body_suffix, rule conjI, fact same, rule conjI, fact body_final, fact packed)
qed

end
