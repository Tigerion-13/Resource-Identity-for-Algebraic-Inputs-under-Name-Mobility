theory RI_RC_B_Name_Packet
  imports RI_RC_B_Name_Observer
begin

lemma ri_rc_b_packet_exposed_subject:
  fixes G :: "'d::fs ri_nctx"
  assumes sc: "ri_sc G T (ri_pack_outputs c t hs) P"
    and pos: "i \<in> ri_all_positions P" and port: "ri_nport_public P i False a"
  shows "a \<in> t ` set hs"
proof -
  from ri_sc_route_exists[OF sc] obtain f M where route: "ri_sc_route G T (ri_pack_outputs c t hs) P f M" by (elim exE)
  from ri_all_sc_route_lift[OF route] obtain N where all_at: "ri_all_sc_route G T (ri_pack_outputs c t hs) P f N" by (elim exE)
  note range_at = ri_route_bij_parts(2)[OF ri_all_sc_route_bij[OF all_at]]
  have ran: "i \<in> Range N" unfolding range_at by (fact pos)
  from ran obtain j where at: "(j,i) \<in> N" by (elim RangeE)
  have old: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) j False a"
    by (rule ri_sc_nport_public[OF all_at at, THEN iffD2], fact port)
  show ?thesis by (rule ri_pack_outputs_subject, fact old)
qed

lemma ri_rc_b_packet_bout_subject:
  fixes G :: "'d::fs ri_nctx"
  assumes out: "ri_lts k G T (ri_pack_outputs c t hs) (RIABOut a m K) R"
  shows "a \<in> t ` set hs"
proof -
  let ?P = "RIPNew m K (RIPPar (RIPNOut a m) R)"
  have sc: "ri_sc G T (ri_pack_outputs c t hs) ?P" by (rule ri_lts_bout_exposure, fact out)
  note lab = ri_lts_label[OF out, unfolded ri_action_wf.simps]
  have ne: "a \<noteq> m" using lab by auto
  have port: "ri_nport_public ?P [RIBBody,RIBLeft] False a"
    by (rule ri_nport_public.RPNew, rule ri_nport_public.RPLeft, simp, fact ne)
  have at: "[RIBBody,RIBLeft] \<in> ri_all_positions ?P"
    by (simp add: ri_all_positions_new ri_all_positions_par ri_path_prefix_def)
  show ?thesis by (rule ri_rc_b_packet_exposed_subject[OF sc at port])
qed

text \<open>Reflect the actual name crossing after acquisition. The full
selected mixed residual is used in both branches. In the public branch
its cut is transported at the actual source address. In the private
branch the original private raw residual is split by the existing
bound-exposure colour theorem; no new mixed communication is chosen.
\<close>
lemma ri_rc_b_selected_name_packet:
  fixes G :: "'d::fs ri_nctx"
  assumes chosen: "ri_rc_b_selected_name k G T (RIPPar (ri_pack_outputs c t hs) P) a x K Body V r"
    and af: "a \<notin> t ` set hs"
  shows "\<exists>J U L W m n A B q j R X Y.
    ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
    ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # RIBRight # q \<and>
    ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j \<and>
    ri_lts k G T (RIPNIn a x K Body) (RIANIn a n K) X \<and>
    ((G m = Some K \<and> ri_all_cut G T P q R \<and> ri_lts k G T P (RIANOut a m) R \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) Y) V) \<or>
     (m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path r) \<and>
      n \<noteq> m \<and> ri_lts k G T P (RIABOut a m K) R \<and>
      ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
      ri_sc G T (RIPNew m K (RIPPar (RIPPar (ri_pack_outputs c t hs) R) Y)) V))"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?I = "RIPNIn a x K Body"
  from chosen obtain J U L W m n A B i j S X Y where
    edge: "ri_red_cert k G T (RIPPar (RIPPar ?F P) ?I) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and input: "ri_lts k G T ?I (RIANIn a n K) X"
    and kind_cases: "(G m = Some K \<and> ri_all_cut G T (RIPPar ?F P) i S \<and> ri_lts k G T (RIPPar ?F P) (RIANOut a m) S \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and> ri_sc G T (RIPPar S Y) V) \<or>
      (m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path r) \<and> n \<noteq> m \<and>
       ri_lts k G T (RIPPar ?F P) (RIABOut a m K) S \<and>
       ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
       ri_sc G T (RIPNew m K (RIPPar S Y)) V)"
    unfolding ri_rc_b_selected_name_def by (elim exE conjE)
  from ri_cpar_ncom_boundary[OF edge leaf send recv] obtain c0 q0 M where
    sub: "ri_nport_public (RIPPar ?F P) i False a"
    and payload: "if m \<in> ri_boundary_binders (ri_red_path r) then m \<notin> dom G \<and> J m = Some K
      else G m = Some K \<and> ri_nport_public (RIPPar ?F P) i True m \<and>
        \<not> ri_leaf_shared (ri_act_plug (ri_red_path r) L) (ri_active_address (ri_red_path r) @ [RIBLeft]) (ri_active_address (ri_red_path r) @ [RIBLeft])"
    by (elim exE conjE)
  from ri_nport_par_cases[OF sub] have right_at: "\<exists>q. i = RIBRight # q \<and> ri_nport_public P q False a"
  proof (elim disjE)
    assume old: "\<exists>q. i = RIBLeft # q \<and> ri_nport_public ?F q False a"
    from old obtain q where port: "ri_nport_public ?F q False a" by (elim exE conjE)
    have hit: "a \<in> t ` set hs" by (rule ri_pack_outputs_subject, fact port)
    show ?thesis by (rule FalseE, rule notE[OF af hit])
  next
    assume branch: "\<exists>q. i = RIBRight # q \<and> ri_nport_public P q False a"
    show ?thesis by (fact branch)
  qed
  from right_at obtain q where ie: "i = RIBRight # q" and subject: "ri_nport_public P q False a" by (elim exE conjE)
  have origin: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # RIBRight # q" by (fact send[unfolded ie])
  note whole = ri_completion_wf_par_components[OF ri_red_source[OF ri_red_cert_forget[OF edge]]]
  note parts = ri_completion_wf_par_components[OF whole[THEN conjunct1]]
  have fw: "ri_proc_wf G T ?F" by (fact parts[THEN conjunct1])
  have pw: "ri_proc_wf G T P" by (fact parts[THEN conjunct2])
  from kind_cases show ?thesis
  proof (elim disjE)
    assume public_branch: "G m = Some K \<and> ri_all_cut G T (RIPPar ?F P) i S \<and> ri_lts k G T (RIPPar ?F P) (RIANOut a m) S \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and> ri_sc G T (RIPPar S Y) V"
    from public_branch have gm: "G m = Some K" and cut: "ri_all_cut G T (RIPPar ?F P) i S"
      and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y"
      and terminal_sc: "ri_sc G T (RIPPar S Y) V" by blast+
    have pay: "ri_nport_public P q True m" using payload gm unfolding ie by (auto split: if_splits)
    have slot: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
    have pos0: "RIBLeft # RIBRight # q \<in> ri_prefix_positions RITagNOut (RIPPar (RIPPar ?F P) ?I)"
      by (fact ri_record_prefix_slot_pair(3)[OF edge leaf slot, unfolded origin])
    have pos: "q \<in> ri_prefix_positions RITagNOut P"
      using pos0 unfolding ri_prefix_positions_par ri_path_prefix_def by auto
    from ri_causal_selected_nout_cut[OF pw pos subject pay] obtain R where body_cut: "ri_all_cut G T P q R"
      and expose: "ri_sc G T P (RIPPar (RIPNOut a m) R)" by (elim exE conjE)
    have joined: "ri_all_cut G T (RIPPar ?F P) i (RIPPar ?F R)" unfolding ie by (rule ri_all_cut_right, fact body_cut, fact fw)
    have se: "S = RIPPar ?F R" by (rule ri_all_cut_unique[OF cut joined])
    have out: "ri_lts k G T P (RIANOut a m) R" by (rule ri_nout_exposure_lts, fact expose)
    show ?thesis by (rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W], rule exI[where x=m], rule exI[where x=n], rule exI[where x=A], rule exI[where x=B], rule exI[where x=q], rule exI[where x=j], rule exI[where x=R], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact leaf, rule conjI, fact origin, rule conjI, fact recv, rule conjI, fact input, rule disjI1,
        rule conjI, fact gm, rule conjI, fact body_cut, rule conjI, fact out, rule conjI, fact graph, fact terminal_sc[unfolded se])
  next
    assume private_branch: "m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path r) \<and> n \<noteq> m \<and>
       ri_lts k G T (RIPPar ?F P) (RIABOut a m K) S \<and>
       ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
       ri_sc G T (RIPNew m K (RIPPar S Y)) V"
    from private_branch have mf: "m \<notin> dom G" and jm: "J m = Some K"
      and own: "m \<in> ri_boundary_binders (ri_red_path r)" and nm: "n \<noteq> m"
      and out: "ri_lts k G T (RIPPar ?F P) (RIABOut a m K) S"
      and graph: "ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y"
      and terminal_sc: "ri_sc G T (RIPNew m K (RIPPar S Y)) V" by blast+
    from ri_causal_bout_split[OF out] have split: "\<exists>R. ri_lts k G T P (RIABOut a m K) R \<and> ri_sc (G(m := Some K)) T (RIPPar ?F R) S"
    proof (elim disjE)
      assume wrong: "\<exists>R. ri_lts k G T ?F (RIABOut a m K) R \<and> ri_sc (G(m := Some K)) T (RIPPar R P) S"
      from wrong obtain R where bad: "ri_lts k G T ?F (RIABOut a m K) R" by (elim exE conjE)
      have hit: "a \<in> t ` set hs" by (rule ri_rc_b_packet_bout_subject[OF bad])
      show ?thesis by (rule FalseE, rule notE[OF af hit])
    next
      assume right_branch: "\<exists>R. ri_lts k G T P (RIABOut a m K) R \<and> ri_sc (G(m := Some K)) T (RIPPar ?F R) S"
      show ?thesis by (fact right_branch)
    qed
    from split obtain R where visible: "ri_lts k G T P (RIABOut a m K) R"
      and residual_sc: "ri_sc (G(m := Some K)) T (RIPPar ?F R) S" by (elim exE conjE)
    note fin = ri_proc_wf_finite[OF pw]
    have yw: "ri_proc_wf (G(m := Some K)) T Y" by (rule ri_proc_subst_target, fact graph)
    have final_sc: "ri_sc G T (RIPNew m K (RIPPar (RIPPar ?F R) Y)) V"
      by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf,
          rule ri_sc_par_left, fact residual_sc, fact yw, fact terminal_sc)
    show ?thesis by (rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W], rule exI[where x=m], rule exI[where x=n], rule exI[where x=A], rule exI[where x=B], rule exI[where x=q], rule exI[where x=j], rule exI[where x=R], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact leaf, rule conjI, fact origin, rule conjI, fact recv, rule conjI, fact input, rule disjI2,
        rule conjI, fact mf, rule conjI, fact jm, rule conjI, fact own, rule conjI, fact nm, rule conjI, fact visible, rule conjI, fact graph, fact final_sc)
  qed
qed

text \<open>Pending packet and name receiver; the original record is wrapped
with the supplied pre-SC. Internal steps cannot consume the packet.
\<close>
lemma ri_rc_b_packet_name_step:
  fixes G :: "'d::fs ri_nctx"
  assumes pending: "\<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (RIPNIn a x K Body)) S"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and edge: "ri_red_cert k G T S W r"
  shows "(\<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (RIPNIn a x K Body)) W) \<or>
    (\<exists>Q f M g N. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) (RIPNIn a x K Body)) S \<and>
      ri_rc_b_selected_name k G T (RIPPar (ri_pack_outputs c t hs) Q) a x K Body W (RIBRCong f M r g N))"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?I = "RIPNIn a x K Body"
  from pending obtain Q where body: "ri_red_star k G T P Q" and pre: "ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S" by (elim exE conjE)
  from ri_rc_b_record_pre_sc[OF pre edge] obtain f M g N where moved: "ri_red_cert k G T (RIPPar (RIPPar ?F Q) ?I) W (RIBRCong f M r g N)" by (elim exE)
  from ri_rc_b_pending_name_step[OF moved] show ?thesis
  proof (elim disjE)
    assume internal: "\<exists>A. ri_red k G T (RIPPar ?F Q) A \<and> ri_sc G T (RIPPar A ?I) W"
    from internal obtain A where step_at: "ri_red k G T (RIPPar ?F Q) A" and sc: "ri_sc G T (RIPPar A ?I) W" by (elim exE conjE)
    have qfresh: "t ` set hs \<inter> ri_proc_names Q = {}" using fresh ri_red_star_names_subset[OF body] by blast
    from ri_pack_outputs_red_reflect[OF step_at qfresh] obtain R where body_step: "ri_red k G T Q R" and packed: "ri_sc G T (RIPPar ?F R) A" by (elim exE conjE)
    have iw: "ri_proc_wf G T ?I" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_source, fact sc)
    have endpoint: "ri_sc G T (RIPPar (RIPPar ?F R) ?I) W" by (rule ri_sc.SCTrans, rule ri_sc_par_left, fact packed, fact iw, fact sc)
    have more: "ri_red_star k G T P R" by (rule rtranclp.rtrancl_into_rtrancl[OF body body_step])
    show ?thesis by (rule disjI1, rule exI[where x=R], rule conjI, fact more, fact endpoint)
  next
    assume selected: "ri_rc_b_selected_name k G T (RIPPar ?F Q) a x K Body W (RIBRCong f M r g N)"
    show ?thesis by (rule disjI2, rule exI[where x=Q], rule exI[where x=f], rule exI[where x=M], rule exI[where x=g], rule exI[where x=N], rule conjI, fact body, rule conjI, fact pre, fact selected)
  qed
qed

lemma ri_rc_b_first_packet_name:
  fixes G :: "'d::fs ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (RIPNIn a x K Body)) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>pre r post S W Q f M g N. rs = pre @ [r] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W r \<and> ri_rc_b_record_path k G T W post V \<and>
    ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) (RIPNIn a x K Body)) S \<and>
    ri_rc_b_selected_name k G T (RIPPar (ri_pack_outputs c t (h # hs)) Q) a x K Body W (RIBRCong f M r g N)"
proof -
  let ?F = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?I = "RIPNIn a x K Body"
  let ?Pending = "\<lambda>S. \<exists>Q. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S"
  let ?Selected = "\<lambda>S W r. \<exists>Q f M g N. ri_red_star k G T P Q \<and> ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S \<and> ri_rc_b_selected_name k G T (RIPPar ?F Q) a x K Body W (RIBRCong f M r g N)"
  have init: "?Pending Start" by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, fact initial)
  have phase_step: "\<And>S W r. ?Pending S \<Longrightarrow> ri_red_cert k G T S W r \<Longrightarrow> ?Pending W \<or> ?Selected S W r"
  proof -
    fix S W r assume pend: "?Pending S" and ed: "ri_red_cert k G T S W r"
    show "?Pending W \<or> ?Selected S W r"
      by (rule ri_rc_b_packet_name_step[where G=G and T=T and k=k and c=c and t=t and hs="h # hs" and P=P and a=a and x=x and K=K and Body=Body and S=S and W=W and r=r], fact pend, fact fresh, fact ed)
  qed
  have classified: "?Pending V \<or> (\<exists>pre r post S W. rs = pre @ [r] @ post \<and> ri_rc_b_record_path k G T Start pre S \<and> ?Pending S \<and> ri_red_cert k G T S W r \<and> ?Selected S W r \<and> ri_rc_b_record_path k G T W post V)"
    by (rule ri_rc_b_record_first_event[where I="?Pending" and D="?Selected" and P=Start and rs=rs and V=V], fact init, fact phase_step, fact run)
  from classified show ?thesis
  proof (elim disjE)
    assume pend: "?Pending V"
    from pend obtain Q where sc: "ri_sc G T (RIPPar (RIPPar ?F Q) ?I) V" by (elim exE conjE)
    have hit: "ri_barb G T V (t h)" by (rule ri_rc_b_pending_lock_barb[OF sc])
    show ?thesis by (rule FalseE, rule notE[OF absent hit])
  next
    assume success: "\<exists>pre r post S W. rs = pre @ [r] @ post \<and> ri_rc_b_record_path k G T Start pre S \<and> ?Pending S \<and> ri_red_cert k G T S W r \<and> ?Selected S W r \<and> ri_rc_b_record_path k G T W post V"
    from success obtain pre r post S W Qpending Q f M g N where split_at: "rs = pre @ [r] @ post"
      and prefix_path: "ri_rc_b_record_path k G T Start pre S" and ed: "ri_red_cert k G T S W r" and suffix: "ri_rc_b_record_path k G T W post V"
      and unused_pre: "ri_red_star k G T P Qpending" and unused_sc: "ri_sc G T (RIPPar (RIPPar ?F Qpending) ?I) S"
      and body: "ri_red_star k G T P Q" and sc: "ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S"
      and selected: "ri_rc_b_selected_name k G T (RIPPar ?F Q) a x K Body W (RIBRCong f M r g N)" by (elim exE conjE)
    show ?thesis by (rule exI[where x=pre], rule exI[where x=r], rule exI[where x=post], rule exI[where x=S], rule exI[where x=W], rule exI[where x=Q], rule exI[where x=f], rule exI[where x=M], rule exI[where x=g], rule exI[where x=N], rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact ed, rule conjI, fact suffix, rule conjI, fact body, rule conjI, fact sc, fact selected)
  qed
qed

end
