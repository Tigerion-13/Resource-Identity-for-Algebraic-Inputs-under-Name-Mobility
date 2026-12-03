theory RI_RC_B_Selected_Name
  imports RI_RC_B_Output_Guards RI_Causal_Private_NCom
begin

text \<open>Preserve the selected primitive leaf when changing the SC
  presentation of an actual mixed reduction. The certificate is wrapped,
  never reconstructed from the two endpoints of the reduction.\<close>
lemma ri_rc_b_record_pre_sc:
  fixes G :: "'d::fs ri_nctx"
  assumes pre: "ri_sc G T A P" and edge: "ri_red_cert k G T P Q r"
  shows "\<exists>c M d N. ri_red_cert k G T A Q (RIBRCong c M r d N)"
proof -
  from ri_sc_route_exists[OF pre] obtain c M where left_route: "ri_sc_route G T A P c M"
    by (elim exE)
  have qw: "ri_proc_wf G T Q" by (rule ri_red_subject, rule ri_red_cert_forget, fact edge)
  have sc: "ri_sc G T Q Q" by (rule ri_sc.SCRef, fact qw)
  from ri_sc_route_exists[OF sc] obtain d N where right_route: "ri_sc_route G T Q Q d N"
    by (elim exE)
  have cert: "ri_red_cert k G T A Q (RIBRCong c M r d N)"
    by (rule ri_red_cert.RecCong, fact left_route, fact edge, fact right_route)
  show ?thesis by (intro exI, fact cert)
qed

text \<open>When all slots of the actual primitive originate in the left
  body, the right spectator is retained. This is a raw operational
  reflection, not the Causal Closure NWSS matching theorem.\<close>
lemma ri_rc_b_internal_left:
  assumes edge: "ri_red_cert k G T (RIPPar P F) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
  shows "\<exists>A. ri_red k G T P A \<and> ri_sc G T (RIPPar A F) V"
proof -
  from ri_cpar_swap_record[OF edge leaf] obtain s where swapped: "ri_red_cert k G T (RIPPar F P) V s"
    and same: "ri_red_leaf s = ri_red_leaf r"
    and sides: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin s t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin s t i = RIBLeft # j)"
    by (elim exE conjE)
  have lf: "ri_red_leaf s = (J,U,L,W,p)" by (rule trans, fact same, fact leaf)
  have right_origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin s tag i = RIBRight # j"
    using origins sides by blast
  from ri_cpar_actual_internal_right[OF swapped lf right_origins] obtain C A where
    body: "ri_red k G T P A" and post: "ri_sc G T (RIPPar F A) V" by (elim exE conjE)
  note parts = ri_completion_wf_par_components[OF ri_sc_source[OF post]]
  have comm: "ri_sc G T (RIPPar A F) (RIPPar F A)"
    by (rule ri_sc_par_comm_wf, fact parts[THEN conjunct2], fact parts[THEN conjunct1])
  have final_sc: "ri_sc G T (RIPPar A F) V" by (rule ri_sc.SCTrans, fact comm, fact post)
  show ?thesis by (rule exI[where x=A], rule conjI, fact body, fact final_sc)
qed

text \<open>A selected name communication with the observer on the right.
  Keep the original N-Com leaf, its two origins, and the actual receive
  graph together with the sender action and the exact mixed target.
  In the private case the selected owner belongs to this certificate's
  current active path. No owner is chosen by comparing printed names
  in distinct processes.\<close>
definition ri_rc_b_selected_name where
  "ri_rc_b_selected_name k G T P a b K Body V r \<longleftrightarrow>
    (\<exists>J U L W m n A B i j S X Y.
      ri_red_cert k G T (RIPPar P (RIPNIn a b K Body)) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j \<and>
      ri_lts k G T (RIPNIn a b K Body) (RIANIn a n K) X \<and>
      ((G m = Some K \<and>
        ri_all_cut G T P i S \<and> ri_lts k G T P (RIANOut a m) S \<and>
        ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and>
        ri_sc G T (RIPPar S Y) V) \<or>
       (m \<notin> dom G \<and> J m = Some K \<and>
        m \<in> ri_boundary_binders (ri_red_path r) \<and> n \<noteq> m \<and>
        ri_lts k G T P (RIABOut a m K) S \<and>
        ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
        ri_sc G T (RIPNew m K (RIPPar S Y)) V)))"

lemma ri_rc_b_selected_name_intro:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_red_cert k G T (RIPPar P (RIPNIn a b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom u m n D A B)"
    and send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
  shows "ri_rc_b_selected_name k G T P a b K Body V r"
proof (cases "m \<in> dom G")
  case True
  from ri_cpar_public_ncom_input[OF edge leaf send recv True] obtain S X Y where
    gm: "G m = Some D" and cut: "ri_all_cut G T P i S"
    and exposed: "ri_sc G T P (RIPPar (RIPNOut u m) S)"
    and receive_step: "ri_lts k G T (RIPNIn a b K Body) (RIANIn u n D) X"
    and graph: "ri_proc_subst (G(n := Some D)) T G T (id(n := m)) RI_X X Y"
    and post: "ri_sc G T (RIPPar S Y) V" by (elim exE conjE)
  have out: "ri_lts k G T P (RIANOut u m) S" by (rule ri_nout_exposure_lts, fact exposed)
  have ue: "u = a" and dk: "D = K" using ri_isolated_nin_label_exact[OF receive_step] by blast+
  have picked: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded ue dk])
  have receive_at: "ri_lts k G T (RIPNIn a b K Body) (RIANIn a n K) X" by (fact receive_step[unfolded ue dk])
  have out_at: "ri_lts k G T P (RIANOut a m) S" by (fact out[unfolded ue])
  show ?thesis unfolding ri_rc_b_selected_name_def
    by (rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W],
        rule exI[where x=m], rule exI[where x=n], rule exI[where x=A], rule exI[where x=B],
        rule exI[where x=i], rule exI[where x=j], rule exI[where x=S], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact edge, rule conjI, fact picked, rule conjI, fact send, rule conjI, fact recv,
        rule conjI, fact receive_at, rule disjI1, rule conjI, fact gm[unfolded dk], rule conjI, fact cut,
        rule conjI, fact out_at, rule conjI, fact graph[unfolded dk], fact post)
next
  case False
  from ri_cpar_private_ncom_raw[OF edge leaf send recv False] obtain S X Y where
    ne: "n \<noteq> m" and out: "ri_lts k G T P (RIABOut u m D) S"
    and receive_step: "ri_lts k G T (RIPNIn a b K Body) (RIANIn u n D) X"
    and graph: "ri_proc_subst (G(n := Some D)) T (G(m := Some D)) T (id(n := m)) RI_X X Y"
    and post: "ri_sc G T (RIPNew m D (RIPPar S Y)) V" by (elim exE conjE)
  have owner: "J m = Some D \<and> m \<in> ri_boundary_binders (ri_red_path r)"
    using ri_cpar_private_ncom_factor[OF edge leaf send recv False] by blast
  have ue: "u = a" and dk: "D = K" using ri_isolated_nin_label_exact[OF receive_step] by blast+
  have picked: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded ue dk])
  have receive_at: "ri_lts k G T (RIPNIn a b K Body) (RIANIn a n K) X" by (fact receive_step[unfolded ue dk])
  have out_at: "ri_lts k G T P (RIABOut a m K) S" by (fact out[unfolded ue dk])
  show ?thesis unfolding ri_rc_b_selected_name_def
    by (rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W],
        rule exI[where x=m], rule exI[where x=n], rule exI[where x=A], rule exI[where x=B],
        rule exI[where x=i], rule exI[where x=j], rule exI[where x=S], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact edge, rule conjI, fact picked, rule conjI, fact send, rule conjI, fact recv,
        rule conjI, fact receive_at, rule disjI2, rule conjI, fact False, rule conjI, fact owner[THEN conjunct1, unfolded dk],
        rule conjI, fact owner[THEN conjunct2], rule conjI, fact ne, rule conjI, fact out_at,
        rule conjI, fact graph[unfolded dk], fact post[unfolded dk])
qed

lemma ri_rc_b_pending_name_step:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_red_cert k G T (RIPPar P (RIPNIn a b K Body)) V r"
  shows "(\<exists>A. ri_red k G T P A \<and> ri_sc G T (RIPPar A (RIPNIn a b K Body)) V) \<or>
    ri_rc_b_selected_name k G T P a b K Body V r"
proof -
  from ri_red_cert_normalize[OF edge] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by blast
  from ri_pack_pending_record_cases[OF edge leaf] show ?thesis
  proof (elim disjE)
    assume origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
    show ?thesis by (rule disjI1, rule ri_rc_b_internal_left, fact edge, fact leaf, fact origins)
  next
    assume crossing: "\<exists>u m n D A B i j. p = RIBPNCom u m n D A B \<and>
      ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    from crossing obtain u m n D A B i j where pe: "p = RIBPNCom u m n D A B"
      and send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
      and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j" by (elim exE conjE)
    show ?thesis by (rule disjI2, rule ri_rc_b_selected_name_intro, fact edge, fact leaf[unfolded pe], fact send, fact recv)
  qed
qed

end
