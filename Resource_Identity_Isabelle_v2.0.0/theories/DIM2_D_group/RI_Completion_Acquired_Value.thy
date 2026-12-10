theory RI_Completion_Acquired_Value
  imports RI_Completion_Acquisition_Record
    RI_Completion_Leaf_Output_Path
begin

section \<open>Value Observer\<close>

(* Source theory: RI_RC_B_Value_Observer (v1.1.0). Original body follows. *)

text \<open>Concrete output test: receive a leaf value, test its polynomial
identity against v, consume the name lock, and terminate. The receive
substitution is an actual typed graph even when v is open.\<close>
definition ri_rc_b_value_observer where
  "ri_rc_b_value_observer a x v l b =
    RIPVIn (RILeaf a) x (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn l b RINameKind RIPZero))"

lemma ri_rc_b_value_guard_graph:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and xf: "x \<notin> dom T" and bf: "b \<notin> dom G"
    and lock: "G l = Some RINameKind"
    and va: "ri_value_adm T v D" and wa: "ri_value_adm T w D"
  shows "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w))
    (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn l b RINameKind RIPZero))
    (RIPVGuard (ri_veq_atom w v) (RIPNIn l b RINameKind RIPZero))"
proof -
  let ?U = "T(x := Some D)"
  let ?Sub = "RI_X(x := w)"
  let ?Gate = "RIPNIn l b RINameKind (RIPZero :: 'd ri_proc)"
  have pair: "ri_subst_pair G ?U G T id ?Sub"
    unfolding ri_subst_pair_def by (rule conjI, rule ri_typed_map_id, fact fg, rule ri_value_receive_map[OF ft xf wa])
  have lifted: "ri_subst_pair (G(b := Some RINameKind)) ?U (G(b := Some RINameKind)) T (id(b := b)) ?Sub"
    by (rule ri_subst_pair_name_lift[OF pair bf bf])
  have gate_graph: "ri_proc_subst G ?U G T id ?Sub ?Gate (RIPNIn (id l) b RINameKind RIPZero)"
    by (rule ri_proc_subst.PSNIn, fact pair, fact lock, fact bf, fact bf, rule ri_proc_subst.PSZero, fact lifted)
  have ext: "ri_ctx_extends T ?U" by (rule ri_ctx_fresh_extend, fact xf)
  have vx: "ri_value_adm ?U (RI_X x) D" by (rule ri_value_adm.Var, simp)
  have vv: "ri_value_adm ?U v D" by (rule ri_value_adm_weaken[OF va ext])
  have guard: "ri_vcond_wf ?U (ri_veq_atom (RI_X x) v)"
    unfolding ri_vcond_wf_rules ri_vatom_wf.simps by (rule exI[where x=D], rule conjI[OF vx vv])
  have vsub: "ri_subst_expr ?Sub id v = v"
  proof -
    have eq: "ri_subst_expr ?Sub id v = ri_subst_expr RI_X id v"
      by (rule ri_subst_expr_agree, use ri_value_vars_declared[OF va] xf in auto)
    show ?thesis by (simp only: eq ri_value_subst_identity)
  qed
  have cond: "ri_vcond_subst ?Sub (ri_veq_atom (RI_X x) v) = ri_veq_atom w v"
    by (simp only: ri_vcond_subst_def RI_Guard_Syntax.ri_guard_map.simps ri_vatom_subst.simps ri_subst_expr.simps fun_upd_same vsub id_apply)
  have step_at: "ri_proc_subst G ?U G T id ?Sub
    (RIPVGuard (ri_veq_atom (RI_X x) v) ?Gate)
    (RIPVGuard (ri_vcond_subst ?Sub (ri_veq_atom (RI_X x) v)) (RIPNIn (id l) b RINameKind RIPZero))"
    by (rule ri_proc_subst.PSVGuard, fact pair, fact guard, fact gate_graph)
  show ?thesis using step_at
    by (simp only: cond id_apply)
qed

lemma ri_rc_b_value_observer_wf:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and xf: "x \<notin> dom T" and bf: "b \<notin> dom G"
    and lock: "G l = Some RINameKind" and subj: "G a = Some (RIValueKind D)"
    and va: "ri_value_adm T v D"
  shows "ri_proc_wf G T (ri_rc_b_value_observer a x v l b)"
proof -
  note graph = ri_rc_b_value_guard_graph[OF fg ft xf bf lock va va]
  have dim: "ri_input_dim G (RILeaf a) D" by (rule ri_input_dim.Leaf, fact subj)
  show ?thesis unfolding ri_rc_b_value_observer_def
    by (rule ri_proc_wf.WFVIn, fact fg, fact ft, fact dim, fact xf, rule ri_proc_subst_source, fact graph)
qed

lemma ri_rc_b_zero_gate_graph:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and bf: "b \<notin> dom G"
    and gm: "G m = Some K"
  shows "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X RIPZero RIPZero"
  by (rule ri_proc_subst.PSZero, unfold ri_subst_pair_def, rule conjI,
      rule ri_name_receive_map[OF fg bf gm], rule ri_typed_vsubst_id, fact ft)

lemma ri_rc_b_packet_no_value_positions:
  "ri_output_positions (ri_pack_outputs c t hs :: 'd::fs ri_proc) = {}"
  by (induction hs) (simp_all add: ri_output_positions_par ri_path_prefix_def)

text \<open>Selected provider belongs to the body, not the packet. The
same selected cut is inverted at its actual address. The old packet
is unchanged, including its head lock.\<close>
lemma ri_rc_b_selected_leaf_packet:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes chosen: "ri_rc_b_selected_leaf k G T (RIPPar (ri_pack_outputs c t hs) P) a x Body D V r"
  shows "\<exists>Q w A j rs J U L W0 e E y C W v i q.
    ri_red_leaf r = (J,U,L,W0,RIBPVSync e E y C W rs v) \<and>
    ri_causal_external_indices r rs = [j] \<and>
    ri_record_prefix_origin r RITagVOut (ri_boundary_slot j) = RIBLeft # RIBRight # q \<and>
    ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i \<and>
    ri_boundary_cut G T P q Q \<and> ri_public_output_at P q a w \<and>
    ri_value_eq T D w (v (rs ! j)) \<and> ri_lts k G T P (RIAVOut a w) Q \<and>
    ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) Body A \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) Q) A) V"
proof -
  let ?Packet = "ri_pack_outputs c t hs :: 'd ri_proc"
  from chosen obtain J U L W0 e E y C W rs v i j p w F0 A where
    leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e E y C W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and one: "ri_causal_external_indices r rs = [j]"
    and origin: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot j) = RIBLeft # p"
    and cut: "ri_boundary_cut G T (RIPPar ?Packet P) p F0"
    and look: "ri_public_output_at (RIPPar ?Packet P) p a w"
    and cmp: "ri_value_eq T D w (v (rs ! j))"
    and graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) Body A"
    and terminal: "ri_sc G T (RIPPar F0 A) V"
    unfolding ri_rc_b_selected_leaf_def by (elim conjE exE)
  have pos: "p \<in> ri_output_positions (RIPPar ?Packet P)" by (rule ri_boundary_cut_selected, fact cut)
  have no_pos: "ri_output_positions ?Packet = {}" by (rule ri_rc_b_packet_no_value_positions)
  from ri_cpar_output_position_partition[OF pos] no_pos obtain q where pe: "p = RIBRight # q" by blast
  from ri_cpar_cut_invert_right[OF cut[unfolded pe]] obtain Q where child_cut: "ri_boundary_cut G T P q Q"
    and residual: "F0 = RIPPar ?Packet Q" by (elim exE conjE)
  have pub: "ri_public_output_at P q a w" using look[unfolded pe] by simp
  have out: "ri_lts k G T P (RIAVOut a w) Q"
    by (rule ri_vout_exposure_lts, rule ri_cpar_public_cut_exposure[OF child_cut pub])
  show ?thesis
    by (rule exI[where x=Q], rule exI[where x=w], rule exI[where x=A], rule exI[where x=j], rule exI[where x=rs],
        rule exI[where x=J], rule exI[where x=U], rule exI[where x=L], rule exI[where x=W0], rule exI[where x=e],
        rule exI[where x=E], rule exI[where x=y], rule exI[where x=C], rule exI[where x=W], rule exI[where x=v],
        rule exI[where x=i], rule exI[where x=q], rule conjI, fact leaf, rule conjI, fact one,
        rule conjI, fact origin[unfolded pe], rule conjI, fact recv, rule conjI, fact child_cut,
        rule conjI, fact pub, rule conjI, fact cmp, rule conjI, fact out, rule conjI, fact graph, fact terminal[unfolded residual])
qed


section \<open>Value Success\<close>

(* Source theory: RI_RC_B_Value_Success (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Value Replay\<close>

(* Source theory: RI_RC_B_Value_Replay (v1.1.0). Original body follows. *)

text \<open>Use the original V-Sync with the actual singleton resource of
RILeaf a. This is a source replay, not an assumed matching field.\<close>
lemma ri_rc_b_leaf_replay:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Acquired Value\<close>

(* Source theory: RI_RC_B_Acquired_Value (v1.1.0). Original body follows. *)

text \<open>Compose acquisition, actual receipt, actual true guard, gate,
and the terminal body suffix on one supplied open record list. Keep the
original acquisition prefix and all three selected records. This is an
open-environment theorem; no claim about projecting a sealed record
list through arbitrary alpha changes is made here.\<close>
theorem ri_rc_b_acquired_value_success:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
