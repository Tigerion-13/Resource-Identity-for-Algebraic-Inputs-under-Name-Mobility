theory RI_RC_B_Value_Observer
  imports RI_RC_B_Acquisition_Record RI_RC_B_Leaf_Output_Path
begin

text \<open>Concrete output test: receive a leaf value, test its polynomial
identity against v, consume the name lock, and terminate. The receive
substitution is an actual typed graph even when v is open.\<close>
definition ri_rc_b_value_observer where
  "ri_rc_b_value_observer a x v l b =
    RIPVIn (RILeaf a) x (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn l b RINameKind RIPZero))"

lemma ri_rc_b_value_guard_graph:
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
