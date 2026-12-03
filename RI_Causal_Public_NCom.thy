theory RI_Causal_Public_NCom
  imports RI_Causal_Public_Transfer
begin

text \<open>Actual crossing communication with a public payload. The
sender is removed using its original address; the receiver is localized
on the exact residual certificate. Terminal recombination is anchored
at the original full primitive, which contains the transmitted name.\<close>
theorem ri_cpar_public_ncom_local:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and known_payload: "m \<in> dom G"
  shows "\<exists>F0 D. G a = Some RINameKind \<and> G m = Some K \<and>
    ri_all_cut G T F i F0 \<and> ri_sc G T F (RIPPar (RIPNOut a m) F0) \<and>
    ri_act_wf G T D J U \<and> n \<notin> dom J \<and>
    ri_sc G T P (ri_act_plug D (RIPNIn a n K A)) \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B \<and>
    ri_sc G T (RIPPar F0 (ri_act_plug D B)) V"
proof -
  let ?C = "ri_red_path r"
  let ?O = "RIPNOut a m :: 'd ri_proc"
  let ?I = "RIPNIn a n K A"
  let ?L0 = "RIPPar RIPZero ?I"
  let ?s = "ri_active_address ?C @ [RIBLeft]"
  let ?t = "ri_active_address ?C @ [RIBRight]"
  from ri_cpar_ncom_boundary[OF red leaf sender receiver] obtain c q M where
    ctx: "ri_act_wf G T ?C J U" and prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
    and le: "L = RIPPar ?O ?I" and we: "W = B"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
    and nf: "n \<notin> dom J" and ga: "G a = Some RINameKind"
    and absent: "a \<notin> ri_boundary_binders ?C"
    and route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c M"
    and lp: "(RIBLeft # i,?s) \<in> M" and rp: "(RIBRight # j,?t) \<in> M"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and ca: "ri_nport_public F i False a"
    and payload: "if m \<in> ri_boundary_binders ?C then m \<notin> dom G \<and> J m = Some K
     else G m = Some K \<and> ri_nport_public F i True m \<and>
       \<not> ri_leaf_shared (ri_act_plug ?C L) ?s ?s" by (elim exE conjE)
  have gm: "G m = Some K" and cm: "ri_nport_public F i True m"
    and no: "\<not> ri_leaf_shared (ri_act_plug ?C L) ?s ?s" using payload known_payload by (auto split: if_splits)
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have at0: "RIBLeft # i \<in> ri_prefix_positions RITagNOut (RIPPar F P)"
    by (fact ri_record_prefix_slot_pair(3)[OF red leaf os, unfolded sender])
  have at: "i \<in> ri_prefix_positions RITagNOut F"
    using at0 unfolding ri_prefix_positions_par ri_path_prefix_def by auto
  note source = ri_sc_source[OF ri_all_sc_route_forget[OF route]]
  note wf = ri_completion_wf_par_components[OF source]
  from ri_causal_selected_nout_cut[OF wf[THEN conjunct1] at ca cm] obtain F0 where
    cutF: "ri_all_cut G T F i F0" and expose: "ri_sc G T F (RIPPar ?O F0)" by (elim exE conjE)
  have left_cut: "ri_all_cut G T (RIPPar F P) (RIBLeft # i) (RIPPar F0 P)"
    by (rule ri_all_cut_left, fact cutF, fact wf[THEN conjunct2])
  note primitive = ri_prim_cert_forget[OF prim]
  note typed = ri_prim_typed[OF primitive]
  have lw: "ri_proc_wf J U L" by (fact typed[THEN conjunct1])
  have ww: "ri_proc_wf J U W" by (fact typed[THEN conjunct2])
  note components = ri_completion_wf_par_components[OF lw[unfolded le]]
  note ow = components[THEN conjunct1]
  note iw = components[THEN conjunct2]
  note fin = ri_act_hole_finite[OF ctx]
  have inner: "ri_act_wf J U [RIAParL ?I] J U"
    by (rule ri_act_wf.ALeft, rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact iw)
  have extended: "ri_act_wf G T (?C @ [RIAParL ?I]) J U" by (rule ri_act_append, fact ctx, fact inner)
  have eL: "ri_act_plug ?C L = ri_act_plug (?C @ [RIAParL ?I]) ?O"
    unfolding le ri_act_plug_append by simp
  have es: "?s = ri_active_address (?C @ [RIAParL ?I])"
    unfolding ri_boundary_address_append by simp
  have e0: "ri_act_plug ?C ?L0 = ri_act_plug (?C @ [RIAParL ?I]) RIPZero"
    unfolding ri_act_plug_append by simp
  have right_cut: "ri_all_cut G T (ri_act_plug ?C L) ?s (ri_act_plug ?C ?L0)"
    unfolding ri_all_cut_def
    by (rule exI[where x="?C @ [RIAParL ?I]"], rule exI[where x=J], rule exI[where x=U],
      rule exI[where x="?O"], rule conjI, fact extended, rule conjI, fact ow,
      rule conjI, simp, rule conjI, fact eL, rule conjI, fact es, fact e0)
  let ?N = "M - {(RIBLeft # i,?s)}"
  from ri_all_sc_route_cut_residual[OF route lp left_cut right_cut] obtain d where
    residual: "ri_all_sc_route G T (RIPPar F0 P) (ri_act_plug ?C ?L0) d ?N" by (elim exE)
  have keep: "(RIBRight # j,?t) \<in> ?N" using rp by simp
  have holepos: "ri_path_prefix (ri_active_address ?C) (ri_all_positions ?L0) = {?t}"
    by (simp add: ri_all_positions_par ri_path_prefix_def)
  have origins: "\<forall>h\<in>ri_path_prefix (ri_active_address ?C) (ri_all_positions ?L0).
    \<exists>u. (RIBRight # u,h) \<in> ?N"
    unfolding holepos using keep by blast
  have zero: "ri_proc_wf J U RIPZero" by (rule ri_proc_wf.WFZero, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have l0w: "ri_proc_wf J U ?L0" by (rule ri_proc_wf.WFPar, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact zero, fact iw)
  from ri_all_spectator_localize[OF residual ctx l0w origins] obtain D ps where
    dc: "ri_act_wf G T D J U" and addr: "ri_active_address D = ri_active_address ?C"
    and dis: "distinct ps" and sp: "set ps = ri_all_positions F0"
    and local_sc: "ri_sc G T P (ri_act_plug D ?L0)"
    and cuts: "\<forall>B. ri_proc_wf J U B \<longrightarrow>
      ri_all_cuts G T (ri_act_plug ?C B) (map (ri_route_at ?N \<circ> Cons RIBLeft) ps) (ri_act_plug D B)"
    by (elim exE conjE)
  note sx = ri_colour_left_list(2)[OF residual dis sp]
  note partition = ri_colour_side_partition[OF residual]
  have t_right: "?t \<in> ri_colour_side RIBRight ?N" unfolding ri_colour_side_def using keep by blast
  have outside: "set (map (ri_route_at ?N \<circ> Cons RIBLeft) ps) \<subseteq> ri_all_positions (ri_act_plug ?C RIPZero)"
    unfolding sx using partition t_right
    unfolding ri_all_plug_positions[where C="?C" and B="?L0"] holepos by blast
  have wc: "ri_all_cuts G T (ri_act_plug ?C W) (map (ri_route_at ?N \<circ> Cons RIBLeft) ps) (ri_act_plug D W)"
    by (rule mp, rule cuts[THEN spec], fact ww)
  have ns: "ri_proc_names W \<subseteq> ri_proc_names L" by (rule ri_causal_prim_names_subset, fact primitive)
  have recombine: "ri_sc G T (RIPPar F0 (ri_act_plug D W)) (ri_act_plug ?C W)"
    by (rule ri_causal_public_transfer_recombine, fact route, fact ctx, fact lw, fact lp, fact no,
      fact right_cut, fact residual, fact dis, fact sp, fact outside, fact ww, fact ns, fact wc)
  have terminal_W: "ri_sc G T (RIPPar F0 (ri_act_plug D W)) V"
    by (rule ri_sc.SCTrans, fact recombine, rule ri_sc_route_forget, fact post)
  have terminal: "ri_sc G T (RIPPar F0 (ri_act_plug D B)) V"
    by (rule terminal_W[unfolded we])
  have localI: "ri_sc G T P (ri_act_plug D ?I)"
    by (rule ri_sc.SCTrans, fact local_sc, rule ri_act_plug_sc, fact dc, rule ri_sc.SCSym, rule ri_colour_left_unit, fact iw)
  have result: "G a = Some RINameKind \<and> G m = Some K \<and>
    ri_all_cut G T F i F0 \<and> ri_sc G T F (RIPPar ?O F0) \<and>
    ri_act_wf G T D J U \<and> n \<notin> dom J \<and> ri_sc G T P (ri_act_plug D ?I) \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B \<and>
    ri_sc G T (RIPPar F0 (ri_act_plug D B)) V"
    by (rule conjI, fact ga, rule conjI, fact gm, rule conjI, fact cutF, rule conjI, fact expose,
      rule conjI, fact dc, rule conjI, fact nf, rule conjI, fact localI, rule conjI, fact graph, fact terminal)
  show ?thesis by (rule exI[where x=F0], rule exI[where x=D], fact result)
qed

end
