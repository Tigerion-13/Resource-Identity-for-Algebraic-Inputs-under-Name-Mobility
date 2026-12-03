theory RI_Causal_Private_NCom
  imports RI_Causal_Private_Context_Drop
begin

text \<open>The two projections are cut out of the actual closed SC
certificate. The same contexts, with only the selected owner opened,
then realize the original primitive and terminal. In particular there
is no choice of another live owner or another receiver.\<close>
theorem ri_cpar_private_ncom_factor:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and mf: "m \<notin> dom G"
  shows "\<exists>D E c M xs ys. G a = Some RINameKind \<and> J m = Some K \<and> n \<notin> dom J \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B \<and>
    ri_act_wf G T (ri_red_path r) J U \<and> m \<in> ri_boundary_binders (ri_red_path r) \<and>
    ri_all_sc_route G T (RIPPar F P) (ri_act_plug (ri_red_path r) L) c M \<and>
    set xs = ri_colour_side RIBLeft M \<and> set ys = ri_colour_side RIBRight M \<and>
    ri_private_factor G T (ri_red_path r) J U (RIPNOut a m) (RIPNIn a n K A) m K xs ys D E \<and>
    ri_sc G T F (ri_act_plug D (RIPPar (RIPNOut a m) RIPZero)) \<and>
    ri_sc G T P (ri_act_plug E (RIPPar RIPZero (RIPNIn a n K A))) \<and>
    ri_sc G T (RIPNew m K (ri_act_plug (ri_open_selected_frame m (ri_red_path r)) B)) V"
proof -
  let ?C = "ri_red_path r"
  let ?Sender = "RIPNOut a m :: 'd ri_proc"
  let ?I = "RIPNIn a n K A"
  from ri_cpar_ncom_boundary[OF red leaf sender receiver] obtain c q M where
    ctx: "ri_act_wf G T ?C J U" and prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
    and le: "L = RIPPar ?Sender ?I" and we: "W = B"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
    and nf: "n \<notin> dom J" and ga: "G a = Some RINameKind"
    and absent: "a \<notin> ri_boundary_binders ?C"
    and route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c M"
    and lp: "(RIBLeft # i,ri_active_address ?C @ [RIBLeft]) \<in> M"
    and rp: "(RIBRight # j,ri_active_address ?C @ [RIBRight]) \<in> M"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and ca: "ri_nport_public F i False a"
    and payload: "if m \<in> ri_boundary_binders ?C then m \<notin> dom G \<and> J m = Some K
     else G m = Some K \<and> ri_nport_public F i True m \<and>
       \<not> ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBLeft])"
    by (elim exE conjE)
  have bound: "m \<in> ri_boundary_binders ?C" and jm: "J m = Some K" using mf payload by (auto split: if_splits)
  note pw = ri_prim_typed[OF ri_prim_cert_forget[OF prim]]
  note parts = ri_completion_wf_par_components[OF pw[THEN conjunct1, unfolded le]]
  note ow = parts[THEN conjunct1]
  note iw = parts[THEN conjunct2]
  have bw: "ri_proc_wf J U B" by (fact pw[THEN conjunct2, unfolded we])
  have finite_pos: "finite (ri_all_positions (ri_act_plug ?C L))"
    by (rule ri_all_positions_finite, rule ri_sc_target, rule ri_all_sc_route_forget, fact route)
  have xl: "ri_colour_side RIBLeft M \<subseteq> ri_all_positions (ri_act_plug ?C L)"
    using ri_colour_side_partition(2)[OF route] by blast
  have yr: "ri_colour_side RIBRight M \<subseteq> ri_all_positions (ri_act_plug ?C L)"
    using ri_colour_side_partition(2)[OF route] by blast
  have fl: "finite (ri_colour_side RIBLeft M)" by (rule finite_subset, fact xl, fact finite_pos)
  have fr: "finite (ri_colour_side RIBRight M)" by (rule finite_subset, fact yr, fact finite_pos)
  from ri_all_finite_list[OF fl] obtain xs where dx: "distinct xs" and sx: "set xs = ri_colour_side RIBLeft M" by (elim exE conjE)
  from ri_all_finite_list[OF fr] obtain ys where dy: "distinct ys" and sy: "set ys = ri_colour_side RIBRight M" by (elim exE conjE)
  have ok: "ri_colour_ok (ri_act_plug ?C (RIPPar ?Sender ?I)) xs ys"
    by (rule ri_colour_routed_ok, fact route[unfolded le], fact dx, fact dy, fact sx, fact sy)
  have lx: "ri_active_address ?C @ [RIBLeft] \<in> set xs" unfolding sx ri_colour_side_def using lp by blast
  have ry: "ri_active_address ?C @ [RIBRight] \<in> set ys" unfolding sy ri_colour_side_def using rp by blast
  have ol: "[] \<in> ri_all_positions ?Sender" by simp
  have ir: "[] \<in> ri_all_positions ?I" by simp
  have live: "m \<in> ri_proc_names ?Sender" by (simp add: ri_names_nout)
  from ri_causal_private_factor[OF ctx ow iw ol ir live jm ok lx ry] obtain D E where f:
    "ri_private_factor G T ?C J U ?Sender ?I m K xs ys D E" by (elim exE)
  note fc = f[unfolded ri_private_factor_def]
  note cf = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1, unfolded ri_colour_fact_def]
  have fsc: "ri_sc G T F (ri_act_plug D (RIPPar ?Sender RIPZero))"
    by (rule ri_colour_right_erase, fact route[unfolded le], fact dy, fact sy, fact cf[THEN conjunct1])
  have psc: "ri_sc G T P (ri_act_plug E (RIPPar RIPZero ?I))"
    by (rule ri_causal_colour_left_erase, fact route[unfolded le], fact dx, fact sx, fact cf[THEN conjunct2, THEN conjunct1])
  have ex: "ri_owner_extract G T m K (ri_act_plug ?C B) (ri_act_plug (ri_open_selected_frame m ?C) B)"
    by (rule ri_causal_open_extract_any, fact ctx, fact bound, fact jm, fact bw)
  have close_at: "ri_sc G T (RIPNew m K (ri_act_plug (ri_open_selected_frame m ?C) B)) (ri_act_plug ?C B)"
    by (rule ri_sc.SCSym, rule ri_owner_extract_reclose, fact ex)
  have postB: "ri_sc G T (ri_act_plug ?C B) V" by (rule ri_sc_route_forget, fact post[unfolded we])
  have seal_at: "ri_sc G T (RIPNew m K (ri_act_plug (ri_open_selected_frame m ?C) B)) V"
    by (rule ri_sc.SCTrans, fact close_at, fact postB)
  show ?thesis by (rule exI[where x=D], rule exI[where x=E], rule exI[where x=c], rule exI[where x=M], rule exI[where x=xs], rule exI[where x=ys],
      rule conjI, fact ga, rule conjI, fact jm, rule conjI, fact nf, rule conjI, fact graph, rule conjI, fact ctx, rule conjI, fact bound,
      rule conjI, fact route, rule conjI, fact sx, rule conjI, fact sy, rule conjI, fact f, rule conjI, fact fsc, rule conjI, fact psc, fact seal_at)
qed

text \<open>Raw private crossing decomposition. The fresh receive graph
uses the original actual continuation. Its domain is the input world,
not the already opened sender world. The same m is resealed at V.\<close>
theorem ri_cpar_private_ncom_raw:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and mf: "m \<notin> dom G"
  shows "\<exists>S X Y. G a = Some RINameKind \<and> n \<notin> dom G \<and> n \<noteq> m \<and>
    ri_lts k G T F (RIABOut a m K) S \<and>
    ri_lts k G T P (RIANIn a n K) X \<and>
    ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
    ri_sc G T (RIPNew m K (RIPPar S Y)) V"
proof -
  let ?C = "ri_red_path r"
  let ?Sender = "RIPNOut a m :: 'd ri_proc"
  let ?I = "RIPNIn a n K A"
  let ?G = "G(m := Some K)"
  from ri_cpar_private_ncom_factor[OF red leaf sender receiver mf] obtain D E c M xs ys where
    ga: "G a = Some RINameKind" and jm: "J m = Some K" and nf: "n \<notin> dom J"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
    and ctx: "ri_act_wf G T ?C J U" and bound: "m \<in> ri_boundary_binders ?C"
    and route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c M"
    and sx: "set xs = ri_colour_side RIBLeft M" and sy: "set ys = ri_colour_side RIBRight M"
    and f: "ri_private_factor G T ?C J U ?Sender ?I m K xs ys D E"
    and fsc: "ri_sc G T F (ri_act_plug D (RIPPar ?Sender RIPZero))"
    and psc: "ri_sc G T P (ri_act_plug E (RIPPar RIPZero ?I))"
    and seal_at: "ri_sc G T (RIPNew m K (ri_act_plug (ri_open_selected_frame m ?C) B)) V" by (elim exE conjE)
  note fc = f[unfolded ri_private_factor_def]
  note dc = fc[THEN conjunct1]
  note ec = fc[THEN conjunct2, THEN conjunct1]
  note db = fc[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note eb = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  let ?D = "ri_open_selected_frame m D"
  let ?E = "ri_open_selected_frame m E"
  let ?S = "ri_act_plug ?D RIPZero"
  let ?X = "ri_act_plug ?E A"
  let ?Y = "ri_act_plug ?E B"
  have prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
    using ri_red_cert_joint_normalize_fixed_leaf[OF red leaf] by blast
  note data = ri_prim_cert_ncom_data[OF prim]
  have le: "L = RIPPar ?Sender ?I" by (fact data[THEN conjunct1])
  have we: "W = B" using data by blast
  note pw = ri_prim_typed[OF ri_prim_cert_forget[OF prim]]
  note parts = ri_completion_wf_par_components[OF pw[THEN conjunct1, unfolded le]]
  note ow = parts[THEN conjunct1]
  note iw = parts[THEN conjunct2]
  have aw: "ri_proc_wf (J(n := Some K)) U A" by (rule ri_proc_subst_source, fact graph)
  have bw: "ri_proc_wf J U B" by (fact pw[THEN conjunct2, unfolded we])
  have zw: "ri_proc_wf J U RIPZero" by (rule ri_colour_zero_wf, fact ow)
  have od: "ri_act_wf ?G T ?D J U" by (rule ri_causal_open_wf_total, fact dc, fact jm)
  have oe: "ri_act_wf ?G T ?E J U" by (rule ri_causal_open_wf_total, fact ec, fact jm)
  have oc: "ri_act_wf ?G T (ri_open_selected_frame m ?C) J U" by (rule ri_causal_open_wf_total, fact ctx, fact jm)
  have nfg: "n \<notin> dom G" using nf ri_prefix_context_dom[OF ctx] by blast
  have nm: "n \<noteq> m" using nf jm by auto
  have am: "a \<noteq> m" using ga mf by auto
  have ab: "a \<notin> ri_boundary_binders D" using db ri_prefix_context_binders_disjoint[OF ctx] ga by auto
  have ad: "a \<notin> ri_boundary_binders ?D" unfolding ri_causal_open_binders[OF dc] using ab by simp
  have md: "m \<notin> ri_boundary_binders ?D" unfolding ri_causal_open_binders[OF dc] by simp
  have dbound: "m \<in> ri_boundary_binders D" using db bound by simp
  have ebound: "m \<in> ri_boundary_binders E" using eb bound by simp
  have extractF: "ri_owner_extract G T m K (ri_act_plug D (RIPPar ?Sender RIPZero)) (ri_act_plug ?D (RIPPar ?Sender RIPZero))"
    by (rule ri_causal_open_extract_any, fact dc, fact dbound, fact jm, rule ri_colour_par_wf, fact ow, fact zw)
  have expose0: "ri_sc ?G T (ri_act_plug ?D (RIPPar ?Sender RIPZero)) (ri_act_plug ?D ?Sender)"
    by (rule ri_act_plug_sc, fact od, rule ri_sc_par_unit, fact ow)
  have expose1: "ri_sc ?G T (ri_act_plug ?D ?Sender) (RIPPar ?Sender ?S)"
    by (rule ri_causal_nout_context_expose, fact od, fact ow, fact ad, fact md)
  have expose: "ri_sc ?G T (ri_act_plug ?D (RIPPar ?Sender RIPZero)) (RIPPar ?Sender ?S)"
    by (rule ri_sc.SCTrans, fact expose0, fact expose1)
  have nout: "ri_lts k ?G T (ri_act_plug ?D (RIPPar ?Sender RIPZero)) (RIANOut a m) ?S"
    by (rule ri_nout_exposure_lts, fact expose)
  have bout0: "ri_lts k G T (ri_act_plug D (RIPPar ?Sender RIPZero)) (RIABOut a m K) ?S"
    by (rule ri_owner_extract_bout, fact extractF, fact ga, fact nout)
  have bout: "ri_lts k G T F (RIABOut a m K) ?S" by (rule ri_lts_source_sc, fact fsc, fact bout0)
  have no: "m \<notin> ri_proc_names (ri_act_plug ?E (RIPPar RIPZero ?I))"
    by (rule mp, fact fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1], fact bound)
  have iw0: "ri_proc_wf J U (RIPPar RIPZero ?I)" by (rule ri_colour_par_wf, fact zw, fact iw)
  have extractP: "ri_owner_extract G T m K (ri_act_plug E (RIPPar RIPZero ?I)) (ri_act_plug ?E (RIPPar RIPZero ?I))"
    by (rule ri_causal_open_extract_any, fact ec, fact ebound, fact jm, fact iw0)
  have small: "ri_proc_wf G T (ri_act_plug ?E (RIPPar RIPZero ?I))"
    by (rule ri_proc_wf_drop_name, rule ri_owner_extract_target, fact extractP, fact mf, fact no)
  have pre0: "ri_sc G T P (ri_act_plug ?E (RIPPar RIPZero ?I))"
    by (rule ri_sc.SCTrans, fact psc, rule ri_sc.SCTrans, rule ri_owner_extract_reclose, fact extractP,
      rule ri_sc_vacuous_new, fact small, fact mf)
  have pre_big: "ri_sc ?G T (ri_act_plug ?E (RIPPar RIPZero ?I)) (ri_act_plug ?E ?I)"
    by (rule ri_act_plug_sc, fact oe, rule ri_sc.SCSym, rule ri_colour_left_unit, fact iw)
  have pre_small: "ri_sc G T (ri_act_plug ?E (RIPPar RIPZero ?I)) (ri_act_plug ?E ?I)"
    by (rule ri_sc_strengthen_names, fact pre_big, rule ri_ctx_fresh_extend, fact mf, rule ri_proc_wf_names, fact small)
  have pre: "ri_sc G T P (ri_act_plug ?E ?I)" by (rule ri_sc.SCTrans, fact pre0, fact pre_small)
  have noI: "m \<notin> ri_proc_names ?I"
  proof
    assume hit: "m \<in> ri_proc_names ?I"
    have b: "m \<in> ri_proc_names (RIPPar RIPZero ?I)" unfolding ri_names_par by (rule UnI2, fact hit)
    have mb: "m \<notin> ri_boundary_binders ?E" unfolding ri_causal_open_binders[OF ec] by simp
    have bad: "m \<in> ri_proc_names (ri_act_plug ?E (RIPPar RIPZero ?I))" by (rule ri_causal_plug_live, fact b, fact mb)
    show False by (rule notE[OF no bad])
  qed
  have noA: "m \<notin> ri_proc_names A" using noI nm unfolding ri_names_nin by auto
  have none: "G m = None" using mf unfolding dom_def by simp
  have env0: "?G(m := None) = G" by (rule ext, simp add: fun_upd_apply none)
  have gm: "?G m = Some K" by simp
  have ctx_small: "ri_act_wf G T ?E (J(m := None)) U"
    by (rule ri_causal_ctx_drop_name[OF oe gm no, unfolded env0])
  have ja: "(J(n := Some K)) m = Some K" using jm nm by simp
  have a0: "ri_proc_wf ((J(n := Some K))(m := None)) U A"
    by (rule ri_causal_remove_name_wf, fact aw, fact ja, fact noA)
  have envA: "(J(n := Some K))(m := None) = (J(m := None))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have nf_small: "n \<notin> dom (J(m := None))" using nf nm by simp
  have nin0: "ri_lts k G T (ri_act_plug ?E ?I) (RIANIn a n K) ?X"
    by (rule ri_causal_nin_context, fact ctx_small, fact nf_small, fact ga, fact a0[unfolded envA])
  have nin: "ri_lts k G T P (RIANIn a n K) ?X"
    by (rule ri_nin_rebuild_cong, fact pre, fact nin0, rule ri_sc.SCRef,
        fact ri_lts_subject[OF nin0, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have graph_big: "ri_proc_subst (?G(n := Some K)) T ?G T (id(n := m)) RI_X ?X ?Y"
    by (rule ri_causal_receive_context, fact oe, fact nf, fact gm, fact graph)
  have graph_small: "ri_proc_subst (G(n := Some K)) T ?G T (id(n := m)) RI_X ?X ?Y"
    by (rule ri_causal_fresh_graph_restrict, fact nfg, fact mf, fact nm, fact graph_big,
        fact ri_lts_subject[OF nin, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have ns: "ri_proc_names B \<subseteq> ri_proc_names L"
    by (rule ri_causal_prim_names_subset[OF ri_prim_cert_forget[OF prim], unfolded we])
  have sub: "ri_proc_names B \<subseteq> ri_proc_names ?I \<union> {m}"
    using ns unfolding le ri_names_par ri_names_nout ri_names_nin by blast
  have zsub: "ri_proc_names (RIPZero :: 'd ri_proc) \<subseteq> ri_proc_names ?Sender \<union> {m}" by (simp add: ri_names_zero)
  have split: "ri_sc ?G T (ri_act_plug (ri_open_selected_frame m ?C) (RIPPar RIPZero B))
    (RIPPar (ri_act_plug ?D (RIPPar RIPZero RIPZero)) (ri_act_plug ?E (RIPPar RIPZero B)))"
    by (rule mp, rule mp, rule mp, rule mp, rule uniform[THEN spec, THEN spec], fact zw, fact bw, fact zsub, fact sub)
  have start: "ri_sc ?G T (ri_act_plug (ri_open_selected_frame m ?C) B) (ri_act_plug (ri_open_selected_frame m ?C) (RIPPar RIPZero B))"
    by (rule ri_act_plug_sc, fact oc, rule ri_colour_left_unit, fact bw)
  have left_unit: "ri_sc ?G T (ri_act_plug ?D (RIPPar RIPZero RIPZero)) ?S"
    by (rule ri_act_plug_sc, fact od, rule ri_sc_par_unit, fact zw)
  have right_unit: "ri_sc ?G T (ri_act_plug ?E (RIPPar RIPZero B)) ?Y"
    by (rule ri_act_plug_sc, fact oe, rule ri_sc.SCSym, rule ri_colour_left_unit, fact bw)
  have opened: "ri_sc ?G T (ri_act_plug (ri_open_selected_frame m ?C) B) (RIPPar ?S ?Y)"
    by (rule ri_sc.SCTrans, fact start, rule ri_sc.SCTrans, fact split, rule ri_sc.SCPar, fact left_unit, fact right_unit)
  note fin = ri_proc_wf_finite[OF ri_sc_source[OF fsc]]
  have close_at: "ri_sc G T (RIPNew m K (RIPPar ?S ?Y)) (RIPNew m K (ri_act_plug (ri_open_selected_frame m ?C) B))"
    by (rule ri_sc.SCNew, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact mf, rule ri_sc.SCSym, fact opened)
  have terminal: "ri_sc G T (RIPNew m K (RIPPar ?S ?Y)) V"
    by (rule ri_sc.SCTrans, fact close_at, fact seal_at)
  show ?thesis by (rule exI[where x="?S"], rule exI[where x="?X"], rule exI[where x="?Y"],
      rule conjI, fact ga, rule conjI, fact nfg, rule conjI, fact nm, rule conjI, fact bout, rule conjI, fact nin,
      rule conjI, fact graph_small, fact terminal)
qed

text \<open>The opposite direction uses the SAME primitive leaf and the
explicit parallel-commutation transport of its two selected slots.\<close>
theorem ri_cpar_private_ncom_raw_swapped:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
    and mf: "m \<notin> dom G"
  shows "\<exists>S X Y. G a = Some RINameKind \<and> n \<notin> dom G \<and> n \<noteq> m \<and>
    ri_lts k G T P (RIABOut a m K) S \<and>
    ri_lts k G T F (RIANIn a n K) X \<and>
    ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Y \<and>
    ri_sc G T (RIPNew m K (RIPPar S Y)) V"
proof -
  from ri_cpar_swap_record[OF red leaf] obtain r' where
    swapped: "ri_red_cert k G T (RIPPar P F) V r'"
    and eq: "ri_red_leaf r' = ri_red_leaf r"
    and sides: "\<forall>t l h. (t,l) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B)) \<longrightarrow>
      (ri_record_prefix_origin r t l = RIBLeft # h \<longrightarrow> ri_record_prefix_origin r' t l = RIBRight # h) \<and>
      (ri_record_prefix_origin r t l = RIBRight # h \<longrightarrow> ri_record_prefix_origin r' t l = RIBLeft # h)" by (elim exE conjE)
  have leaf': "ri_red_leaf r' = (J,U,L,W,RIBPNCom a m n K A B)" unfolding eq by (fact leaf)
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have send': "ri_record_prefix_origin r' RITagNOut [RIBLeft] = RIBLeft # i" using sides os sender by blast
  have recv': "ri_record_prefix_origin r' RITagNIn [RIBRight] = RIBRight # j" using sides ins receiver by blast
  show ?thesis by (rule ri_cpar_private_ncom_raw, fact swapped, fact leaf', fact send', fact recv', fact mf)
qed

end
