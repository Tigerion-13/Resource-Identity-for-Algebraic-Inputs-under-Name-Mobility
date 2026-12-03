theory RI_Causal_Routed_Partition
  imports RI_Causal_Leaf_Route
begin

text \<open>Compose the actual residual with a routed leaf cleanup. The
  original selected receiver reaches the literal receiver with the
  original expression, binder and continuation, not an equal-looking one.\<close>
theorem ri_cpar_record_vsync_routed_partition:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct js"
  shows "\<exists>F0 P0 Z d q b N. 
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r js) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) \<and>
    ri_sc_route G T Z (ri_act_plug (ri_red_path r)
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs)))) b N \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    (\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r) \<and>
    (\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r) \<and>
    ri_act_wf G T (ri_red_path r) H U \<and>
    ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
    (ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address (ri_red_path r) @ [RIBLeft])
      \<in> ri_prefix_route RITagVIn (RIBCTrans d b) \<and>
    ri_sc_route G T (RIPPar F0 P0) (ri_act_plug (ri_red_path r) (RIPPar (RIPVIn e x A)
      (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs))))
      (RIBCTrans d b) (ri_route_comp (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) N) \<and>
    (\<exists>Packet b0 N0. Z = ri_act_plug (ri_red_path r) (RIPPar Packet (RIPVIn e x A)) \<and>
      ri_sc_route H U (RIPPar Packet (RIPVIn e x A))
        (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs))) b0 N0 \<and>
      ([RIBRight],[RIBLeft]) \<in> ri_prefix_route RITagVIn b0 \<and>
      (\<forall>t. ri_prefix_route t b = ri_prefix_context_route t (ri_red_path r) (ri_prefix_route t b0)))"
proof -
  let ?C = "ri_red_path r"
  let ?M = "ri_red_pre_route r"
  let ?slots = "ri_cpar_vsync_slots r js"
  let ?srcs = "ri_cpar_vsync_sources r js"
  let ?pairs = "ri_cpar_vsync_pairs r js"
  let ?remain = "ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs) :: 'd ri_proc"
  have ex: "\<exists>c q. ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
      ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c ?M \<and>
      ri_sc_route G T (ri_act_plug ?C R) V q (ri_red_post_route r) \<and>
      (\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r) \<and>
      (\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r)"
    by (rule ri_red_cert_joint_normalize_fixed_leaf, fact red, fact leaf)
  from ex obtain c q where ctx: "ri_act_wf G T ?C H U"
    and prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and pre: "ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c ?M"
    and post: "ri_sc_route G T (ri_act_plug ?C R) V q (ri_red_post_route r)"
    and pa: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r"
    and qa: "\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r" by (elim exE conjE)
  note data = ri_prim_cert_vsync_data[OF prim]
  note src_eq = data[THEN conjunct1]
  note dst_eq = data[THEN conjunct2, THEN conjunct1]
  note en = data[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note pay = data[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have slots_dis: "distinct ?slots"
    unfolding ri_cpar_vsync_slots_def using dis ri_vsync_slot_inj[where C="?C" and A="set js"]
    by (simp add: distinct_map)
  have slots_sub: "set ?slots \<subseteq> ri_output_positions (ri_act_plug ?C L)"
  proof (rule subsetI)
    fix j assume mem: "j \<in> set ?slots"
    from mem obtain i where i: "i \<in> set js" and eq: "j = ri_vsync_slot ?C i"
      unfolding ri_cpar_vsync_slots_def by auto
    have b: "i < length rs" using idx i by blast
    show "j \<in> ri_output_positions (ri_act_plug ?C L)"
      unfolding eq src_eq by (rule ri_vsync_slot_member, fact b)
  qed
  have cut_ex: "\<exists>F0 P0 Z d.
    ri_boundary_cuts G T F (ri_cpar_left_paths ?srcs) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths ?srcs) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (?M - set ?pairs) \<and> ri_prefix_agree c d"
    unfolding ri_cpar_vsync_sources_def ri_cpar_vsync_pairs_def
    by (rule ri_cpar_joint_route_pullback_cuts, fact pre, fact slots_dis, fact slots_sub)
  from cut_ex obtain F0 P0 Z d where f: "ri_boundary_cuts G T F (ri_cpar_left_paths ?srcs) F0"
    and p: "ri_boundary_cuts G T P (ri_cpar_right_paths ?srcs) P0"
    and cut: "ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z"
    and sc: "ri_sc_route G T (RIPPar F0 P0) Z d (?M - set ?pairs)" and keep: "ri_prefix_agree c d" by (elim exE conjE)
  have dr: "distinct rs" using en unfolding ri_provider_enum_def by auto
  have sub: "set js \<subseteq> {i. i < length rs}" using idx by auto
  have inj: "inj_on ((!) rs) (set js)"
    by (rule inj_on_subset, rule ri_boundary_nth_inj, fact dr, fact sub)
  have dj: "distinct (map ((!) rs) js)" using dis inj by (simp add: distinct_map)
  have wf: "ri_proc_wf H U L" by (rule ri_prim_typed[THEN conjunct1], rule ri_prim_cert_forget, fact prim)
  have vin: "ri_proc_wf H U (RIPVIn e x A)"
    by (rule ri_completion_wf_par_components[THEN conjunct2], fact wf[unfolded src_eq])
  have leaf_ex: "\<exists>Z0 b N. ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z0 \<and>
    ri_sc_route G T Z0 (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain)) b N \<and>
    (ri_active_address ?C @ [RIBRight],ri_active_address ?C @ [RIBLeft]) \<in> ri_prefix_route RITagVIn b \<and>
    (\<exists>Packet b0 N0. Z0 = ri_act_plug ?C (RIPPar Packet (RIPVIn e x A)) \<and>
      ri_sc_route H U (RIPPar Packet (RIPVIn e x A)) (RIPPar (RIPVIn e x A) ?remain) b0 N0 \<and>
      ([RIBRight],[RIBLeft]) \<in> ri_prefix_route RITagVIn b0 \<and>
      (\<forall>t. ri_prefix_route t b = ri_prefix_context_route t ?C (ri_prefix_route t b0)))"
    unfolding src_eq ri_cpar_vsync_slots_def
    by (rule ri_causal_leaf_cuts_routed_detail, fact ctx, fact en, fact pay, fact vin, fact idx, fact dj)
  from leaf_ex obtain Z0 b N Packet b0 N0 where
    cut0: "ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z0"
    and sc0: "ri_sc_route G T Z0 (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain)) b N"
    and bp: "(ri_active_address ?C @ [RIBRight],ri_active_address ?C @ [RIBLeft]) \<in> ri_prefix_route RITagVIn b"
    and zeq0: "Z0 = ri_act_plug ?C (RIPPar Packet (RIPVIn e x A))"
    and local_sc0: "ri_sc_route H U (RIPPar Packet (RIPVIn e x A)) (RIPPar (RIPVIn e x A) ?remain) b0 N0"
    and bp0: "([RIBRight],[RIBLeft]) \<in> ri_prefix_route RITagVIn b0"
    and lift0: "\<forall>t. ri_prefix_route t b = ri_prefix_context_route t ?C (ri_prefix_route t b0)"
    by (elim exE conjE)
  have eq: "Z0 = Z" by (rule ri_boundary_cuts_unique, fact cut0, fact cut)
  have zeq: "Z = ri_act_plug ?C (RIPPar Packet (RIPVIn e x A))"
    by (fact zeq0[unfolded eq])
  have detail: "\<exists>Packet b0 N0. Z = ri_act_plug ?C (RIPPar Packet (RIPVIn e x A)) \<and>
      ri_sc_route H U (RIPPar Packet (RIPVIn e x A)) (RIPPar (RIPVIn e x A) ?remain) b0 N0 \<and>
      ([RIBRight],[RIBLeft]) \<in> ri_prefix_route RITagVIn b0 \<and>
      (\<forall>t. ri_prefix_route t b = ri_prefix_context_route t ?C (ri_prefix_route t b0))"
    by (rule exI[where x=Packet], rule exI[where x=b0], rule exI[where x=N0],
        rule conjI, fact zeq, rule conjI, fact local_sc0, rule conjI, fact bp0, fact lift0)
  have res: "ri_sc_route G T Z (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain)) b N" by (fact sc0[unfolded eq])
  have endpoint: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)" by (fact post[unfolded dst_eq])
  have all_keep: "\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r"
  proof (intro allI impI)
    fix t assume tag: "t \<noteq> RITagVOut"
    have a: "ri_prefix_route t d = ri_prefix_route t c"
      by (rule ri_prefix_agree_at, fact keep, fact tag)
    have b: "ri_prefix_route t c = ri_red_prefix_pre t r" by (rule spec, fact pa)
    show "ri_prefix_route t d = ri_red_prefix_pre t r" by (rule trans, fact a, fact b)
  qed
  have dpair: "(ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address ?C @ [RIBRight])
      \<in> ri_prefix_route RITagVIn d"
    by (rule ri_cpar_joint_receiver_pair(1), fact red, fact leaf, fact all_keep)
  have pair: "(ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address ?C @ [RIBLeft])
      \<in> ri_prefix_route RITagVIn (RIBCTrans d b)"
    unfolding ri_prefix_route.simps by (rule ri_causal_route_pair_comp, fact dpair, fact bp)
  have composed: "ri_sc_route G T (RIPPar F0 P0) (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain))
    (RIBCTrans d b) (ri_route_comp (?M - set ?pairs) N)"
    by (rule ri_sc_route.SCTrans, fact sc, fact res)
  show ?thesis by (rule exI[where x=F0], rule exI[where x=P0], rule exI[where x=Z], rule exI[where x=d],
      rule exI[where x=q], rule exI[where x=b], rule exI[where x=N],
      rule conjI, fact f, rule conjI, fact p, rule conjI, fact cut,
      rule conjI, fact sc, rule conjI, fact res, rule conjI, fact endpoint,
      rule conjI, fact all_keep, rule conjI, fact qa, rule conjI, fact ctx,
      rule conjI, fact prim, rule conjI, fact pair, rule conjI, fact composed, fact detail)
qed

end
