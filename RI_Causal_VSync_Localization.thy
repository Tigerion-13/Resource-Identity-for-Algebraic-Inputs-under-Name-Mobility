theory RI_Causal_VSync_Localization
  imports RI_Causal_Localization
begin

lemma ri_boundary_cut_is_all_cut:
  assumes cut: "ri_boundary_cut G T P i Q"
  shows "ri_all_cut G T P i Q"
proof -
  from cut obtain C H U a v where ctx: "ri_act_wf G T C H U"
    and w: "ri_proc_wf H U (RIPVOut a v)" and p: "P = ri_act_plug C (RIPVOut a v)"
    and ix: "i = ri_active_address C" and q: "Q = ri_act_plug C RIPZero"
    unfolding ri_boundary_cut_def by (elim exE conjE)
  show ?thesis unfolding ri_all_cut_def
    by (rule exI[where x=C], rule exI[where x=H], rule exI[where x=U],
      rule exI[where x="RIPVOut a v"], rule conjI, fact ctx, rule conjI, fact w,
      rule conjI, simp, rule conjI, fact p, rule conjI, fact ix, fact q)
qed

lemma ri_boundary_cuts_are_all_cuts:
  assumes cuts: "ri_boundary_cuts G T P ps Q"
  shows "ri_all_cuts G T P ps Q"
  using cuts
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule ri_all_cuts.BCNil, fact BCNil.hyps)
next
  case BCCons
  show ?case by (rule ri_all_cuts.BCCons, rule ri_boundary_cut_is_all_cut, fact BCCons.hyps(1), fact BCCons.IH)
qed

lemma ri_all_provider_positions:
  "ri_all_positions (ri_provider_list e v rs :: 'd::fs ri_proc) = ri_output_positions (ri_provider_list e v rs :: 'd ri_proc)"
  by (induction rs) (simp_all only: ri_provider_list.simps ri_all_positions_zero ri_output_positions_zero
      ri_all_positions_par ri_output_positions_par ri_all_positions_vout ri_output_positions_out)

lemma ri_all_vsync_leaf_positions:
  "ri_path_prefix (ri_active_address C)
    (ri_all_positions (RIPPar (ri_provider_list e v rs) (RIPVIn e x A))) =
    insert (ri_active_address C @ [RIBRight]) (ri_vsync_slot C ` {n. n < length rs})"
  unfolding ri_all_positions_par ri_all_provider_positions ri_provider_list_positions ri_all_positions_vin
    ri_path_prefix_def ri_vsync_slot_def ri_boundary_slot_def
  by auto

text \<open>Complete external selection. The selected source is exactly
  the original receiver P, not a new receiver or a process chosen by a
  demand label. The context is pruned only outside the primitive hole.
  The actual post endpoint is retained in the statement, but no
  recombination of the two colours at that endpoint is asserted yet.\<close>
theorem ri_cpar_vsync_local_source:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>n\<in>set js. n < length rs" and dis: "distinct js"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and left: "\<forall>n\<in>set js. \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    and right: "\<forall>n<length rs. n \<notin> set js \<longrightarrow> (\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j)"
  shows "\<exists>F0 C' Z d M Packet ps q.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_act_wf G T (ri_red_path r) H U \<and> ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r js) Z \<and>
    Z = ri_act_plug (ri_red_path r) (RIPPar Packet (RIPVIn e x A)) \<and>
    ri_all_sc_route G T (RIPPar F0 P) Z d M \<and>
    ri_act_wf G T C' H U \<and> ri_active_address C' = ri_active_address (ri_red_path r) \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug (ri_red_path r) B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C' B)) \<and>
    ri_sc G T P (ri_act_plug C' (RIPPar (RIPVIn e x A)
      (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs)))) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r)"
proof -
  let ?C = "ri_red_path r"
  let ?origin = "\<lambda>n. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)"
  let ?Q = "ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs) :: 'd ri_proc"
  from ri_cpar_record_vsync_routed_partition[OF red leaf idx dis] obtain F0 P0 Z d q b N Packet b0 N0 where
    cutF: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0"
    and cutP: "ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0"
    and cut: "ri_boundary_cuts G T (ri_act_plug ?C L) (ri_cpar_vsync_slots r js) Z"
    and route: "ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js))"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and keep: "\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r"
    and ctx: "ri_act_wf G T ?C H U" and prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and zeq: "Z = ri_act_plug ?C (RIPPar Packet (RIPVIn e x A))"
    and inner: "ri_sc_route H U (RIPPar Packet (RIPVIn e x A)) (RIPPar (RIPVIn e x A) ?Q) b0 N0"
    by (elim exE conjE)
  have origin_eq: "ri_cpar_vsync_sources r js = map ?origin js"
    unfolding ri_cpar_vsync_sources_def ri_cpar_vsync_slots_def
    by (simp add: map_map comp_def ri_record_provider_origin_exact[OF red])
  have empty: "ri_cpar_right_paths (ri_cpar_vsync_sources r js) = []"
    unfolding origin_eq by (rule ri_causal_left_only_paths(1), fact left)
  have eq: "P = P0" by (rule ri_boundary_cuts_nil_inv, fact cutP[unfolded empty])
  have pre: "ri_sc_route G T (RIPPar F0 P) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js))"
    by (fact route[unfolded eq[symmetric]])
  from ri_all_sc_route_lift[OF pre] obtain M where all_route: "ri_all_sc_route G T (RIPPar F0 P) Z d M" by (elim exE)
  let ?B = "RIPPar Packet (RIPVIn e x A)"
  have bw: "ri_proc_wf H U ?B" by (rule ri_sc_source, rule ri_sc_route_forget, fact inner)
  have src: "L = RIPPar (ri_provider_list e v rs) (RIPVIn e x A)" by (rule ri_prim_cert_vsync_data[THEN conjunct1], fact prim)
  have pos: "ri_all_positions Z = ri_all_positions (ri_act_plug ?C L) - set (ri_cpar_vsync_slots r js)"
    by (rule ri_all_cuts_positions, rule ri_boundary_cuts_are_all_cuts, fact cut)
  have rec_pair: "(RIBRight # i,ri_active_address ?C @ [RIBRight]) \<in> M"
  proof -
    have sel: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
    have pair: "(RIBRight # i,ri_active_address ?C @ [RIBRight]) \<in> ri_red_prefix_pre RITagVIn r"
      by (rule ri_record_prefix_slot_pair(1)[OF red leaf sel, unfolded recv])
    have ke: "ri_prefix_route RITagVIn d = ri_red_prefix_pre RITagVIn r" using keep by simp
    show ?thesis by (rule subsetD, rule ri_all_sc_route_contains[OF all_route], fact pair[folded ke])
  qed
  have local_origins: "\<forall>j\<in>ri_path_prefix (ri_active_address ?C) (ri_all_positions ?B). \<exists>u. (RIBRight # u,j) \<in> M"
  proof (rule ballI)
    fix j assume j: "j \<in> ri_path_prefix (ri_active_address ?C) (ri_all_positions ?B)"
    have jz: "j \<in> ri_all_positions Z" unfolding zeq ri_all_plug_positions[where C="?C" and B="?B"] using j by (rule UnI2)
    have live: "j \<in> ri_all_positions (ri_act_plug ?C L)" and not_cut: "j \<notin> set (ri_cpar_vsync_slots r js)"
      using jz unfolding pos by auto
    have outside: "j \<notin> ri_all_positions (ri_act_plug ?C RIPZero)"
      using ri_all_plug_positions_disjoint[where C="?C" and B="?B"] j by blast
    have inside: "j \<in> ri_path_prefix (ri_active_address ?C) (ri_all_positions L)"
      using live outside unfolding ri_all_plug_positions[where C="?C" and B=L] by blast
    have split: "j = ri_active_address ?C @ [RIBRight] \<or> (\<exists>n<length rs. j = ri_vsync_slot ?C n)"
      using inside unfolding src ri_all_vsync_leaf_positions by auto
    from split show "\<exists>u. (RIBRight # u,j) \<in> M"
    proof (rule disjE)
      assume e: "j = ri_active_address ?C @ [RIBRight]"
      show ?thesis unfolding e by (rule exI[where x=i], fact rec_pair)
    next
      assume ex: "\<exists>n<length rs. j = ri_vsync_slot ?C n"
      from ex obtain n where n: "n < length rs" and jx: "j = ri_vsync_slot ?C n" by (elim exE conjE)
      have not_sel: "n \<notin> set js" using not_cut unfolding jx ri_cpar_vsync_slots_def by auto
      from right n not_sel obtain u where org: "?origin n = RIBRight # u" by blast
      have enum_at: "n \<in> set [0..<length rs]" using n by simp
      have slot_at: "(RITagVOut,ri_boundary_slot n) \<in>
        set (map (\<lambda>m. (RITagVOut,ri_boundary_slot m)) [0..<length rs])"
        by (simp only: set_map, rule imageI, fact enum_at)
      have selected: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
        using slot_at by simp
      have raw: "(?origin n,ri_active_address ?C @ ri_boundary_slot n) \<in> ri_red_prefix_pre RITagVOut r"
        by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact selected)
      have exact: "ri_red_prefix_pre RITagVOut r = ri_red_pre_route r" by (rule ri_red_prefix_pre_value_exact, fact red)
      have jj: "j = ri_active_address ?C @ ri_boundary_slot n" by (fact jx[unfolded ri_vsync_slot_def])
      have p: "(RIBRight # u,j) \<in> ri_red_pre_route r"
        unfolding jj by (fact raw[unfolded org exact])
      have not_pair: "(RIBRight # u,j) \<notin> set (ri_cpar_vsync_pairs r js)"
        using not_cut unfolding ri_cpar_vsync_pairs_def by auto
      have residual: "(RIBRight # u,j) \<in> ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)" by (rule DiffI, fact p, fact not_pair)
      have tag: "ri_prefix_route RITagVOut d = ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)" by (rule ri_prefix_route_value_exact, fact pre)
      have pair: "(RIBRight # u,j) \<in> M" by (rule subsetD, rule ri_all_sc_route_contains[OF all_route], fact residual[folded tag])
      show ?thesis by (rule exI[where x=u], fact pair)
    qed
  qed
  have routeB: "ri_all_sc_route G T (RIPPar F0 P) (ri_act_plug ?C ?B) d M" by (fact all_route[unfolded zeq])
  from ri_all_spectator_localize[OF routeB ctx bw local_origins] obtain C' ps where dc: "ri_act_wf G T C' H U"
    and addr: "ri_active_address C' = ri_active_address ?C" and disps: "distinct ps" and sp: "set ps = ri_all_positions F0"
    and sc: "ri_sc G T P (ri_act_plug C' ?B)"
    and hole_cuts: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug ?C B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C' B)" by (elim exE conjE)
  have local_sc: "ri_sc G T P (ri_act_plug C' (RIPPar (RIPVIn e x A) ?Q))"
    by (rule ri_sc.SCTrans, fact sc, rule ri_act_plug_sc, fact dc, rule ri_sc_route_forget, fact inner)
  have package: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
    ri_boundary_cuts G T (ri_act_plug ?C L) (ri_cpar_vsync_slots r js) Z \<and> Z = ri_act_plug ?C ?B \<and>
    ri_all_sc_route G T (RIPPar F0 P) Z d M \<and>
    ri_act_wf G T C' H U \<and> ri_active_address C' = ri_active_address ?C \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug ?C B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C' B)) \<and>
    ri_sc G T P (ri_act_plug C' (RIPPar (RIPVIn e x A) ?Q)) \<and>
    ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    by (rule conjI, fact cutF, rule conjI, fact ctx, rule conjI, fact prim, rule conjI, fact cut,
      rule conjI, fact zeq, rule conjI, fact all_route, rule conjI, fact dc, rule conjI, fact addr,
      rule conjI, fact disps, rule conjI, fact sp, rule conjI, fact hole_cuts, rule conjI, fact local_sc, fact post)
  show ?thesis by (rule exI[where x=F0], rule exI[where x=C'], rule exI[where x=Z], rule exI[where x=d],
    rule exI[where x=M], rule exI[where x=Packet], rule exI[where x=ps], rule exI[where x=q], fact package)
qed

end
