theory RI_Causal_Actual_VSync
  imports RI_Causal_Routed_Recombination
begin

section \<open>Causal Receive Names\<close>

(* Source theory: RI_Causal_Receive_Names (v1.1.0). Original body follows. *)

lemma ri_causal_update_image_diff:
  "(g(n := m) ` A) - {m} \<subseteq> g ` (A - {n})"
proof (rule subsetI)
  fix y assume y: "y \<in> (g(n := m) ` A) - {m}"
  from y obtain x where x: "x \<in> A" and eq: "y = (g(n := m)) x" and ne: "y \<noteq> m" by auto
  have xn: "x \<noteq> n" using eq ne by auto
  have im: "g x \<in> g ` (A - {n})" by (rule imageI, use x xn in auto)
  have e: "y = g x" using eq xn by simp
  show "y \<in> g ` (A - {n})" unfolding e by (fact im)
qed

text \<open>Value substitution introduces no names; a general simultaneous
substitution introduces only images of free names. Binder updates are
removed at the abstraction, without assuming injectivity of g.\<close>
lemma ri_causal_subst_names_subset:
  assumes h: "ri_proc_subst G T H U g s P Q"
  shows "ri_proc_names Q \<subseteq> g ` ri_proc_names P"
  using h
proof (induction rule: ri_proc_subst.induct)
  case PSZero
  show ?case by (simp add: ri_names_zero)
next
  case PSPar
  show ?case using PSPar.IH by (auto simp: ri_names_par)
next
  case PSRep
  show ?case using PSRep.IH by (simp only: ri_names_rep)
next
  case (PSNew G T H U g s a b K P P')
  have shrink: "ri_proc_names P' - {b} \<subseteq> (g(a := b) ` ri_proc_names P) - {b}"
    using PSNew.IH by blast
  show ?case unfolding ri_names_new by (rule subset_trans, fact shrink, rule ri_causal_update_image_diff)
next
  case (PSNIn G T H U g s a n m K P P')
  have shrink: "ri_proc_names P' - {m} \<subseteq> (g(n := m) ` ri_proc_names P) - {m}"
    using PSNIn.IH by blast
  have sub: "ri_proc_names P' - {m} \<subseteq> g ` (ri_proc_names P - {n})"
    by (rule subset_trans, fact shrink, rule ri_causal_update_image_diff)
  show ?case unfolding ri_names_nin image_Un image_insert image_empty using sub by blast
next
  case PSNOut
  show ?case by (simp add: ri_names_nout)
next
  case PSVIn
  show ?case using PSVIn.IH by (auto simp: ri_names_vin ri_input_names_support ri_names_mobility)
next
  case PSVOut
  show ?case by (simp add: ri_names_vout)
next
  case PSNGuard
  show ?case using PSNGuard.IH by (auto simp: ri_names_ng ri_ncond_names_rename)
next
  case PSVGuard
  show ?case using PSVGuard.IH by (simp only: ri_names_vg)
qed

lemma ri_causal_receive_names_subset:
  assumes prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
  shows "ri_proc_wf H U W" and "ri_proc_names W \<subseteq> ri_proc_names (RIPPar Packet (RIPVIn e x A))"
proof -
  note data = ri_prim_cert_vsync_data[OF prim]
  note graph = data[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  show "ri_proc_wf H U W" by (rule ri_proc_subst_target, fact graph)
  have names: "ri_proc_names W \<subseteq> ri_proc_names A"
    using ri_causal_subst_names_subset[OF graph] by simp
  show "ri_proc_names W \<subseteq> ri_proc_names (RIPPar Packet (RIPVIn e x A))"
    unfolding ri_names_par ri_names_vin using names by blast
qed


section \<open>Causal VSync Recombined\<close>

(* Source theory: RI_Causal_VSync_Recombined (v1.1.0). Original body follows. *)

theorem ri_cpar_vsync_local_source_recombined:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_sc G T (RIPPar F0 (ri_act_plug C' W)) V"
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
  have ww: "ri_proc_wf H U W" by (rule ri_causal_receive_names_subset(1), fact prim)
  have ns: "ri_proc_names W \<subseteq> ri_proc_names ?B"
    by (rule ri_causal_receive_names_subset(2), fact prim)
  have wc: "ri_all_cuts G T (ri_act_plug ?C W) (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C' W)"
    by (rule mp, rule hole_cuts[THEN spec], fact ww)
  have recombine: "ri_sc G T (RIPPar F0 (ri_act_plug C' W)) (ri_act_plug ?C W)"
    by (rule ri_all_spectator_terminal_recombine, fact routeB, fact ctx, fact bw,
      fact local_origins, fact disps, fact sp, fact ww, fact ns, fact wc)
  have terminal: "ri_sc G T (RIPPar F0 (ri_act_plug C' W)) V"
    by (rule ri_sc.SCTrans, fact recombine, rule ri_sc_route_forget, fact post)
  have package: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
    ri_boundary_cuts G T (ri_act_plug ?C L) (ri_cpar_vsync_slots r js) Z \<and> Z = ri_act_plug ?C ?B \<and>
    ri_all_sc_route G T (RIPPar F0 P) Z d M \<and>
    ri_act_wf G T C' H U \<and> ri_active_address C' = ri_active_address ?C \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug ?C B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C' B)) \<and>
    ri_sc G T P (ri_act_plug C' (RIPPar (RIPVIn e x A) ?Q)) \<and>
    ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r) \<and>
    ri_sc G T (RIPPar F0 (ri_act_plug C' W)) V"
    by (rule conjI, fact cutF, rule conjI, fact ctx, rule conjI, fact prim, rule conjI, fact cut,
      rule conjI, fact zeq, rule conjI, fact all_route, rule conjI, fact dc, rule conjI, fact addr,
      rule conjI, fact disps, rule conjI, fact sp, rule conjI, fact hole_cuts, rule conjI, fact local_sc, rule conjI, fact post, fact terminal)
  show ?thesis by (rule exI[where x=F0], rule exI[where x=C'], rule exI[where x=Z], rule exI[where x=d],
    rule exI[where x=M], rule exI[where x=Packet], rule exI[where x=ps], rule exI[where x=q], fact package)
qed


theorem ri_cpar_record_vsync_localized_demand_recombined:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
    and E :: "ri_role set set"
    and delta :: ri_demand
    and zs :: "ri_vvar list"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>n\<in>set js. n < length rs" and dis: "distinct js" and nonempty: "js \<noteq> []"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and left: "\<forall>n\<in>set js. \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    and right: "\<forall>n<length rs. n \<notin> set js \<longrightarrow> (\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j)"
    and inj: "inj_on z (ri_resources k e)" and fresh: "z ` ri_resources k e \<inter> insert x (dom U) = {}"
  defines "E \<equiv> set (map ((!) rs) js)"
    and "delta \<equiv> ri_demand_restrict (ri_canonical_demand k e z) (z ` set (map ((!) rs) js))"
    and "zs \<equiv> map z (map ((!) rs) js)"
  shows "\<exists>nu F0 C0 B Y0 Y1 Z d M ps q.
    ri_demand_ok G T delta \<and> ri_demand_assignment G T delta nu \<and>
    distinct zs \<and> set zs = dom delta \<and> dom delta \<noteq> {} \<and>
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_sc G T F (RIPPar (ri_demand_providers delta nu zs) F0) \<and>
    (\<forall>n\<in>set js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_all_sc_route G T (RIPPar F0 P) Z d M \<and>
    ri_act_wf G T C0 H U \<and> ri_active_address C0 = ri_active_address (ri_red_path r) \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug (ri_red_path r) B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_lts k G T P (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) (v \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) B Y1 \<and>
    ri_sc G T Y1 Y0 \<and> ri_sc G T Y0 (ri_act_plug C0 W) \<and>
    ri_sc G T (RIPPar F0 Y1) V"
proof -
  let ?C = "ri_red_path r"
  let ?origin = "\<lambda>n. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)"
  let ?is = "filter (\<lambda>a. a \<notin> E) rs"
  let ?Q = "ri_provider_list e v ?is :: 'd ri_proc"
  let ?eta = "v \<circ> inv_into (ri_resources k e) z"
  from ri_cpar_vsync_local_source_recombined[OF red leaf idx dis recv left right] obtain F0 C0 Z d M Packet ps q where
    cutF: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0"
    and prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and route: "ri_all_sc_route G T (RIPPar F0 P) Z d M"
    and ctx: "ri_act_wf G T C0 H U"
    and addr: "ri_active_address C0 = ri_active_address ?C"
    and disps: "distinct ps" and sp: "set ps = ri_all_positions F0"
    and hole_cuts: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug ?C B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)"
    and pre0: "ri_sc G T P (ri_act_plug C0 (RIPPar (RIPVIn e x A) ?Q))"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and terminal: "ri_sc G T (RIPPar F0 (ri_act_plug C0 W)) V"
    unfolding E_def by (elim exE conjE)
  note pdata = ri_prim_cert_vsync_data[OF prim]
  note en = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note pay = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note dim = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note receiver_fresh = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note graph = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have dr: "distinct rs" and sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by auto
  have sub: "E \<subseteq> ri_resources k e" unfolding E_def using idx sr by (auto intro: nth_mem)
  have nth_inj: "inj_on ((!) rs) (set js)"
    by (rule inj_on_subset, rule ri_boundary_nth_inj, fact dr, use idx in auto)
  have z_inj: "inj_on z E" by (rule inj_on_subset, fact inj, fact sub)
  have drs: "distinct (map ((!) rs) js)" using dis nth_inj by (simp add: distinct_map)
  have iz: "inj_on z (set (map ((!) rs) js))" by (fact z_inj[unfolded E_def])
  have dz: "distinct zs"
    by (unfold zs_def, subst distinct_map, rule conjI, fact drs, fact iz)
  have E_ne: "E \<noteq> {}" unfolding E_def using nonempty by simp
  have origin_eq: "ri_cpar_vsync_sources r js = map ?origin js"
    unfolding ri_cpar_vsync_sources_def ri_cpar_vsync_slots_def
    by (simp add: map_map comp_def ri_record_provider_origin_exact[OF red])
  have left_paths: "ri_cpar_left_paths (ri_cpar_vsync_sources r js) = map (tl \<circ> ?origin) js"
    unfolding origin_eq by (rule ri_causal_left_only_paths(2), fact left)
  have point: "\<And>n. n \<in> set js \<Longrightarrow> \<exists>w K. ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) w \<and>
    G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K w (v (rs ! n))"
  proof -
    fix n assume n: "n \<in> set js"
    have lt: "n < length rs" by (rule bspec, fact idx, fact n)
    from bspec[OF left n] obtain j where at: "?origin n = RIBLeft # j" by (elim exE)
    have pos: "tl (?origin n) = j" unfolding at by simp
    show "\<exists>w K. ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) w \<and>
      G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K w (v (rs ! n))"
      unfolding pos by (rule ri_cpar_record_cross_payload, fact red, fact leaf, fact lt, fact recv, fact at)
  qed
  let ?n = "inv_into (set js) ((!) rs)"
  let ?good = "\<lambda>a w. ri_public_output_at F (tl (?origin (?n a))) (ri_rho e a) w \<and>
    (\<exists>K. G (ri_rho e a) = Some (RIValueKind K) \<and> ri_value_eq T K w (v a))"
  let ?w = "\<lambda>a. SOME w. ?good a w"
  let ?nu = "?w \<circ> inv_into (ri_resources k e) z"
  have witness: "\<And>n. n \<in> set js \<Longrightarrow> ?good (rs ! n) (?w (rs ! n))"
  proof -
    fix n assume n: "n \<in> set js"
    have eq: "?n (rs ! n) = n" by (rule inv_into_f_f, fact nth_inj, fact n)
    from point[OF n] obtain w K where a: "ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) w"
      and d: "G (ri_rho e (rs ! n)) = Some (RIValueKind K)" and vq: "ri_value_eq T K w (v (rs ! n))" by (elim exE conjE)
    have ex: "\<exists>w. ?good (rs ! n) w" unfolding eq
      by (rule exI[where x=w], rule conjI, fact a, rule exI[where x=K], rule conjI, fact d, fact vq)
    show "?good (rs ! n) (?w (rs ! n))" by (rule someI_ex, fact ex)
  qed
  have typed: "\<And>a. a \<in> E \<Longrightarrow> \<exists>K. G (ri_rho e a) = Some (RIValueKind K) \<and> ri_value_eq T K (?w a) (v a)"
  proof -
    fix a assume a: "a \<in> E"
    from a obtain n where n: "n \<in> set js" and aeq: "a = rs ! n" unfolding E_def by auto
    show "\<exists>K. G (ri_rho e a) = Some (RIValueKind K) \<and> ri_value_eq T K (?w a) (v a)"
      unfolding aeq by (rule witness[OF n, THEN conjunct2])
  qed
  have TU: "T = U" by (rule ri_act_same_values, fact ctx)
  have delta_eq: "delta = ri_demand_restrict (ri_canonical_demand k e z) (z ` E)"
    unfolding delta_def E_def by (rule refl)
  note selected_rule = ri_causal_selected_indices[where E=E and z=z and k=k and e=e and x=x and U=U and T=T and G=G and w="?w" and v=v and delta=delta and nu="?nu" and eta="?eta"]
  (* Discharge the meta-quantified typing premise as a proof goal.
     Do not compose it with OF: that can leave a membership identity premise. *)
  have dom_eq: "dom delta = z ` E"
    by (rule selected_rule(1), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have ok: "ri_demand_ok G T delta"
    by (rule selected_rule(2), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have assignment: "ri_demand_assignment G T delta ?nu"
    by (rule selected_rule(3), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have assignment0: "ri_demand_assignment G T delta ?eta"
    by (rule selected_rule(4), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have dfresh: "dom delta \<inter> insert x (dom U) = {}"
    by (rule selected_rule(5), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have delta_at: "\<And>a. a \<in> E \<Longrightarrow> delta (z a) = Some (ri_rho e a)"
  proof -
    fix a assume mem: "a \<in> E"
    show "delta (z a) = Some (ri_rho e a)"
      by (rule selected_rule(6), fact sub, fact inj, fact fresh, fact TU,
        (rule typed; assumption), fact delta_eq, rule refl, rule refl, fact mem)
  qed
  have eta_at: "\<And>a. a \<in> E \<Longrightarrow> ?eta (z a) = v a"
  proof -
    fix a assume mem: "a \<in> E"
    show "?eta (z a) = v a"
      by (rule selected_rule(7), fact sub, fact inj, fact fresh, fact TU,
        (rule typed; assumption), fact delta_eq, rule refl, rule refl, fact mem)
  qed
  have assignment_eq: "\<And>y a K. delta y = Some a \<Longrightarrow>
    G a = Some (RIValueKind K) \<Longrightarrow> ri_value_eq T K (?nu y) (?eta y)"
  proof -
    fix y a K assume dy: "delta y = Some a" and dec: "G a = Some (RIValueKind K)"
    show "ri_value_eq T K (?nu y) (?eta y)"
      by (rule selected_rule(8), fact sub, fact inj, fact fresh, fact TU,
        (rule typed; assumption), fact delta_eq, rule refl, rule refl, fact dy, fact dec)
  qed
  have zs_image: "set zs = z ` E"
    by (simp only: zs_def E_def set_map)
  have sz: "set zs = dom delta" by (rule trans, fact zs_image, rule sym, fact dom_eq)
  have dne: "dom delta \<noteq> {}"
  proof
    assume empty_dom: "dom delta = {}"
    from E_ne obtain a where mem: "a \<in> E" by blast
    have im: "z a \<in> z ` E" by (rule imageI, fact mem)
    have dm: "z a \<in> dom delta" using im by (simp only: dom_eq)
    show False by (rule emptyE, fact dm[unfolded empty_dom])
  qed
  have actual: "\<forall>n\<in>set js. ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) (?nu (z (rs ! n))) \<and>
    (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (?nu (z (rs ! n))) (v (rs ! n)))"
  proof (rule ballI)
    fix n assume n: "n \<in> set js"
    have mem: "rs ! n \<in> E" unfolding E_def using n by simp
    have res: "rs ! n \<in> ri_resources k e" by (rule subsetD, fact sub, fact mem)
    have inv_z: "inv_into (ri_resources k e) z (z (rs ! n)) = rs ! n"
      by (rule inv_into_f_f, fact inj, fact res)
    have inverse: "?n (rs ! n) = n" by (rule inv_into_f_f, fact nth_inj, fact n)
    have chosen: "?good (rs ! n) (?w (rs ! n))" by (fact witness[OF n])
    show "ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) (?nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (?nu (z (rs ! n))) (v (rs ! n)))"
      using chosen by (simp only: comp_apply inv_z inverse)
  qed
  let ?entry = "\<lambda>n. (tl (?origin n), ri_rho e (rs ! n), ?nu (z (rs ! n)))"
  let ?entries = "map ?entry js"
  let ?make = "\<lambda>entry. (RIPVOut (fst (snd entry)) (snd (snd entry)) :: 'd ri_proc)"
  have paths: "map fst ?entries = ri_cpar_left_paths (ri_cpar_vsync_sources r js)"
    unfolding left_paths by (simp add: map_map comp_def)
  have cut: "ri_boundary_cuts G T F (map fst ?entries) F0" by (fact cutF[folded paths])
  have cd: "distinct (map fst ?entries)" by (rule ri_cpar_cuts_distinct[THEN conjunct1], fact cut)
  have labels: "\<forall>entry\<in>set ?entries. ri_public_output_at F (fst entry) (fst (snd entry)) (snd (snd entry))"
    using actual by auto
  have packet0: "ri_sc G T F (RIPPar (ri_test_list ?make ?entries) F0)"
    by (rule ri_cpar_public_packet_exposure, fact cut, fact cd, fact labels)
  have packet_eq: "(ri_test_list ?make ?entries :: 'd ri_proc) = ri_demand_providers delta ?nu zs"
    unfolding zs_def ri_demand_providers_def ri_causal_test_map
  proof (rule ri_causal_test_agree)
    fix n assume n: "n \<in> set js"
    have mem: "rs ! n \<in> E" unfolding E_def using n by simp
    have d: "delta (z (rs ! n)) = Some (ri_rho e (rs ! n))" by (rule delta_at, fact mem)
    show "(?make \<circ> ?entry) n = (((\<lambda>y. RIPVOut (the (delta y)) (?nu y)) \<circ> z) \<circ> (!) rs) n"
      by (simp add: comp_apply d)
  qed
  have packet: "ri_sc G T F (RIPPar (ri_demand_providers delta ?nu zs) F0)" by (fact packet0[unfolded packet_eq])
  have setI: "set ?is = ri_resources k e - E" unfolding sr[symmetric] by auto
  have complement: "ri_resources k e - set ?is = E" unfolding setI using sub by auto
  have proper: "set ?is \<subset> ri_resources k e" unfolding setI using sub E_ne by auto
  have di: "distinct ?is" using dr by simp
  note fin = ri_act_hole_finite[OF ctx]
  have qw: "ri_proc_wf H U ?Q"
    by (rule ri_provider_list_wf, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact pay, unfold setI, rule Diff_subset)
  have qsc: "ri_sc H U ?Q (RIPPar ?Q RIPZero)" by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact qw)
  have ww: "ri_proc_wf H U W" by (rule ri_proc_subst_target, fact graph)
  have post0: "ri_sc G T (ri_act_plug C0 (RIPPar W RIPZero)) (ri_act_plug C0 W)"
    by (rule ri_act_plug_sc, fact ctx, rule ri_sc_par_unit, fact ww)
  have demand_ex: "\<exists>B Y0. ri_lts k G T P (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?eta) B Y0 \<and> ri_sc G T Y0 (ri_act_plug C0 W)"
  proof (rule ri_boundary_exposed_path[where b=z and rs=rs and v=v and e=e and x=x and P=A and R=W and Q="?Q" and Q'="RIPZero"])
    show "ri_act_wf G T C0 H U" by (fact ctx)
    show "ri_demand_ok G T delta" by (fact ok)
    show "ri_demand_assignment G T delta ?eta" by (fact assignment0)
    show "ri_provider_enum k e rs" by (fact en)
    show "ri_payload_resources H U k e v" by (fact pay)
    show "ri_input_dim H e D" by (fact dim)
    show "x \<notin> dom U" by (fact receiver_fresh)
    show "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) A W" by (fact graph)
    show "distinct ?is" by (fact di)
    show "set ?is \<subset> ri_resources k e" by (fact proper)
    show "ri_sc H U ?Q (RIPPar (ri_provider_list e v ?is) RIPZero)" by (fact qsc)
    show "inj_on z (ri_resources k e - set ?is)" unfolding complement by (fact z_inj)
    show "z ` (ri_resources k e - set ?is) = dom delta" unfolding complement dom_eq by (rule refl)
    fix a assume a: "a \<in> ri_resources k e - set ?is"
    show "delta (z a) = Some (ri_rho e a)" by (rule delta_at, fact a[unfolded complement])
  next
    fix a assume a: "a \<in> ri_resources k e - set ?is"
    show "?eta (z a) = v a" by (rule eta_at, fact a[unfolded complement])
  next
    show "dom delta \<inter> insert x (dom U) = {}" by (fact dfresh)
    show "ri_sc G T P (ri_act_plug C0 (RIPPar (RIPVIn e x A) ?Q))" by (fact pre0)
    show "ri_sc G T (ri_act_plug C0 (RIPPar W RIPZero)) (ri_act_plug C0 W)" by (fact post0)
  qed
  from demand_ex obtain B Y0 where lts: "ri_lts k G T P (RIADemand delta) B"
    and g0: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?eta) B Y0"
    and s0: "ri_sc G T Y0 (ri_act_plug C0 W)" by (elim exE conjE)
  have replace_ex: "\<exists>Y1. ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?nu) B Y1 \<and> ri_sc G T Y1 Y0"
  proof (rule ri_boundary_demand_replace[where u="?eta" and v="?nu"])
    show "ri_demand_ok G T delta" by (fact ok)
    show "ri_demand_assignment G T delta ?nu" by (fact assignment)
    show "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?eta) B Y0" by (fact g0)
    fix y a K assume dy: "delta y = Some a" and dec: "G a = Some (RIValueKind K)"
    show "ri_value_eq T K (?nu y) (?eta y)" by (rule assignment_eq, fact dy, fact dec)
  qed
  from replace_ex obtain Y1 where g1: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?nu) B Y1"
    and s1: "ri_sc G T Y1 Y0" by (elim exE conjE)
  have fw: "ri_proc_wf G T F0" by (rule ri_boundary_cuts_typed, fact cutF)
  have local_end: "ri_sc G T Y1 (ri_act_plug C0 W)" by (rule ri_sc.SCTrans, fact s1, fact s0)
  have global_end: "ri_sc G T (RIPPar F0 Y1) V"
    by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact fw, fact local_end, fact terminal)
  have result_package: "
    ri_demand_ok G T delta \<and> ri_demand_assignment G T delta ?nu \<and>
    distinct zs \<and> set zs = dom delta \<and> dom delta \<noteq> {} \<and>
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_sc G T F (RIPPar (ri_demand_providers delta ?nu zs) F0) \<and>
    (\<forall>n\<in>set js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (?nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (?nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_all_sc_route G T (RIPPar F0 P) Z d M \<and>
    ri_act_wf G T C0 H U \<and> ri_active_address C0 = ri_active_address (ri_red_path r) \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug (ri_red_path r) B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_lts k G T P (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) (v \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?nu) B Y1 \<and>
    ri_sc G T Y1 Y0 \<and> ri_sc G T Y0 (ri_act_plug C0 W) \<and>
    ri_sc G T (RIPPar F0 Y1) V"
    by (rule conjI, fact ok, rule conjI, fact assignment, rule conjI, fact dz, rule conjI, fact sz,
    rule conjI, fact dne, rule conjI, fact cutF, rule conjI, fact packet, rule conjI, fact actual,
    rule conjI, fact route, rule conjI, fact ctx, rule conjI, fact addr,
    rule conjI, fact disps, rule conjI, fact sp, rule conjI, fact hole_cuts, rule conjI, fact post,
    rule conjI, fact lts, rule conjI, fact g0, rule conjI, fact g1, rule conjI, fact s1, rule conjI, fact s0, fact global_end)
  show ?thesis
    by (rule exI[where x="?nu"], rule exI[where x=F0], rule exI[where x=C0], rule exI[where x=B],
      rule exI[where x=Y0], rule exI[where x=Y1], rule exI[where x=Z],
      rule exI[where x=d], rule exI[where x=M], rule exI[where x=ps],
      rule exI[where x=q], fact result_package)
qed


section \<open>Causal Demand Abstraction\<close>

(* Source theory: RI_Causal_Demand_Abstraction (v1.1.0). Original body follows. *)

text \<open>Every concrete typed nonempty demand has a semantic presentation on
  the very same chart. The indices are unchanged, including multiple
  coordinates with the same reference.\<close>
lemma ri_causal_chart_decl_inverse:
  assumes c: "ri_chart_ok G H c" and at: "ri_chart_env G H c a = Some K"
  shows "\<exists>u. ri_realize_ref c u = a \<and> ri_ref_kind G H u = Some K"
proof -
  have mem: "a \<in> dom (ri_chart_env G H c)" using at by (auto simp: dom_def)
  have im: "a \<in> ri_realize_ref c ` ri_refs G H"
    by (rule mem[folded ri_chart_ref_image])
  from im obtain u where u: "u \<in> ri_refs G H" and eq: "a = ri_realize_ref c u" by (elim imageE)
  have dec: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u"
    by (rule ri_chart_ref_at, fact c, fact u)
  have kind: "ri_ref_kind G H u = Some K"
    by (rule trans, fact dec[symmetric], fact at[unfolded eq])
  show ?thesis by (rule exI[where x=u], rule conjI, fact eq[symmetric], fact kind)
qed

lemma ri_causal_abstract_demand:
  assumes c: "ri_chart_ok G H c"
    and ok: "ri_demand_ok (ri_chart_env G H c) T delta"
    and ne: "dom delta \<noteq> {}"
  shows "\<exists>d. ri_sem_demand_ok G H T d \<and> ri_realize_demand c d = delta"
proof -
  let ?ref = "\<lambda>a. SOME u. ri_realize_ref c u = a \<and> ri_ref_kind G H u = ri_chart_env G H c a"
  let ?d = "\<lambda>y. map_option ?ref (delta y)"
  have fin: "finite (dom delta)" and dis: "dom delta \<inter> dom T = {}"
    using ok unfolding ri_demand_ok_def by blast+
  have typed: "\<And>y a. delta y = Some a \<Longrightarrow> \<exists>D. ri_chart_env G H c a = Some (RIValueKind D)"
    using ok unfolding ri_demand_ok_def by blast
  have choose: "\<And>y a. delta y = Some a \<Longrightarrow>
    ri_realize_ref c (?ref a) = a \<and> ri_ref_kind G H (?ref a) = ri_chart_env G H c a"
  proof -
    fix y a assume dy: "delta y = Some a"
    from typed[OF dy] obtain D where dec: "ri_chart_env G H c a = Some (RIValueKind D)" by (elim exE)
    from ri_causal_chart_decl_inverse[OF c dec] obtain u where r: "ri_realize_ref c u = a"
      and knd: "ri_ref_kind G H u = Some (RIValueKind D)" by (elim exE conjE)
    have w: "ri_realize_ref c u = a \<and> ri_ref_kind G H u = ri_chart_env G H c a"
      by (rule conjI, fact r, rule trans, fact knd, fact dec[symmetric])
    have ex: "\<exists>u. ri_realize_ref c u = a \<and> ri_ref_kind G H u = ri_chart_env G H c a"
      by (rule exI[where x=u], fact w)
    show "ri_realize_ref c (?ref a) = a \<and> ri_ref_kind G H (?ref a) = ri_chart_env G H c a"
      by (rule someI_ex, fact ex)
  qed
  have eq: "ri_realize_demand c ?d = delta"
  proof (rule ext)
    fix y
    show "ri_realize_demand c ?d y = delta y"
    proof (cases "delta y")
      case None
      show ?thesis unfolding ri_realize_demand_def None by simp
    next
      case (Some a)
      have r: "ri_realize_ref c (?ref a) = a" by (rule choose[THEN conjunct1], fact Some)
      show ?thesis unfolding ri_realize_demand_def Some by (simp add: r)
    qed
  qed
  have dom_eq: "dom ?d = dom delta" by (rule trans, rule sym, rule ri_realize_demand_dom[where c=c], rule arg_cong[where f=dom], fact eq)
  have decl: "\<forall>y u. ?d y = Some u \<longrightarrow> (\<exists>D. ri_ref_kind G H u = Some (RIValueKind D))"
  proof (intro allI impI)
    fix y u assume row: "?d y = Some u"
    from row obtain a where dy: "delta y = Some a" and ue: "u = ?ref a" by (cases "delta y") auto
    from typed[OF dy] obtain D where dec: "ri_chart_env G H c a = Some (RIValueKind D)" by (elim exE)
    have ref_dec: "ri_ref_kind G H (?ref a) = ri_chart_env G H c a" by (rule choose[THEN conjunct2], fact dy)
    show "\<exists>D. ri_ref_kind G H u = Some (RIValueKind D)" unfolding ue
      by (rule exI[where x=D], rule trans, fact ref_dec, fact dec)
  qed
  have good: "ri_sem_demand_ok G H T ?d" unfolding ri_sem_demand_ok_def dom_eq
    by (rule conjI, fact fin, rule conjI, fact dis, rule conjI, fact ne, fact decl)
  show ?thesis by (rule exI[where x="?d"], rule conjI, fact good, fact eq)
qed

text \<open>Lift the actual indexed receive graph, not a replacement
  graph obtained from an independently chosen semantic residual.\<close>
lemma ri_causal_semantic_demand_receive:
  assumes cp: "ri_config_rep G H T c P"
    and ok: "ri_demand_ok (ri_chart_env G H c) T delta" and ne: "dom delta \<noteq> {}"
    and pay: "ri_demand_assignment (ri_chart_env G H c) T delta nu"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIADemand delta) B"
    and graph: "ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T delta)
      (ri_chart_env G H c) T id (ri_demand_subst (dom delta) nu) B Y"
  shows "\<exists>d. ri_sem_demand_ok G H T d \<and> ri_realize_demand c d = delta \<and>
    dom d = dom delta \<and> ri_sem_supply_ok G H T d nu \<and>
    ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d
      (ri_config_class G H (ri_sem_demand_target G H T d) c B) \<and>
    ri_sem_discharge G H T d nu (ri_config_class G H (ri_sem_demand_target G H T d) c B)
      (ri_config_class G H T c Y) \<and> ri_config_rep G H T c Y"
proof -
  have chart: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact cp)
  have world: "ri_world_wf G H T" by (rule ri_config_rep_world, fact cp)
  from ri_causal_abstract_demand[OF chart ok ne] obtain d where sem: "ri_sem_demand_ok G H T d"
    and real: "ri_realize_demand c d = delta" by (elim exE conjE)
  have dom_eq: "dom d = dom delta" by (rule trans, rule sym, rule ri_realize_demand_dom[where c=c], rule arg_cong[where f=dom], fact real)
  have sem_pay: "ri_sem_supply_ok G H T d nu"
    by (rule ri_sem_supply_realize[THEN iffD2], fact chart, fact sem, fact pay[folded real])
  have lts: "ri_lts k (ri_chart_env G H c) T P (RIADemand (ri_realize_demand c d)) B"
    by (simp only: real, fact step)
  let ?C = "ri_config_class G H (ri_sem_demand_target G H T d) c B"
  have sem_step: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d ?C"
    by (rule ri_sem_demand_class_step_rep[THEN iffD2], fact cp, fact sem,
      rule exI[where x=B], rule conjI, fact lts, rule refl)
  have target: "ri_demand_target (ri_chart_env G H c) T delta = ri_sem_demand_target G H T d"
    by (rule ri_sem_demand_target_realize[OF chart sem, unfolded real])
  have raw: "ri_sem_discharge_raw G H T d nu c B Y" unfolding ri_sem_discharge_raw_def dom_eq
    by (fact graph[unfolded target])
  have rep: "ri_dres_rep G H T d c B" unfolding ri_dres_rep_def
    by (rule conjI, fact sem, rule ri_sem_demand_endpoint, fact cp, fact sem, fact lts)
  have recv: "ri_sem_discharge G H T d nu ?C (ri_config_class G H T c Y)"
    by (rule ri_sem_dischargeI, fact world, fact sem_pay, fact rep, fact raw)
  have cy: "ri_config_rep G H T c Y" by (rule ri_sem_discharge_raw_endpoint, fact world, fact rep, fact raw)
  show ?thesis by (rule exI[where x=d], rule conjI, fact sem, rule conjI, fact real, rule conjI, fact dom_eq,
      rule conjI, fact sem_pay, rule conjI, fact sem_step, rule conjI, fact recv, fact cy)
qed


section \<open>Causal Actual Value Matching\<close>

(* Source theory: RI_Causal_Actual_Value_Matching (v1.1.0). Original body follows. *)

text \<open>One actual supplied demand, with its original terminal SC.
  Invoke the child's VIn field on that residual. The defender is the
  actual finite Tau path required by VIn, not a weak demand transition.
  A zero-length defender path is permitted and SC is not counted as Tau.\<close>
lemma ri_cpar_actual_demand_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P"
    and cq: "ri_config_rep G H T c Q"
    and ok: "ri_demand_ok (ri_chart_env G H c) T delta"
    and pay: "ri_demand_assignment (ri_chart_env G H c) T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (ri_demand_providers delta nu zs) S)"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIADemand delta) B"
    and graph: "ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T delta)
      (ri_chart_env G H c) T id (ri_demand_subst (dom delta) nu) B Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V"
    and field: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>d Q'. ri_sem_demand_ok G H T d \<and> ri_realize_demand c d = delta \<and>
    ri_sem_supply_ok G H T d nu \<and>
    ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d
      (ri_config_class G H (ri_sem_demand_target G H T d) c B) \<and>
    ri_sem_discharge G H T d nu (ri_config_class G H (ri_sem_demand_target G H T d) c B)
      (ri_config_class G H T c Y) \<and>
    ri_red_star k (ri_chart_env G H c) T (RIPPar (ri_demand_providers delta nu zs) Q) Q' \<and>
    R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar S Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar S Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?Packet = "ri_demand_providers delta nu zs :: 'd ri_proc"
  let ?Y = "ri_config_class G H T c Y"
  from ri_causal_semantic_demand_receive[OF cp ok ne pay step graph] obtain d where
    sem: "ri_sem_demand_ok G H T d" and real: "ri_realize_demand c d = delta"
    and dom_eq: "dom d = dom delta" and supply_ok: "ri_sem_supply_ok G H T d nu"
    and input: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d
      (ri_config_class G H (ri_sem_demand_target G H T d) c B)"
    and recv: "ri_sem_discharge G H T d nu (ri_config_class G H (ri_sem_demand_target G H T d) c B) ?Y"
    and cy: "ri_config_rep G H T c Y" by (elim exE conjE)
  let ?C = "ri_config_class G H (ri_sem_demand_target G H T d) c B"
  have enum: "set zs = dom d" by (rule trans, fact sz, fact dom_eq[symmetric])
  have parts: "ri_proc_wf ?G T ?Packet \<and> ri_proc_wf ?G T S"
    by (rule ri_completion_wf_par_components, rule ri_sc_target, fact exposed)
  have cs: "ri_config_rep G H T c S" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cf, rule conjI, rule ri_config_rep_chart, fact cf, fact parts[THEN conjunct2])
  have co: "ri_config_rep G H T c ?Packet" unfolding ri_config_rep_def
    by (rule conjI, rule ri_config_rep_world, fact cf, rule conjI, rule ri_config_rep_chart, fact cf, fact parts[THEN conjunct1])
  have ex: "\<exists>A0 C0 Z. ri_sem_discharge G H T d nu ?C A0 \<and>
    ri_demand_challenge G H T d nu (ri_config_class G H T c Q) C0 \<and>
    ri_sem_tau_star k G H T C0 Z \<and> R G H T A0 Z"
    using field input supply_ok unfolding ri_nwss_vin_at_def by blast
  from ex obtain A0 C0 Z where recv0: "ri_sem_discharge G H T d nu ?C A0"
    and challenge: "ri_demand_challenge G H T d nu (ri_config_class G H T c Q) C0"
    and run: "ri_sem_tau_star k G H T C0 Z" and rel: "R G H T A0 Z" by (elim exE conjE)
  have ae: "A0 = ?Y" by (rule ri_sem_discharge_unique, fact recv0, fact recv)
  have ce0: "C0 = ri_config_class G H T c (RIPPar (ri_demand_providers (ri_realize_demand c d) nu zs) Q)"
    by (rule ri_demand_challenge_rep, fact challenge, fact cq, rule refl, fact dz, fact enum)
  have ce: "C0 = ri_config_class G H T c (RIPPar ?Packet Q)" by (fact ce0[unfolded real])
  have packet_q: "ri_config_rep G H T c (RIPPar ?Packet Q)" by (rule ri_cpar_rep, fact co, fact cq)
  have rex: "\<exists>Q'. ri_red_star k ?G T (RIPPar ?Packet Q) Q' \<and> Z = ri_config_class G H T c Q'"
    by (rule ri_sem_tau_star_rep[THEN iffD1], fact packet_q, fact run[unfolded ce])
  from rex obtain Q' where raw: "ri_red_star k ?G T (RIPPar ?Packet Q) Q'"
    and ze: "Z = ri_config_class G H T c Q'" by (elim exE conjE)
  have cq': "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact packet_q, fact raw)
  have related: "R G H T ?Y (ri_config_class G H T c Q')" by (fact rel[unfolded ae ze])
  have pre: "ri_sc ?G T (RIPPar F Q) (RIPPar S (RIPPar ?Packet Q))"
    by (rule ri_cpar_selected_source, fact exposed, rule ri_config_rep_proc, fact cq)
  have source_eq: "ri_config_class G H T c (RIPPar F Q) = ri_config_class G H T c (RIPPar S (RIPPar ?Packet Q))"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cq, fact pre)
  have lifted: "ri_red_star k ?G T (RIPPar S (RIPPar ?Packet Q)) (RIPPar S Q')"
    by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cs, fact raw)
  have defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar S Q'))"
    unfolding source_eq by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cs, fact packet_q, fact lifted)
  have te: "ri_config_class G H T c (RIPPar S Y) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, fact cy, fact terminal)
  have rel0: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S Y)) (ri_config_class G H T c (RIPPar S Q'))"
    by (rule ri_cpar_imageI, fact cs, fact cy, fact cq', fact related)
  have rel_end: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar S Q'))"
    by (fact rel0[unfolded te])
  show ?thesis by (rule exI[where x=d], rule exI[where x=Q'], rule conjI, fact sem, rule conjI, fact real,
      rule conjI, fact supply_ok, rule conjI, fact input, rule conjI, fact recv, rule conjI, fact raw,
      rule conjI, fact related, rule conjI, fact defender, fact rel_end)
qed


section \<open>Causal Actual VSync\<close>

(* Source theory: RI_Causal_Actual_VSync (v1.1.0). Original body follows. *)

text \<open>Actual right-receiver mixed V-Sync. The selected list is the
  complete list of LEFT-origin providers of the supplied reduction record.
  Fresh resource indices are constructed; no public-provider or
  packet-presentation hypothesis is imposed.\<close>
theorem ri_cpar_actual_vsync_right:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and cross: "ri_causal_external_indices r rs \<noteq> []"
    and field: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>z delta zs nu F0 B Y d Q'.
    inj_on z (ri_resources k e) \<and> z ` ri_resources k e \<inter> insert x (dom U) = {} \<and>
    delta = ri_demand_restrict (ri_canonical_demand k e z) (z ` set (map ((!) rs) (ri_causal_external_indices r rs))) \<and>
    zs = map z (map ((!) rs) (ri_causal_external_indices r rs)) \<and>
    distinct zs \<and> set zs = dom delta \<and> dom delta \<noteq> {} \<and>
    ri_boundary_cuts (ri_chart_env G H c) T F (ri_cpar_left_paths (ri_cpar_vsync_sources r (ri_causal_external_indices r rs))) F0 \<and>
    ri_sc (ri_chart_env G H c) T F (RIPPar (ri_demand_providers delta nu zs) F0) \<and>
    (\<forall>n\<in>set (ri_causal_external_indices r rs). ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ri_chart_env G H c (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_lts k (ri_chart_env G H c) T P (RIADemand delta) B \<and>
    ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T delta)
      (ri_chart_env G H c) T id (ri_demand_subst (dom delta) nu) B Y \<and>
    ri_sc (ri_chart_env G H c) T (RIPPar F0 Y) V \<and>
    ri_sem_demand_ok G H T d \<and> ri_realize_demand c d = delta \<and> ri_sem_supply_ok G H T d nu \<and>
    ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d
      (ri_config_class G H (ri_sem_demand_target G H T d) c B) \<and>
    ri_sem_discharge G H T d nu (ri_config_class G H (ri_sem_demand_target G H T d) c B)
      (ri_config_class G H T c Y) \<and>
    ri_red_star k (ri_chart_env G H c) T (RIPPar (ri_demand_providers delta nu zs) Q) Q' \<and>
    R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F0 Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F0 Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?js = "ri_causal_external_indices r rs"
  have idx: "\<forall>n\<in>set ?js. n < length rs" by (rule ri_causal_external_indices_valid(2))
  have dis: "distinct ?js" by (rule ri_causal_external_indices_valid(1))
  have left: "\<forall>n\<in>set ?js. \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    by (rule ri_causal_external_indices_valid(3))
  have right: "\<forall>n<length rs. n \<notin> set ?js \<longrightarrow> (\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j)"
    by (rule ri_causal_external_indices_cover, fact red, fact leaf)
  from ri_causal_record_fresh_coordinates[OF red leaf] obtain z where
    inj: "inj_on z (ri_resources k e)" and fresh: "z ` ri_resources k e \<inter> insert x (dom U) = {}" by (elim exE conjE)
  let ?E = "set (map ((!) rs) ?js)"
  let ?delta = "ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E)"
  let ?zs = "map z (map ((!) rs) ?js)"
  have assembled: "\<exists>nu F0 C0 B Y0 Y1 Z d M ps q.
    ri_demand_ok ?G T ?delta \<and> ri_demand_assignment ?G T ?delta nu \<and>
    distinct ?zs \<and> set ?zs = dom ?delta \<and> dom ?delta \<noteq> {} \<and>
    ri_boundary_cuts ?G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r ?js)) F0 \<and>
    ri_sc ?G T F (RIPPar (ri_demand_providers ?delta nu ?zs) F0) \<and>
    (\<forall>n\<in>set ?js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_all_sc_route ?G T (RIPPar F0 P) Z d M \<and>
    ri_act_wf ?G T C0 J U \<and> ri_active_address C0 = ri_active_address (ri_red_path r) \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf J U B \<longrightarrow> ri_all_cuts ?G T (ri_act_plug (ri_red_path r) B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)) \<and>
    ri_sc_route ?G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_lts k ?G T P (RIADemand ?delta) B \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) (v \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y1 \<and>
    ri_sc ?G T Y1 Y0 \<and> ri_sc ?G T Y0 (ri_act_plug C0 W) \<and>
    ri_sc ?G T (RIPPar F0 Y1) V"
    by (rule ri_cpar_record_vsync_localized_demand_recombined[OF red leaf idx dis cross recv left right inj fresh]; (rule reflexive | rule refl))
  from assembled obtain nu F0 C0 B Y0 Y Z d M ps q where
    ok: "ri_demand_ok ?G T ?delta" and pay: "ri_demand_assignment ?G T ?delta nu"
    and dz: "distinct ?zs" and sz: "set ?zs = dom ?delta" and ne: "dom ?delta \<noteq> {}"
    and cut: "ri_boundary_cuts ?G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r ?js)) F0"
    and exposed: "ri_sc ?G T F (RIPPar (ri_demand_providers ?delta nu ?zs) F0)"
    and payload: "\<forall>n\<in>set ?js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))"
    and step: "ri_lts k ?G T P (RIADemand ?delta) B"
    and graph: "ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y"
    and terminal: "ri_sc ?G T (RIPPar F0 Y) V" by (elim exE conjE)
  from ri_cpar_actual_demand_match[OF cf cp cq ok pay dz sz ne exposed step graph terminal field] obtain sem Q' where
    good: "ri_sem_demand_ok G H T sem" and real: "ri_realize_demand c sem = ?delta"
    and supply_ok: "ri_sem_supply_ok G H T sem nu"
    and input: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) sem
      (ri_config_class G H (ri_sem_demand_target G H T sem) c B)"
    and discharge: "ri_sem_discharge G H T sem nu (ri_config_class G H (ri_sem_demand_target G H T sem) c B) (ri_config_class G H T c Y)"
    and raw: "ri_red_star k ?G T (RIPPar (ri_demand_providers ?delta nu ?zs) Q) Q'"
    and related: "R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q')"
    and defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F0 Q'))"
    and rel_end: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F0 Q'))" by (elim exE conjE)
  have package: "inj_on z (ri_resources k e) \<and> z ` ri_resources k e \<inter> insert x (dom U) = {} \<and>
    ?delta = ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E) \<and> ?zs = map z (map ((!) rs) ?js) \<and>
    distinct ?zs \<and> set ?zs = dom ?delta \<and> dom ?delta \<noteq> {} \<and>
    ri_boundary_cuts ?G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r ?js)) F0 \<and>
    ri_sc ?G T F (RIPPar (ri_demand_providers ?delta nu ?zs) F0) \<and>
    (\<forall>n\<in>set ?js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_lts k ?G T P (RIADemand ?delta) B \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y \<and>
    ri_sc ?G T (RIPPar F0 Y) V \<and>
    ri_sem_demand_ok G H T sem \<and> ri_realize_demand c sem = ?delta \<and> ri_sem_supply_ok G H T sem nu \<and>
    ri_sem_demand_class_step k G H T (ri_config_class G H T c P) sem (ri_config_class G H (ri_sem_demand_target G H T sem) c B) \<and>
    ri_sem_discharge G H T sem nu (ri_config_class G H (ri_sem_demand_target G H T sem) c B) (ri_config_class G H T c Y) \<and>
    ri_red_star k ?G T (RIPPar (ri_demand_providers ?delta nu ?zs) Q) Q' \<and>
    R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F0 Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F0 Q'))"
    by (rule conjI, fact inj, rule conjI, fact fresh, rule conjI, rule refl, rule conjI, rule refl,
      rule conjI, fact dz, rule conjI, fact sz, rule conjI, fact ne, rule conjI, fact cut,
      rule conjI, fact exposed, rule conjI, fact payload, rule conjI, fact step, rule conjI, fact graph, rule conjI, fact terminal,
      rule conjI, fact good, rule conjI, fact real, rule conjI, fact supply_ok, rule conjI, fact input,
      rule conjI, fact discharge, rule conjI, fact raw, rule conjI, fact related, rule conjI, fact defender, fact rel_end)
  show ?thesis by (rule exI[where x=z], rule exI[where x="?delta"], rule exI[where x="?zs"], rule exI[where x=nu],
    rule exI[where x=F0], rule exI[where x=B], rule exI[where x=Y], rule exI[where x=sem], rule exI[where x=Q'], fact package)
qed

end
