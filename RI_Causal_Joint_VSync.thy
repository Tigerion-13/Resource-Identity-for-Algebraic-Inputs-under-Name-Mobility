theory RI_Causal_Joint_VSync
  imports RI_Causal_Joint_Normalization
begin

theorem ri_cpar_joint_route_pullback_cuts:
  fixes G :: "'d::fs ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar F P) X c M"
    and dis: "distinct js" and sub: "set js \<subseteq> ri_output_positions X"
  shows "\<exists>A B Z d.
    ri_boundary_cuts G T F (ri_cpar_left_paths (map (ri_route_at (converse M)) js)) A \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (map (ri_route_at (converse M)) js)) B \<and>
    ri_boundary_cuts G T X js Z \<and>
    ri_sc_route G T (RIPPar A B) Z d
      (M - set (map (\<lambda>j. (ri_route_at (converse M) j,j)) js)) \<and> ri_prefix_agree c d"
proof -
  let ?f = "ri_route_at (converse M)"
  let ?ps = "map (\<lambda>j. (?f j,j)) js"
  have bij: "ri_route_bij (ri_output_positions (RIPPar F P)) (ri_output_positions X) M"
    by (rule ri_sc_route_bij, fact route)
  have inj: "inj_on (\<lambda>j. (?f j,j)) (set js)" by (rule inj_onI) simp
  have dp: "distinct ?ps" using dis inj by (simp add: distinct_map)
  have sp: "set ?ps \<subseteq> M"
  proof (rule subsetI)
    fix pair assume mem: "pair \<in> set ?ps"
    from mem obtain j where j: "j \<in> set js" and eq: "pair = (?f j,j)" by auto
    have pos: "j \<in> ri_output_positions X" by (rule subsetD, fact sub, fact j)
    show "pair \<in> M" unfolding eq by (rule ri_cpar_route_inverse_pair, fact bij, fact pos)
  qed
  have ex: "\<exists>U Z d. ri_boundary_cuts G T (RIPPar F P) (map fst ?ps) U \<and>
    ri_boundary_cuts G T X (map snd ?ps) Z \<and> ri_sc_route G T U Z d (M - set ?ps) \<and> ri_prefix_agree c d"
    by (rule ri_sc_route_joint_cuts_exists, fact route, fact dp, fact sp)
  from ex obtain U Z d where l: "ri_boundary_cuts G T (RIPPar F P) (map fst ?ps) U"
    and r: "ri_boundary_cuts G T X (map snd ?ps) Z" and sc: "ri_sc_route G T U Z d (M - set ?ps)" and keep: "ri_prefix_agree c d"
    by (elim exE conjE)
  have fst_eq: "map fst ?ps = map ?f js" by (simp add: map_map comp_def)
  have snd_eq: "map snd ?ps = js" by (simp add: map_map comp_def)
  have lc: "ri_boundary_cuts G T (RIPPar F P) (map ?f js) U" by (fact l[unfolded fst_eq])
  have rc: "ri_boundary_cuts G T X js Z" by (fact r[unfolded snd_eq])
  from ri_cpar_cuts_invert[OF lc] obtain A B where
    a: "ri_boundary_cuts G T F (ri_cpar_left_paths (map ?f js)) A"
    and b: "ri_boundary_cuts G T P (ri_cpar_right_paths (map ?f js)) B"
    and eq: "U = RIPPar A B" by (elim exE conjE)
  have res: "ri_sc_route G T (RIPPar A B) Z d (M - set ?ps)" by (fact sc[unfolded eq])
  show ?thesis by (rule exI[where x=A], rule exI[where x=B], rule exI[where x=Z], rule exI[where x=d],
      rule conjI, fact a, rule conjI, fact b, rule conjI, fact rc, rule conjI, fact res, fact keep)
qed

theorem ri_cpar_record_vsync_joint_partition:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct js"
  shows "\<exists>F0 P0 Z d q.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r js) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) \<and>
    ri_sc G T Z (ri_act_plug (ri_red_path r)
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs)))) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    (\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r) \<and>
    (\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r)"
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
  have leaf_ex: "\<exists>Z0. ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z0 \<and>
    ri_sc G T Z0 (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain))"
    unfolding src_eq ri_cpar_vsync_slots_def
    by (rule ri_boundary_leaf_cuts, fact ctx, fact en, fact pay, fact vin, fact idx, fact dj)
  from leaf_ex obtain Z0 where cut0: "ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z0"
    and sc0: "ri_sc G T Z0 (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain))" by (elim exE conjE)
  have eq: "Z0 = Z" by (rule ri_boundary_cuts_unique, fact cut0, fact cut)
  have res: "ri_sc G T Z (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?remain))" by (fact sc0[unfolded eq])
  have endpoint: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)" by (fact post[unfolded dst_eq])
  have all_keep: "\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r"
  proof (intro allI impI)
    fix t assume tag: "t \<noteq> RITagVOut"
    have a: "ri_prefix_route t d = ri_prefix_route t c"
      by (rule ri_prefix_agree_at, fact keep, fact tag)
    have b: "ri_prefix_route t c = ri_red_prefix_pre t r" by (rule spec, fact pa)
    show "ri_prefix_route t d = ri_red_prefix_pre t r" by (rule trans, fact a, fact b)
  qed
  show ?thesis by (rule exI[where x=F0], rule exI[where x=P0], rule exI[where x=Z], rule exI[where x=d],
      rule exI[where x=q], rule conjI, fact f, rule conjI, fact p, rule conjI, fact cut,
      rule conjI, fact sc, rule conjI, fact res, rule conjI, fact endpoint, rule conjI, fact all_keep, fact qa)
qed

text \<open>Use the full enumeration: every consumed occurrence is
pulled back to its original owner. The remaining primitive-side term
is the still-unfired input, with a zero provider list. The receive
continuation and actual post-route are preserved separately.\<close>
corollary ri_cpar_record_vsync_joint_all_providers:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
  shows "\<exists>F0 P0 Z d q.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r [0..<length rs])) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r [0..<length rs])) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r [0..<length rs]) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r [0..<length rs])) \<and>
    ri_sc G T Z (ri_act_plug (ri_red_path r) (RIPPar (RIPVIn e x A) RIPZero)) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    (\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r) \<and>
    (\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r)"
proof -
  have idx: "\<forall>i\<in>set [0..<length rs]. i < length rs" by simp
  have dis: "distinct [0..<length rs]" by simp
  note parts = ri_cpar_record_vsync_joint_partition[OF red leaf idx dis]
  have all: "map ((!) rs) [0..<length rs] = rs" by (rule ri_boundary_nth_enum)
  have empty: "filter (\<lambda>a. a \<notin> set rs) rs = []" by (rule ri_boundary_filter_none, rule subset_refl)
  show ?thesis by (fact parts[unfolded all empty ri_provider_list.simps])
qed


text \<open>The unique source of the actual receiver in the residual
  certificate is the original receiver, not an equal-looking prefix.
  The premise on d is produced by the joint partition theorem.\<close>
lemma ri_cpar_joint_receiver_pair:
  fixes G :: "'d::fs ri_nctx" and d :: "'d ri_sc_record"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and keep: "\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r"
  shows "(ri_record_prefix_origin r RITagVIn [RIBRight],
      ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_prefix_route RITagVIn d"
    and "\<exists>!j. (j,ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_prefix_route RITagVIn d"
proof -
  have sel: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  have ne: "RITagVIn \<noteq> RITagVOut" by simp
  have imp: "RITagVIn \<noteq> RITagVOut \<longrightarrow> ri_prefix_route RITagVIn d = ri_red_prefix_pre RITagVIn r"
    by (rule spec, fact keep)
  have eq: "ri_prefix_route RITagVIn d = ri_red_prefix_pre RITagVIn r"
    by (rule mp, fact imp, fact ne)
  show "(ri_record_prefix_origin r RITagVIn [RIBRight],
      ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_prefix_route RITagVIn d"
    unfolding eq by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact sel)
  show "\<exists>!j. (j,ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_prefix_route RITagVIn d"
    unfolding eq by (rule ri_record_prefix_slot_pair(2), fact red, fact leaf, fact sel)
qed

end
