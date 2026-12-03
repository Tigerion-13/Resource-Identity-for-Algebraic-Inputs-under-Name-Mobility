theory RI_Causal_VSync_Provenance
  imports RI_Causal_Parallel_Cuts
begin

text \<open>Pull back the actual primitive slots of a fixed original-rule
V-Sync reduction. The original reduction record determines both routes,
its active context, the local input and the resource enumeration.
The selected indices may be any subset of that enumeration, in any
order. In particular no external-packet exposure is assumed.\<close>

definition ri_cpar_vsync_slots where
  "ri_cpar_vsync_slots r js = map (ri_vsync_slot (ri_red_path r)) js"

definition ri_cpar_vsync_sources where
  "ri_cpar_vsync_sources r js = map (ri_route_at (converse (ri_red_pre_route r))) (ri_cpar_vsync_slots r js)"

definition ri_cpar_vsync_pairs where
  "ri_cpar_vsync_pairs r js = map (\<lambda>j. (ri_route_at (converse (ri_red_pre_route r)) j,j)) (ri_cpar_vsync_slots r js)"

text \<open>Individual source coordinates are unique even if two provider
terms have the same subject and payload. This is an exhaustive split
of V-Sync provider occurrences between the two original operands.\<close>
lemma ri_cpar_record_vsync_slot_owner:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "i < length rs"
  shows "\<exists>!j. (j,ri_vsync_slot (ri_red_path r) i) \<in> ri_red_pre_route r"
    and "(\<exists>j. ri_route_at (converse (ri_red_pre_route r)) (ri_vsync_slot (ri_red_path r) i) = RIBLeft # j \<and> j \<in> ri_output_positions F) \<or>
         (\<exists>j. ri_route_at (converse (ri_red_pre_route r)) (ri_vsync_slot (ri_red_path r) i) = RIBRight # j \<and> j \<in> ri_output_positions P)"
proof -
  let ?C = "ri_red_path r"
  let ?M = "ri_red_pre_route r"
  let ?j = "ri_vsync_slot ?C i"
  have ex: "\<exists>c d. ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
      ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c ?M \<and>
      ri_sc_route G T (ri_act_plug ?C R) V d (ri_red_post_route r)"
    by (rule ri_red_cert_normalize_fixed_leaf, fact red, fact leaf)
  from ex obtain c d where prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and pre: "ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c ?M"
    by (elim exE conjE)
  have src_eq: "L = RIPPar (ri_provider_list e v rs) (RIPVIn e x A)"
    by (rule ri_prim_cert_vsync_data[THEN conjunct1], fact prim)
  have at: "?j \<in> ri_output_positions (ri_act_plug ?C L)"
    unfolding src_eq by (rule ri_vsync_slot_member, fact idx)
  have bij: "ri_route_bij (ri_output_positions (RIPPar F P)) (ri_output_positions (ri_act_plug ?C L)) ?M"
    by (rule ri_sc_route_bij, fact pre)
  have pair: "(ri_route_at (converse ?M) ?j,?j) \<in> ?M"
    by (rule ri_cpar_route_inverse_pair, fact bij, fact at)
  show "\<exists>!j. (j,?j) \<in> ?M"
  proof (rule ex1I[where a="ri_route_at (converse ?M) ?j"])
    show "(ri_route_at (converse ?M) ?j,?j) \<in> ?M" by (fact pair)
    fix h assume hp: "(h,?j) \<in> ?M"
    show "h = ri_route_at (converse ?M) ?j"
      by (rule ri_cpar_route_inverse_unique, fact bij, fact at, fact hp)
  qed
  have dom_mem: "ri_route_at (converse ?M) ?j \<in> Domain ?M" by (rule DomainI, fact pair)
  have pos: "ri_route_at (converse ?M) ?j \<in> ri_output_positions (RIPPar F P)"
    by (fact dom_mem[unfolded ri_route_bij_parts(1)[OF bij]])
  show "(\<exists>j. ri_route_at (converse ?M) ?j = RIBLeft # j \<and> j \<in> ri_output_positions F) \<or>
        (\<exists>j. ri_route_at (converse ?M) ?j = RIBRight # j \<and> j \<in> ri_output_positions P)"
    by (rule ri_cpar_output_position_partition, fact pos)
qed

text \<open>Exact residual square for an arbitrary subset of consumed
providers. The input is deliberately NOT cut here. The remaining
primitive-side enumeration is the actual filtered resource list, not
a fresh enumeration of output subjects. The actual post-SC endpoint
and the original receive graph remain those of the fixed record.\<close>
theorem ri_cpar_record_vsync_partition:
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
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r)"
proof -
  let ?C = "ri_red_path r"
  let ?M = "ri_red_pre_route r"
  let ?slots = "ri_cpar_vsync_slots r js"
  let ?srcs = "ri_cpar_vsync_sources r js"
  let ?pairs = "ri_cpar_vsync_pairs r js"
  let ?remain = "ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs) :: 'd ri_proc"
  have ex: "\<exists>c q. ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
      ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c ?M \<and>
      ri_sc_route G T (ri_act_plug ?C R) V q (ri_red_post_route r)"
    by (rule ri_red_cert_normalize_fixed_leaf, fact red, fact leaf)
  from ex obtain c q where ctx: "ri_act_wf G T ?C H U"
    and prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and pre: "ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c ?M"
    and post: "ri_sc_route G T (ri_act_plug ?C R) V q (ri_red_post_route r)" by (elim exE conjE)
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
    ri_sc_route G T (RIPPar F0 P0) Z d (?M - set ?pairs)"
    unfolding ri_cpar_vsync_sources_def ri_cpar_vsync_pairs_def
    by (rule ri_cpar_route_pullback_cuts, fact pre, fact slots_dis, fact slots_sub)
  from cut_ex obtain F0 P0 Z d where f: "ri_boundary_cuts G T F (ri_cpar_left_paths ?srcs) F0"
    and p: "ri_boundary_cuts G T P (ri_cpar_right_paths ?srcs) P0"
    and cut: "ri_boundary_cuts G T (ri_act_plug ?C L) ?slots Z"
    and sc: "ri_sc_route G T (RIPPar F0 P0) Z d (?M - set ?pairs)" by (elim exE conjE)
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
  show ?thesis by (rule exI[where x=F0], rule exI[where x=P0], rule exI[where x=Z], rule exI[where x=d],
      rule exI[where x=q], rule conjI, fact f, rule conjI, fact p, rule conjI, fact cut,
      rule conjI, fact sc, rule conjI, fact res, fact endpoint)
qed

text \<open>Use the full enumeration: every consumed occurrence is
pulled back to its original owner. The remaining primitive-side term
is the still-unfired input, with a zero provider list. The receive
continuation and actual post-route are preserved separately.\<close>
corollary ri_cpar_record_vsync_all_providers:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
  shows "\<exists>F0 P0 Z d q.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r [0..<length rs])) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r [0..<length rs])) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r [0..<length rs]) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r [0..<length rs])) \<and>
    ri_sc G T Z (ri_act_plug (ri_red_path r) (RIPPar (RIPVIn e x A) RIPZero)) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r)"
proof -
  have idx: "\<forall>i\<in>set [0..<length rs]. i < length rs" by simp
  have dis: "distinct [0..<length rs]" by simp
  note parts = ri_cpar_record_vsync_partition[OF red leaf idx dis]
  have all: "map ((!) rs) [0..<length rs] = rs" by (rule ri_boundary_nth_enum)
  have empty: "filter (\<lambda>a. a \<notin> set rs) rs = []" by (rule ri_boundary_filter_none, rule subset_refl)
  show ?thesis by (fact parts[unfolded all empty ri_provider_list.simps])
qed

end
