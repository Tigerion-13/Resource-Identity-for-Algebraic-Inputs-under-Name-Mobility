theory RI_Causal_Receiver_Cuts
  imports RI_Causal_Primitive_Provenance
begin

text \<open>Provider erasure preserves ALL non-value-output addresses.
  This is exact equality of address sets, not a cardinality statement.
  In particular the selected receiver survives the old residual square.\<close>

lemma ri_prefix_plug_same_positions:
  assumes eq: "ri_prefix_positions t B = ri_prefix_positions t D"
  shows "ri_prefix_positions t (ri_act_plug C B) = ri_prefix_positions t (ri_act_plug C D)"
proof (induction C)
  case Nil
  show ?case unfolding ri_act_plug.simps by (fact eq)
next
  case (Cons f C)
  show ?case by (cases f) (simp_all only: ri_act_plug.simps ri_prefix_positions_par ri_prefix_positions_new Cons.IH)
qed

lemma ri_prefix_cut_other_tag:
  fixes G :: "'d::fs ri_nctx"
  assumes cut: "ri_boundary_cut G T P i Q" and tag: "t \<noteq> RITagVOut"
  shows "ri_prefix_positions t Q = ri_prefix_positions t P"
proof -
  from cut obtain C H U a v where ctx: "ri_act_wf G T C H U"
    and w: "ri_proc_wf H U (RIPVOut a v)" and src: "P = ri_act_plug C (RIPVOut a v)"
    and dst: "Q = ri_act_plug C RIPZero" unfolding ri_boundary_cut_def by (elim exE conjE)
  have eq: "ri_prefix_positions t (RIPZero :: 'd ri_proc) = ri_prefix_positions t (RIPVOut a v)"
    using tag by simp
  show ?thesis unfolding src dst by (rule ri_prefix_plug_same_positions, fact eq)
qed

lemma ri_prefix_cuts_other_tag:
  assumes cuts: "ri_boundary_cuts G T P ps Q" and tag: "t \<noteq> RITagVOut"
  shows "ri_prefix_positions t Q = ri_prefix_positions t P"
  using cuts
proof (induction rule: ri_boundary_cuts.induct)
  case BCNil
  show ?case by (rule refl)
next
  case BCCons
  show ?case by (rule trans, fact BCCons.IH, rule ri_prefix_cut_other_tag, fact BCCons.hyps(1), fact tag)
qed

lemma ri_prefix_cuts_selected_survives:
  assumes cuts: "ri_boundary_cuts G T P ps Q" and tag: "t \<noteq> RITagVOut"
    and pos: "i \<in> ri_prefix_positions t P"
  shows "ri_prefix_exposed_at t G T Q i"
proof -
  have eq: "ri_prefix_positions t Q = ri_prefix_positions t P" by (rule ri_prefix_cuts_other_tag, fact cuts, fact tag)
  have at: "i \<in> ri_prefix_positions t Q" by (fact pos[folded eq])
  have wf: "ri_proc_wf G T Q" by (rule ri_boundary_cuts_typed, fact cuts)
  show ?thesis by (rule ri_prefix_exposed_total, fact wf, fact at)
qed

lemma ri_cpar_vsync_receiver_after_provider_cuts:
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,RIBPVSync e D x A W rs v)"
    and cut_f: "ri_boundary_cuts G T F fs F0"
    and cut_p: "ri_boundary_cuts G T P ps P0"
  shows "(\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # j \<and>
      ri_prefix_exposed_at RITagVIn G T F0 j) \<or>
    (\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # j \<and>
      ri_prefix_exposed_at RITagVIn G T P0 j)"
proof -
  let ?src = "ri_record_prefix_origin r RITagVIn [RIBRight]"
  have sel: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  have pos: "?src \<in> ri_prefix_positions RITagVIn (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact sel)
  have neq: "RITagVIn \<noteq> RITagVOut" by simp
  from ri_cpar_prefix_partition[OF pos] show ?thesis
  proof (rule disjE)
    assume ex: "\<exists>j. ?src = RIBLeft # j \<and> j \<in> ri_prefix_positions RITagVIn F"
    from ex obtain j where ix: "?src = RIBLeft # j" and j: "j \<in> ri_prefix_positions RITagVIn F" by (elim exE conjE)
    have surv: "ri_prefix_exposed_at RITagVIn G T F0 j"
      by (rule ri_prefix_cuts_selected_survives, fact cut_f, fact neq, fact j)
    show ?thesis by (rule disjI1, rule exI[where x=j], rule conjI, fact ix, fact surv)
  next
    assume ex: "\<exists>j. ?src = RIBRight # j \<and> j \<in> ri_prefix_positions RITagVIn P"
    from ex obtain j where ix: "?src = RIBRight # j" and j: "j \<in> ri_prefix_positions RITagVIn P" by (elim exE conjE)
    have surv: "ri_prefix_exposed_at RITagVIn G T P0 j"
      by (rule ri_prefix_cuts_selected_survives, fact cut_p, fact neq, fact j)
    show ?thesis by (rule disjI2, rule exI[where x=j], rule conjI, fact ix, fact surv)
  qed
qed

text \<open>Same witnesses as the all-provider residual square, augmented
  by the precise original receiver address in one of the two cut
  components. No new choice of provider or receiver is made. The
  residual SC certificate is still the old value-output residual;
  equality of its receiver route with the original receiver route is
  a separate future square.\<close>

theorem ri_cpar_record_vsync_joint_residual:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,RIBPVSync e D x A W rs v)"
  shows "\<exists>F0 P0 Z d q.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r [0..<length rs])) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r [0..<length rs])) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r [0..<length rs]) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r [0..<length rs])) \<and>
    ri_sc G T Z (ri_act_plug (ri_red_path r) (RIPPar (RIPVIn e x A) RIPZero)) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) Y q (ri_red_post_route r) \<and>
    ((\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # j \<and> ri_prefix_exposed_at RITagVIn G T F0 j) \<or>
     (\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # j \<and> ri_prefix_exposed_at RITagVIn G T P0 j))"
proof -
  let ?C = "ri_red_path r"
  let ?js = "[0..<length rs]"
  let ?srcs = "ri_cpar_vsync_sources r ?js"
  let ?M = "ri_red_pre_route r"
  let ?i = "ri_record_prefix_origin r RITagVIn [RIBRight]"
  from ri_cpar_record_vsync_all_providers[OF red leaf] obtain F0 P0 Z d q where
    f: "ri_boundary_cuts G T F (ri_cpar_left_paths ?srcs) F0"
    and p: "ri_boundary_cuts G T P (ri_cpar_right_paths ?srcs) P0"
    and cut: "ri_boundary_cuts G T (ri_act_plug ?C L) (ri_cpar_vsync_slots r ?js) Z"
    and sc: "ri_sc_route G T (RIPPar F0 P0) Z d (?M - set (ri_cpar_vsync_pairs r ?js))"
    and remains: "ri_sc G T Z (ri_act_plug ?C (RIPPar (RIPVIn e x A) RIPZero))"
    and post: "ri_sc_route G T (ri_act_plug ?C W) Y q (ri_red_post_route r)" by (elim exE conjE)
  have rec: "(\<exists>j. ?i = RIBLeft # j \<and> ri_prefix_exposed_at RITagVIn G T F0 j) \<or>
    (\<exists>j. ?i = RIBRight # j \<and> ri_prefix_exposed_at RITagVIn G T P0 j)"
    by (rule ri_cpar_vsync_receiver_after_provider_cuts, fact red, fact leaf, fact f, fact p)
  show ?thesis
    by (rule exI[where x=F0], rule exI[where x=P0], rule exI[where x=Z], rule exI[where x=d], rule exI[where x=q],
        rule conjI, fact f, rule conjI, fact p, rule conjI, fact cut, rule conjI, fact sc,
        rule conjI, fact remains, rule conjI, fact post, fact rec)
qed

end
