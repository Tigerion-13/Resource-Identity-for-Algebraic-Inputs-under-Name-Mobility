theory RI_Causal_Full_VSync
  imports RI_Causal_Actual_VSync_Left
begin

lemma ri_cpar_slot_side:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and selected: "(t,i) \<in> set (ri_primitive_slots p)"
  shows "(\<exists>j. ri_record_prefix_origin r t i = RIBLeft # j) \<or>
    (\<exists>j. ri_record_prefix_origin r t i = RIBRight # j)"
proof -
  have at: "ri_record_prefix_origin r t i \<in> ri_prefix_positions t (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact selected)
  from ri_cpar_prefix_partition[OF at] show ?thesis by blast
qed

text \<open>No orientation or nonempty external selection assumption remains
  for V-Sync. The two receiver sides and absence/presence of a crossing
  provider are exhaustive for the actual certificate.\<close>
theorem ri_cpar_record_vsync_match:
  fixes G :: "'d::fs ri_nctx"
  assumes field: "\<And>X Z. R G H T X Z \<Longrightarrow> ri_nwss_out_at k R G H T X Z"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  have selected: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  from ri_cpar_slot_side[OF red leaf selected] show ?thesis
  proof (rule disjE)
    assume ex: "\<exists>i. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # i"
    from ex obtain i where recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # i" by (elim exE)
    show ?thesis
    proof (cases "\<exists>n<length rs. \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j")
      case True
      from True obtain n j where n: "n < length rs" and out_at: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j" by (elim exE conjE)
      show ?thesis by (rule ri_cpar_actual_vsync_left, (rule field; assumption), fact cf, fact cp, fact cq, fact rel,
          fact red, fact leaf, fact recv, fact n, fact out_at)
    next
      case False
      have every: "\<forall>(t,j)\<in>set (ri_primitive_slots (RIBPVSync e D x A W rs v)). \<exists>a. ri_record_prefix_origin r t j = RIBLeft # a"
      proof (rule ballI)
        fix slot assume at: "slot \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
        obtain t j where eq: "slot = (t,j)" by (cases slot) blast
        have in_slot: "(t,j) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by (fact at[unfolded eq])
        have cases_at: "(t = RITagVIn \<and> j = [RIBRight]) \<or> (\<exists>n<length rs. t = RITagVOut \<and> j = ri_boundary_slot n)"
          using in_slot by (auto simp: ri_boundary_enum_set)
        have goal: "\<exists>a. ri_record_prefix_origin r t j = RIBLeft # a"
          using cases_at
        proof (rule disjE)
          assume at_in: "t = RITagVIn \<and> j = [RIBRight]"
          show ?thesis using at_in recv by blast
        next
          assume at_out: "\<exists>n<length rs. t = RITagVOut \<and> j = ri_boundary_slot n"
          from at_out obtain n where n: "n < length rs" and t: "t = RITagVOut" and j: "j = ri_boundary_slot n" by (elim exE conjE)
          have sides: "(\<exists>a. ri_record_prefix_origin r t j = RIBLeft # a) \<or> (\<exists>a. ri_record_prefix_origin r t j = RIBRight # a)"
            by (rule ri_cpar_slot_side, fact red, fact leaf, fact in_slot)
          have no: "\<not>(\<exists>a. ri_record_prefix_origin r t j = RIBRight # a)" unfolding t j using False n by blast
          show ?thesis using sides no by blast
        qed
        show "case slot of (t,j) \<Rightarrow> (\<exists>a. ri_record_prefix_origin r t j = RIBLeft # a)"
          unfolding eq using goal by simp
      qed
      show ?thesis by (rule ri_cpar_record_internal_left_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact every, fact rel)
    qed
  next
    assume ex: "\<exists>i. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    from ex obtain i where recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i" by (elim exE)
    show ?thesis by (rule ri_cpar_record_vsync_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact recv, fact tau, fact vin)
  qed
qed

end
