theory RI_Causal_Tau_Cases
  imports RI_Causal_Internal_Matching
begin

text \<open>Receiver on the active child: no selection assumption remains.
  The empty external list is the monochromatic right-local case; a
  nonempty list is the genuine mixed V-Sync case of the preceding theory.
  This is NOT yet the case where the receiver is in the spectator and a
  provider is in the active child.\<close>
theorem ri_cpar_record_vsync_right_match:
  fixes G :: "'d::fs ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof (cases "ri_causal_external_indices r rs = []")
  case True
  have right: "\<forall>n<length rs. n \<notin> set (ri_causal_external_indices r rs) \<longrightarrow>
      (\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j)"
    by (rule ri_causal_external_indices_cover, fact red, fact leaf)
  have every: "\<forall>(t,j)\<in>set (ri_primitive_slots (RIBPVSync e D x A W rs v)). \<exists>a. ri_record_prefix_origin r t j = RIBRight # a"
  proof (rule ballI)
    fix slot assume at: "slot \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
    obtain t j where eq: "slot = (t,j)" by (cases slot) blast
    have in_slot: "(t,j) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by (fact at[unfolded eq])
    have cases_at: "(t = RITagVIn \<and> j = [RIBRight]) \<or> (\<exists>n<length rs. t = RITagVOut \<and> j = ri_boundary_slot n)"
      using in_slot by (auto simp: ri_boundary_enum_set)
    have goal: "\<exists>a. ri_record_prefix_origin r t j = RIBRight # a"
    using cases_at
    proof (rule disjE)
      assume at_in: "t = RITagVIn \<and> j = [RIBRight]"
      show ?thesis using at_in recv by blast
    next
      assume at_out: "\<exists>n<length rs. t = RITagVOut \<and> j = ri_boundary_slot n"
      from at_out obtain n where n: "n < length rs" and t: "t = RITagVOut" and j: "j = ri_boundary_slot n" by (elim exE conjE)
      have absent: "n \<notin> set (ri_causal_external_indices r rs)" unfolding True by simp
      have row: "\<exists>a. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # a"
        using right n absent by blast
      show ?thesis unfolding t j by (fact row)
    qed
    show "case slot of (t,j) \<Rightarrow> (\<exists>a. ri_record_prefix_origin r t j = RIBRight # a)"
      unfolding eq using goal by simp
  qed
  show ?thesis by (rule ri_cpar_record_internal_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact every, fact tau)
next
  case False
  from ri_cpar_actual_vsync_right[OF cf cp cq red leaf recv False vin] obtain z delta zs nu F0 B Y d Q' where
    path: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F0 Q'))"
    and rel: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F0 Q'))"
    by (elim exE conjE)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPPar F0 Q')"], rule conjI, fact path, fact rel)
qed

text \<open>Current exact Tau coverage, expressed as a disjunction of
  actual provenance cases. The three arms do not assume matching for
  the parallel image. They use only the child relation and its two fields.
  Mixed N-Com and spectator-receiver mixed V-Sync are NOT in this theorem.\<close>
theorem ri_cpar_record_tau_covered:
  fixes G :: "'d::fs ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,p)"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and covered: "(\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j) \<or>
      (\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
      (\<exists>e D x A W rs v i. p = RIBPVSync e D x A W rs v \<and> ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
  using covered
proof (elim disjE)
  assume left: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
  show ?thesis by (rule ri_cpar_record_internal_left_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact left, fact rel)
next
  assume right: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
  show ?thesis by (rule ri_cpar_record_internal_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact right, fact tau)
next
  assume cross: "\<exists>e D x A W rs v i. p = RIBPVSync e D x A W rs v \<and> ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
  from cross obtain e D x A W rs v i where p: "p = RIBPVSync e D x A W rs v"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i" by (elim exE conjE)
  have leaf': "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)" by (fact leaf[unfolded p])
  show ?thesis by (rule ri_cpar_record_vsync_right_match, fact cf, fact cp, fact cq, fact red, fact leaf', fact recv, fact tau, fact vin)
qed

end
