theory RI_Causal_Tau_Coverage
  imports RI_Causal_Full_VSync
begin

text \<open>A singleton-slot primitive must be monochromatic.\<close>
lemma ri_cpar_single_slot_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and slots: "ri_primitive_slots p = [(t,i)]"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  have selected: "(t,i) \<in> set (ri_primitive_slots p)" unfolding slots by simp
  from ri_cpar_slot_side[OF red leaf selected] show ?thesis
  proof (rule disjE)
    assume left: "\<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
    have every: "\<forall>(s,b)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r s b = RIBLeft # j"
      unfolding slots using left by simp
    show ?thesis by (rule ri_cpar_record_internal_left_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact every, fact rel)
  next
    assume right: "\<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
    have every: "\<forall>(s,b)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r s b = RIBRight # j"
      unfolding slots using right by simp
    show ?thesis by (rule ri_cpar_record_internal_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact every, fact tau)
  qed
qed

text \<open>Classify the remaining N-Com case precisely by the origin of
  each actual prefix, not by equality of the transmitted name.\<close>
lemma ri_cpar_ncom_sides:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
  shows "(\<forall>(t,i)\<in>set (ri_primitive_slots (RIBPNCom a m n K A B)). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j) \<or>
    (\<forall>(t,i)\<in>set (ri_primitive_slots (RIBPNCom a m n K A B)). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
    (\<exists>i j. (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
      (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
proof -
  have o_slot: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have i_slot: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  note outs = ri_cpar_slot_side[OF red leaf o_slot]
  note ins = ri_cpar_slot_side[OF red leaf i_slot]
  show ?thesis using outs ins by (simp add: ri_primitive_slots.simps; blast)
qed

text \<open>Exhaustive actual Tau record classification: the only uncovered
  primitive is a crossing name communication. All V-Sync, Spawn, guards
  and internal N-Com are matched using the child's fields.\<close>
theorem ri_cpar_record_tau_or_crossing_ncom:
  fixes G :: "'d::fs ri_nctx"
  assumes field: "\<And>X Z. R G H T X Z \<Longrightarrow> ri_nwss_out_at k R G H T X Z"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "(\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z) \<or>
    (\<exists>a m n K A B i j. p = RIBPNCom a m n K A B \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)))"
proof (cases p)
  case (RIBPNCom a m n K A B)
  have leaf': "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded RIBPNCom])
  have sides: "(\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j) \<or>
    (\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
    (\<exists>i j. (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
      (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
    unfolding RIBPNCom by (rule ri_cpar_ncom_sides, fact red, fact leaf')
  from sides show ?thesis
  proof (elim disjE)
    assume left: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
    show ?thesis by (rule disjI1, rule ri_cpar_record_internal_left_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact left, fact rel)
  next
    assume right: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
    show ?thesis by (rule disjI1, rule ri_cpar_record_internal_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact right, fact tau)
  next
    assume cross: "\<exists>i j. (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
      (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)"
    from cross obtain i j where chosen: "(ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
      (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)" by (elim exE)
    show ?thesis by (rule disjI2, rule exI[where x=a], rule exI[where x=m], rule exI[where x=n],
        rule exI[where x=K], rule exI[where x=A], rule exI[where x=B], rule exI[where x=i], rule exI[where x=j],
        rule conjI, fact RIBPNCom, fact chosen)
  qed
next
  case RIBPSpawn
  have slots: "ri_primitive_slots p = [(RITagRep,[])]" unfolding RIBPSpawn by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case RIBPNGTrue
  have slots: "ri_primitive_slots p = [(RITagNGuard,[])]" unfolding RIBPNGTrue by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case RIBPNGFalse
  have slots: "ri_primitive_slots p = [(RITagNGuard,[])]" unfolding RIBPNGFalse by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case RIBPVGTrue
  have slots: "ri_primitive_slots p = [(RITagVGuard,[])]" unfolding RIBPVGTrue by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case RIBPVGFalse
  have slots: "ri_primitive_slots p = [(RITagVGuard,[])]" unfolding RIBPVGFalse by simp
  show ?thesis by (rule disjI1, rule ri_cpar_single_slot_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact slots, fact rel, fact tau)
next
  case (RIBPVSync e D x A B rs v)
  have leaf': "ri_red_leaf r = (J,U,L,W,RIBPVSync e D x A B rs v)" by (fact leaf[unfolded RIBPVSync])
  show ?thesis by (rule disjI1, rule ri_cpar_record_vsync_match, (rule field; assumption), fact cf, fact cp, fact cq,
      fact rel, fact red, fact leaf', fact tau, fact vin)
qed

text \<open>Actual semantic Tau consumer for an NWSS child. Extract an
  original certificate from the concrete reduction and retain it in
  the exceptional branch. No premise of Common Parallel closure.\<close>
theorem ri_cpar_nwss_tau_or_crossing_record:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) X"
  shows "(\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_cpar_image R G H T X Z) \<or>
    (\<exists>V r J U L W a m n K A B i j.
      X = ri_config_class G H T c V \<and>
      ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)))"
proof -
  let ?G = "ri_chart_env G H c"
  have both: "ri_config_rep G H T c (RIPPar F P)" by (rule ri_cpar_rep, fact cf, fact cp)
  from ri_sem_tau_rep[OF both, THEN iffD1, OF attack] obtain V where
    raw: "ri_red k ?G T (RIPPar F P) V" and eq: "X = ri_config_class G H T c V" by (elim exE conjE)
  from ri_red_cert_iff[THEN iffD1, OF raw] obtain r where red: "ri_red_cert k ?G T (RIPPar F P) V r" by (elim exE)
  from ri_red_cert_normalize[OF red] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by (elim exE conjE)
  have out_at: "\<And>A B. R G H T A B \<Longrightarrow> ri_nwss_out_at k R G H T A B"
  proof -
    fix A B assume ab: "R G H T A B"
    show "ri_nwss_out_at k R G H T A B"
      by (rule ri_nwss_obligations_parts(4), rule ri_nwss_parts(4), fact nw, fact ab)
  qed
  have tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_nwss_obligations_parts(1), rule ri_nwss_parts(4), fact nw, fact rel)
  have vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_nwss_obligations_parts(3), rule ri_nwss_parts(4), fact nw, fact rel)
  have cases_at: "(\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
      ri_cpar_image R G H T (ri_config_class G H T c V) Z) \<or>
    (\<exists>a m n K A B i j. p = RIBPNCom a m n K A B \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)))"
    by (rule ri_cpar_record_tau_or_crossing_ncom, (rule out_at; assumption), fact cf, fact cp, fact cq,
        fact rel, fact red, fact leaf, fact tau, fact vin)
  from cases_at show ?thesis
  proof (rule disjE)
    assume matched: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
      ri_cpar_image R G H T (ri_config_class G H T c V) Z"
    show ?thesis unfolding eq by (rule disjI1, fact matched)
  next
    assume cross: "\<exists>a m n K A B i j. p = RIBPNCom a m n K A B \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
    from cross obtain a m n K A B i j where p: "p = RIBPNCom a m n K A B" and side:
      "(ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)" by (elim exE conjE)
    have leaf': "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded p])
    show ?thesis by (rule disjI2, rule exI[where x=V], rule exI[where x=r], rule exI[where x=J], rule exI[where x=U],
        rule exI[where x=L], rule exI[where x=W], rule exI[where x=a], rule exI[where x=m], rule exI[where x=n],
        rule exI[where x=K], rule exI[where x=A], rule exI[where x=B], rule exI[where x=i], rule exI[where x=j],
        rule conjI, fact eq, rule conjI, fact red, rule conjI, fact leaf', fact side)
  qed
qed

end
