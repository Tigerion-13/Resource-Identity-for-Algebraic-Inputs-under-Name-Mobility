theory RI_Causal_Complete_Tau
  imports RI_Causal_Private_Left_Matching
begin

lemma ri_cpar_base_image_causal:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_causal R G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)"
    and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  have child: "ri_causal R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    by (rule ri_causal_base_nwss, fact nw, fact rel)
  show ?thesis unfolding x y by (rule ri_causal.CPar, fact child, fact cp, fact cq, fact cf)
qed

text \<open>All actual Tau cases of one common-parallel constructor with
  an NWSS child. The conclusion is the causal family, NOT the single
  common-parallel image: a private communication may share a new owner.
  This is not yet a structural induction on arbitrary causal children.\<close>
theorem ri_cpar_nwss_tau_causal:
  fixes G :: "'d::fs ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) X"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_causal R G H T X Z"
proof -
  from ri_cpar_nwss_tau_or_private_crossing_record[OF nw cf cp cq rel attack] show ?thesis
  proof (rule disjE)
    assume matched: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_cpar_image R G H T X Z"
    from matched obtain Z where run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z"
      and image_at: "ri_cpar_image R G H T X Z" by (elim exE conjE)
    have end_rel: "ri_causal R G H T X Z" by (rule ri_cpar_base_image_causal, fact nw, fact image_at)
    show ?thesis by (rule exI[where x=Z], rule conjI, fact run, fact end_rel)
  next
    assume private_at: "\<exists>V r J U L W a m n K A B i j.
      X = ri_config_class G H T c V \<and>
      ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      m \<notin> dom (ri_chart_env G H c) \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
    from private_at obtain V r J U L W a m n K A B i j where
      eq: "X = ri_config_class G H T c V"
      and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
      and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
      and mf: "m \<notin> dom (ri_chart_env G H c)"
      and sides: "(ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)" by (elim exE conjE)
    from sides have result_at: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
      ri_causal R G H T (ri_config_class G H T c V) Z"
    proof (rule disjE)
      assume lr: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
      show ?thesis by (rule ri_cpar_record_private_ncom_right_match, fact nw, fact cf, fact cp, fact cq, fact rel,
        fact red, fact leaf, fact lr[THEN conjunct1], fact lr[THEN conjunct2], fact mf)
    next
      assume rl: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
      show ?thesis by (rule ri_cpar_record_private_ncom_left_match, fact nw, fact cf, fact cp, fact cq, fact rel,
        fact red, fact leaf, fact rl[THEN conjunct1], fact rl[THEN conjunct2], fact mf)
    qed
    show ?thesis unfolding eq by (fact result_at)
  qed
qed

lemma ri_cpar_nwss_tau_field_causal:
  assumes nw: "ri_nwss k R" and image_at: "ri_cpar_image R G H T X Y"
  shows "ri_nwss_tau_at k (ri_causal R) G H T X Y"
proof -
  from image_at obtain c F P Q where cf: "ri_config_rep G H T c F"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and x: "X = ri_config_class G H T c (RIPPar F P)"
    and y: "Y = ri_config_class G H T c (RIPPar F Q)"
    unfolding ri_cpar_image_def by (elim exE conjE)
  show ?thesis unfolding x y ri_nwss_tau_at_def
  proof (intro allI impI)
    fix A assume attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) A"
    show "\<exists>B. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) B \<and> ri_causal R G H T A B"
      by (rule ri_cpar_nwss_tau_causal, fact nw, fact cf, fact cp, fact cq, fact rel, fact attack)
  qed
qed

end
