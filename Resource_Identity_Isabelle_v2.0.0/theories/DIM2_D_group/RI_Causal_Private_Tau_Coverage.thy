theory RI_Causal_Private_Tau_Coverage
  imports RI_Causal_Public_NCom_Matching
begin

theorem ri_cpar_nwss_tau_or_private_crossing_record:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nw: "ri_nwss k R"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and attack: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F P)) X"
  shows "(\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_cpar_image R G H T X Z) \<or>
    (\<exists>V r J U L W a m n K A B i j.
      X = ri_config_class G H T c V \<and>
      ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      m \<notin> dom (ri_chart_env G H c) \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)))"
proof -
  from ri_cpar_nwss_tau_or_crossing_record[OF nw cf cp cq rel attack]
  show ?thesis
  proof (rule disjE)
    assume matched: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and> ri_cpar_image R G H T X Z"
    show ?thesis by (rule disjI1, fact matched)
  next
    assume cross: "\<exists>V r J U L W a m n K A B i j.
      X = ri_config_class G H T c V \<and>
      ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r \<and>
      ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B) \<and>
      ((ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j))"
    from cross obtain V r J U L W a m n K A B i j where
      eq: "X = ri_config_class G H T c V" and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
      and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
      and sides: "(ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j) \<or>
       (ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
        ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j)" by (elim exE conjE)
    show ?thesis
    proof (cases "m \<in> dom (ri_chart_env G H c)")
      case False
      show ?thesis by (rule disjI2, rule exI[where x=V], rule exI[where x=r], rule exI[where x=J],
        rule exI[where x=U], rule exI[where x=L], rule exI[where x=W], rule exI[where x=a], rule exI[where x=m],
        rule exI[where x=n], rule exI[where x=K], rule exI[where x=A], rule exI[where x=B], rule exI[where x=i], rule exI[where x=j],
        rule conjI, fact eq, rule conjI, fact red, rule conjI, fact leaf, rule conjI, fact False, fact sides)
    next
      case True
      have nin: "ri_nwss_nin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
        by (rule ri_nwss_obligations_parts(2), rule ri_nwss_parts(4), fact nw, fact rel)
      have out: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
        by (rule ri_nwss_obligations_parts(4), rule ri_nwss_parts(4), fact nw, fact rel)
      from sides have matched: "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
        ri_cpar_image R G H T (ri_config_class G H T c V) Z"
      proof (rule disjE)
        assume side: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
          ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
        show ?thesis by (rule ri_cpar_record_public_ncom_right_match, fact cf, fact cp, fact cq, fact red, fact leaf,
          fact side[THEN conjunct1], fact side[THEN conjunct2], fact True, fact nin)
      next
        assume side: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i \<and>
          ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
        show ?thesis by (rule ri_cpar_record_public_ncom_left_match, fact cf, fact cp, fact cq, fact red, fact leaf,
          fact side[THEN conjunct1], fact side[THEN conjunct2], fact True, fact out)
      qed
      show ?thesis unfolding eq by (rule disjI1, fact matched)
    qed
  qed
qed

end
