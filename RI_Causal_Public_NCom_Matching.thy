theory RI_Causal_Public_NCom_Matching
  imports RI_Causal_Name_Receive_Context
begin

lemma ri_cpar_spectator_name_match:
  fixes G :: "'d::fs ri_nctx"
  assumes field: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (RIPNOut a m) S)"
    and gm: "ri_chart_env G H c m = Some K"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) B"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T
      (ri_chart_env G H c) T (id(n := m)) RI_X B Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (RIPNOut a m) Q')) \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar Y Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?K = "RIPNOut a m :: 'd ri_proc"
  have ex: "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (rule ri_causal_name_replay_one, fact cp, fact cq, fact exposed, fact field)
  from ex obtain Q' where cq': "ri_config_rep G H T c Q'"
    and rel': "R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q')"
    and replay: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (elim exE conjE)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF exposed]]
  have wk: "ri_proc_wf ?G T ?K" by (fact parts[THEN conjunct1])
  have ws: "ri_proc_wf ?G T S" by (fact parts[THEN conjunct2])
  have wf: "ri_proc_wf ?G T F" by (rule ri_config_rep_proc, fact cf)
  have wq: "ri_proc_wf ?G T Q'" by (rule ri_config_rep_proc, fact cq')
  have ck: "ri_config_rep G H T c ?K" by (rule ri_causal_rep_from_wf, fact cp, fact wk)
  have cs: "ri_config_rep G H T c S" by (rule ri_causal_rep_from_wf, fact cp, fact ws)
  have replay_lift: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPPar F (RIPPar ?K Q')))"
    by (rule ri_causal_sem_star_par, fact cf, fact cq, rule ri_cpar_rep, fact ck, fact cq', fact replay)
  have sc: "ri_sc ?G T (RIPPar F (RIPPar ?K Q')) (RIPPar (RIPPar ?K F) Q')"
    by (rule ri_sc.SCTrans, rule ri_sc_par_swap_heads, fact wf, fact wk, fact wq,
        rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact wk, fact wf, fact wq)
  have source_eq: "ri_config_class G H T c (RIPPar F (RIPPar ?K Q')) =
    ri_config_class G H T c (RIPPar (RIPPar ?K F) Q')"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, rule ri_cpar_rep, fact ck, fact cq', fact sc)
  have recv: "ri_red k ?G T (RIPPar ?K F) Y"
    by (rule ri_lts_nin_full_red, fact step, fact gm, fact graph)
  have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_red_rep, rule ri_cpar_rep, fact ck, fact cf, fact recv)
  have raw: "ri_red k ?G T (RIPPar (RIPPar ?K F) Q') (RIPPar Y Q')"
    by (rule ri_red.ActLeft, fact recv, fact wq)
  have final_step: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPPar ?K F) Q'))
    (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_sem_tau_rep[THEN iffD2], rule ri_cpar_rep, rule ri_cpar_rep, fact ck, fact cf, fact cq',
        rule exI[where x="RIPPar Y Q'"], rule conjI, fact raw, rule refl)
  have defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_sem_tau_star_trans, fact replay_lift[unfolded source_eq], rule ri_sem_tau_star_one, fact final_step)
  have end_sc: "ri_sc ?G T (RIPPar Y S) V"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cy, fact ws, fact terminal)
  have end_eq: "ri_config_class G H T c (RIPPar Y S) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cy, fact cs, fact end_sc)
  have rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar Y S)) (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_cpar_imageI, fact cy, fact cs, fact cq', fact rel')
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact rel', rule conjI, fact replay,
      rule conjI, fact defender, fact rel_end[unfolded end_eq])
qed

text \<open>Known-input challenge with the actual localized receive graph.
The fixed residual Y is identified by the existing known-receive uniqueness
law, not by an independent choice of a matching attack endpoint.\<close>
lemma ri_cpar_actual_known_name_match:
  fixes G :: "'d::fs ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (RIPNOut a m) S)"
    and ga: "ri_chart_env G H c a = Some RINameKind" and gm: "ri_chart_env G H c m = Some K"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V"
    and field: "ri_nwss_nin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  let ?G = "ri_chart_env G H c"
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] ga] obtain u where
    ua: "ri_realize_ref c u = a" and uk: "ri_ref_kind G H u = Some RINameKind" by (elim exE conjE)
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] gm] obtain w where
    wm: "ri_realize_ref c w = m" and wk: "ri_ref_kind G H w = Some K" by (elim exE conjE)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using uk by simp
  let ?X = "ri_config_class (G(n := Some K)) H T c X"
  let ?C = "ri_name_res_class G H T K n ?X"
  note opened = ri_nin_raw_open_at[OF cp step]
  have input: "ri_nin_res_step k G H T (ri_config_class G H T c P) u K ?C"
    by (rule ri_nin_res_step_rep[OF cp um, THEN iffD2], rule exI[where x=n], rule exI[where x=X],
      rule conjI, fact step[folded ua], rule refl)
  have raw: "ri_known_receive_raw G H T n K w c X Y" unfolding ri_known_receive_raw_def wm by (fact graph)
  have recv0: "ri_known_receive G H T n K w ?X (ri_config_class G H T c Y)"
    by (rule ri_known_receiveI, fact opened(2), fact wk, fact opened(1), fact raw)
  have carrier: "?C \<in> ri_name_res_carrier G H T K"
    by (rule ri_name_res_carrier_intro, fact opened(2), rule ri_config_class_member, fact opened(1))
  have recv: "ri_known_receive_res G H T K w ?C (ri_config_class G H T c Y)"
    unfolding ri_known_receive_res_def
    by (rule conjI, fact carrier, rule exI[where x=n], rule exI[where x="?X"], rule conjI, fact opened(3), fact recv0)
  have cs: "ri_config_rep G H T c S"
    by (rule ri_causal_rep_from_wf, fact cf, rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, fact exposed)
  have cy: "ri_config_rep G H T c Y" by (rule ri_causal_rep_from_wf, fact cp, rule ri_proc_subst_target, fact graph)
  from ri_cpar_mixed_known_input[OF cf cp cq cs exposed[folded ua wm] input wk recv field] obtain P' Q' where
    eq: "ri_config_class G H T c Y = ri_config_class G H T c P'"
    and attack: "ri_red k ?G T (RIPPar F P) (RIPPar S P')"
    and defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar S Q'))"
    and rel: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))" by (elim exE conjE)
  have cp': "ri_config_rep G H T c P'"
    by (rule ri_causal_rep_from_wf, fact cp, rule ri_completion_wf_par_components[THEN conjunct2], rule ri_red_subject, fact attack)
  have e: "ri_config_class G H T c (RIPPar S Y) = ri_config_class G H T c (RIPPar S P')"
    by (rule ri_cpar_representative, fact cy, fact cs, fact cp', fact eq)
  have terminal_eq: "ri_config_class G H T c (RIPPar S Y) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, fact cy, fact terminal)
  have end_eq: "ri_config_class G H T c V = ri_config_class G H T c (RIPPar S P')"
    by (rule trans[OF terminal_eq[symmetric] e])
  have final_rel: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar S Q'))"
    unfolding end_eq by (fact rel)
  show ?thesis by (rule exI, rule conjI, fact defend, fact final_rel)
qed

theorem ri_cpar_record_public_ncom_right_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and known_payload: "m \<in> dom (ri_chart_env G H c)"
    and field: "ri_nwss_nin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_public_ncom_input[OF red leaf sender receiver known_payload] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and gm: "ri_chart_env G H c m = Some K"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (RIPNOut a m) S)"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_known_name_match, fact cf, fact cp, fact cq, fact exposed,
    fact ga, fact gm, fact step, fact graph, fact terminal, fact field)
qed

theorem ri_cpar_record_public_ncom_left_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
    and known_payload: "m \<in> dom (ri_chart_env G H c)"
    and field: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_swap_record[OF red leaf] obtain r' where
    swapped: "ri_red_cert k (ri_chart_env G H c) T (RIPPar P F) V r'"
    and eq: "ri_red_leaf r' = ri_red_leaf r"
    and sides: "\<forall>t l h. (t,l) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B)) \<longrightarrow>
      (ri_record_prefix_origin r t l = RIBLeft # h \<longrightarrow> ri_record_prefix_origin r' t l = RIBRight # h) \<and>
      (ri_record_prefix_origin r t l = RIBRight # h \<longrightarrow> ri_record_prefix_origin r' t l = RIBLeft # h)" by (elim exE conjE)
  have leaf': "ri_red_leaf r' = (J,U,L,W,RIBPNCom a m n K A B)" unfolding eq by (fact leaf)
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have send': "ri_record_prefix_origin r' RITagNOut [RIBLeft] = RIBLeft # i"
    using sides os sender by blast
  have recv': "ri_record_prefix_origin r' RITagNIn [RIBRight] = RIBRight # j"
    using sides ins receiver by blast
  from ri_cpar_public_ncom_input[OF swapped leaf' send' recv' known_payload] obtain S X Y where
    gm: "ri_chart_env G H c m = Some K"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (RIPNOut a m) S)"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V" by (elim exE conjE)
  from ri_cpar_spectator_name_match[OF field cf cp cq exposed gm step graph terminal] obtain Q' where
    defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar Y Q'))"
    and rel: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))" by (elim exE conjE)
  show ?thesis by (rule exI, rule conjI, fact defend, fact rel)
qed

end
