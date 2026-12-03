theory RI_Causal_Internal_Matching
  imports RI_Causal_Internal_Primitive
begin

text \<open>Common-parallel Tau for an actual right-local primitive.
  Only the strict child Tau field is used.\<close>
lemma ri_cpar_internal_right_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and edge: "ri_red k (ri_chart_env G H c) T P Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar F Y) V"
    and field: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Q'. ri_red_star k (ri_chart_env G H c) T Q Q' \<and>
    R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?Y = "ri_config_class G H T c Y"
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c P) ?Y"
    by (rule ri_sem_tau_rep[THEN iffD2], fact cp, rule exI[where x=Y], rule conjI, fact edge, rule refl)
  have ex: "\<exists>B. ri_sem_tau_star k G H T (ri_config_class G H T c Q) B \<and> R G H T ?Y B"
    using field attack unfolding ri_nwss_tau_at_def by blast
  from ex obtain B where run: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) B" and rel: "R G H T ?Y B"
    by (elim exE conjE)
  from ri_sem_tau_star_rep[OF cq, THEN iffD1, OF run] obtain Q' where raw: "ri_red_star k ?G T Q Q'" and eq: "B = ri_config_class G H T c Q'"
    by (elim exE conjE)
  have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_red_rep, fact cp, fact edge)
  have cq': "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact cq, fact raw)
  have related: "R G H T ?Y (ri_config_class G H T c Q')" by (fact rel[unfolded eq])
  have lift: "ri_red_star k ?G T (RIPPar F Q) (RIPPar F Q')" by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact raw)
  have defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F Q'))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cf, fact cq, fact lift)
  have te: "ri_config_class G H T c (RIPPar F Y) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cy, fact terminal)
  have r0: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar F Y)) (ri_config_class G H T c (RIPPar F Q'))"
    by (rule ri_cpar_imageI, fact cf, fact cy, fact cq', fact related)
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact raw, rule conjI, fact related,
    rule conjI, fact defender, fact r0[unfolded te])
qed

lemma ri_cpar_internal_left_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and edge: "ri_red k (ri_chart_env G H c) T F F'"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar F' P) V"
    and related: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F' Q)) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F' Q))"
proof -
  have cf': "ri_config_rep G H T c F'" by (rule ri_cpar_red_rep, fact cf, fact edge)
  have lift: "ri_red k (ri_chart_env G H c) T (RIPPar F Q) (RIPPar F' Q)"
    by (rule ri_red.ActLeft, fact edge, rule ri_config_rep_proc, fact cq)
  have step: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F' Q))"
    by (rule ri_sem_tau_rep[THEN iffD2], rule ri_cpar_rep, fact cf, fact cq, rule exI[where x="RIPPar F' Q"], rule conjI, fact lift, rule refl)
  have te: "ri_config_class G H T c (RIPPar F' P) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf', fact cp, fact terminal)
  have r0: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar F' P)) (ri_config_class G H T c (RIPPar F' Q))"
    by (rule ri_cpar_imageI, fact cf', fact cp, fact cq, fact related)
  show ?thesis by (rule conjI, rule ri_sem_tau_star_one, fact step, fact r0[unfolded te])
qed

text \<open>Swap only the outer source parallel, preserving the actual
  primitive record. Route provenance swaps sides via the pre-SC.\<close>
lemma ri_cpar_swap_record:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,W,p)"
  shows "\<exists>r'. ri_red_cert k G T (RIPPar P F) V r' \<and> ri_red_leaf r' = ri_red_leaf r \<and>
    (\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBLeft # j))"
proof -
  have raw: "ri_red k G T (RIPPar F P) V" by (rule ri_red_cert_forget, fact red)
  have wf: "ri_proc_wf G T (RIPPar F P)" by (rule ri_red_source, fact raw)
  note parts = ri_completion_wf_par_components[OF wf]
  have com: "ri_sc G T (RIPPar P F) (RIPPar F P)"
    by (rule ri_sc_par_comm_wf, fact parts[THEN conjunct2], fact parts[THEN conjunct1])
  let ?c = "RIBCParComm G T P F"
  let ?m = "ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P)) \<union>
      ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions F))"
  let ?d = "RIBCRef G T V"
  let ?n = "ri_route_id (ri_output_positions V)"
  let ?r = "RIBRCong ?c ?m r ?d ?n"
  have pre: "ri_sc_route G T (RIPPar P F) (RIPPar F P) ?c ?m"
    by (rule ri_sc_route.SCParComm, rule ri_sc_source, fact com, fact wf)
  have post: "ri_sc_route G T V V ?d ?n" by (rule ri_sc_route.SCRef, rule ri_red_subject, fact raw)
  have swapped: "ri_red_cert k G T (RIPPar P F) V ?r" by (rule ri_red_cert.RecCong, fact pre, fact red, fact post)
  have leaf_eq: "ri_red_leaf ?r = ri_red_leaf r" by simp
  have side: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin ?r t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin ?r t i = RIBLeft # j)"
  proof (intro allI impI)
    fix t i j assume ti: "(t,i) \<in> set (ri_primitive_slots p)"
    have leaf': "ri_red_leaf ?r = (H,U,L,W,p)" by (simp only: leaf_eq, fact leaf)
    have mem: "ri_record_prefix_origin r t i \<in> ri_prefix_positions t (RIPPar F P)"
      by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact ti)
    have pair: "(ri_record_prefix_origin r t i,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
      by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact ti)
    have unique: "\<exists>!j. (j,ri_active_address (ri_red_path ?r) @ i) \<in> ri_red_prefix_pre t ?r"
      by (rule ri_record_prefix_slot_pair(2), fact swapped, fact leaf', fact ti)
    have actual: "(ri_record_prefix_origin ?r t i,ri_active_address (ri_red_path ?r) @ i) \<in> ri_red_prefix_pre t ?r"
      by (rule ri_record_prefix_slot_pair(1), fact swapped, fact leaf', fact ti)
    show "(ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin ?r t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin ?r t i = RIBLeft # j)"
    proof (rule conjI; rule impI)
      assume eq: "ri_record_prefix_origin r t i = RIBLeft # j"
      have j: "j \<in> ri_prefix_positions t F" using mem unfolding eq ri_prefix_positions_par ri_path_prefix_def by auto
      have id: "(j,j) \<in> ri_route_id (ri_prefix_positions t F)" unfolding ri_route_id_def using j by blast
      have pr: "(RIBRight # j,RIBLeft # j) \<in> ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_prefix_positions t F))"
        unfolding ri_route_prefix_def by (rule image_eqI[where x="(j,j)"], simp, fact id)
      have route: "(RIBRight # j,RIBLeft # j) \<in> ri_prefix_route t ?c" by (simp only: ri_prefix_route.simps, rule UnI2, fact pr)
      have cp: "(RIBRight # j,ri_active_address (ri_red_path r) @ i) \<in> ri_route_comp (ri_prefix_route t ?c) (ri_red_prefix_pre t r)"
        unfolding ri_route_comp_def using route pair[unfolded eq] by blast
      have pp: "(RIBRight # j,ri_active_address (ri_red_path ?r) @ i) \<in> ri_red_prefix_pre t ?r" by (simp only: ri_red_prefix_pre.simps ri_red_path.simps, fact cp)
      show "ri_record_prefix_origin ?r t i = RIBRight # j" using unique actual pp by blast
    next
      assume eq: "ri_record_prefix_origin r t i = RIBRight # j"
      have j: "j \<in> ri_prefix_positions t P" using mem unfolding eq ri_prefix_positions_par ri_path_prefix_def by auto
      have id: "(j,j) \<in> ri_route_id (ri_prefix_positions t P)" unfolding ri_route_id_def using j by blast
      have pr: "(RIBLeft # j,RIBRight # j) \<in> ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_prefix_positions t P))"
        unfolding ri_route_prefix_def by (rule image_eqI[where x="(j,j)"], simp, fact id)
      have route: "(RIBLeft # j,RIBRight # j) \<in> ri_prefix_route t ?c" by (simp only: ri_prefix_route.simps, rule UnI1, fact pr)
      have cp: "(RIBLeft # j,ri_active_address (ri_red_path r) @ i) \<in> ri_route_comp (ri_prefix_route t ?c) (ri_red_prefix_pre t r)"
        unfolding ri_route_comp_def using route pair[unfolded eq] by blast
      have pp: "(RIBLeft # j,ri_active_address (ri_red_path ?r) @ i) \<in> ri_red_prefix_pre t ?r" by (simp only: ri_red_prefix_pre.simps ri_red_path.simps, fact cp)
      show "ri_record_prefix_origin ?r t i = RIBLeft # j" using unique actual pp by blast
    qed
  qed
  show ?thesis by (rule exI[where x="?r"], rule conjI, fact swapped, rule conjI, fact leaf_eq, fact side)
qed

text \<open>Actual record matching for both monochromatic primitive cases.
  The left (spectator-only) case needs merely the child relation itself.
  The right (active-child) case needs just the child Tau field.\<close>
theorem ri_cpar_record_internal_right_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and origins: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
    and field: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_actual_internal_right[OF red leaf origins] obtain C0 Y where
    edge: "ri_red k (ri_chart_env G H c) T P Y" and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar F Y) V"
    by (elim exE conjE)
  from ri_cpar_internal_right_match[OF cf cp cq edge terminal field] obtain Q' where
    path: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F Q'))"
    and rel: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F Q'))" by (elim exE conjE)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPPar F Q')"], rule conjI, fact path, fact rel)
qed

theorem ri_cpar_record_internal_left_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and origins: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
    and related: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  let ?G = "ri_chart_env G H c"
  from ri_cpar_swap_record[OF red leaf] obtain r' where
    swapped: "ri_red_cert k ?G T (RIPPar P F) V r'" and le: "ri_red_leaf r' = ri_red_leaf r"
    and side: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBLeft # j)"
    by (elim exE conjE)
  have leaf': "ri_red_leaf r' = (J,U,L,W,p)" by (rule trans, fact le, fact leaf)
  have origins': "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r' t i = RIBRight # j"
    using origins side by fastforce
  from ri_cpar_actual_internal_right[OF swapped leaf' origins'] obtain C0 F' where
    edge: "ri_red k ?G T F F'" and terminal0: "ri_sc ?G T (RIPPar P F') V" by (elim exE conjE)
  have com: "ri_sc ?G T (RIPPar F' P) (RIPPar P F')"
    by (rule ri_sc_par_comm_wf, rule ri_red_subject, fact edge, rule ri_config_rep_proc, fact cp)
  have terminal: "ri_sc ?G T (RIPPar F' P) V" by (rule ri_sc.SCTrans, fact com, fact terminal0)
  have matched: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F' Q)) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F' Q))"
    by (rule ri_cpar_internal_left_match, fact cf, fact cp, fact cq, fact edge, fact terminal, fact related)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPPar F' Q)"], fact matched)
qed

end
