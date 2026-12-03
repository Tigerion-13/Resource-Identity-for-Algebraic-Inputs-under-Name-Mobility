theory RI_Causal_Local_Seal_BOut
  imports RI_Causal_Local_Seal
begin

lemma ri_causal_local_seal_own_match:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom H"
    and edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
    and move_a: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) A A'"
  shows "\<exists>B'. ri_weak_bout_at k G H T V u K a B' \<and> R G (H(a := Some K)) T A' B'"
proof -
  have lab_at: "ri_sem_output_label (RISNNOut u (RIHandle h))" by simp
  have ex_at: "\<exists>B. ri_sem_weak_out k G (H(h := Some K)) T Y (RISNNOut u (RIHandle h)) B \<and> R G (H(h := Some K)) T A B"
    by (rule ri_causal_local_out_match, fact child_obs, fact lab_at, fact edge_at)
  from ex_at obtain B where weak_at: "ri_sem_weak_out k G (H(h := Some K)) T Y (RISNNOut u (RIHandle h)) B"
    and rel_end: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u K a B'"
    and move_b: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) B B'"
    using ri_seal_weak_own_open[OF seal_y ref_at af weak_at] by (elim exE conjE)
  have field_at: "ri_nwss_world_at R G (H(h := Some K)) T A B" by (rule ri_admin_parts(6), fact adm, fact rel_end)
  have rel_new: "R G (H(a := Some K)) T A' B'" using field_at move_a move_b unfolding ri_nwss_world_at_def by blast
  show ?thesis by (rule exI[where x=B'], rule conjI, fact weak_new, fact rel_new)
qed

lemma ri_causal_local_seal_own_res_match:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom H"
    and edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
    and move_a: "ri_world_action G (H(h := Some K)) T G (H(a := Some K)) id (ri_single_move h a) A A'"
  shows "\<exists>D B'. ri_weak_bout_res k G H T V u K D \<and>
    ri_handle_res_open G H T K D a B' \<and> R G (H(a := Some K)) T A' B'"
proof -
  obtain B' where weak_at: "ri_weak_bout_at k G H T V u K a B'" and rel_end: "R G (H(a := Some K)) T A' B'"
    using ri_causal_local_seal_own_match[OF closed adm child_obs seal_y ref_at af edge_at move_a] by (elim exE conjE)
  let ?D = "ri_handle_res_class G H T K a B'"
  have bc: "B' \<in> ri_config_carrier G (H(a := Some K)) T"
    by (rule ri_weak_bout_at_parts(2), fact weak_at)
  have res_at: "ri_weak_bout_res k G H T V u K ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=a], rule exI[where x=B'], rule conjI, fact weak_at, rule refl)
  have open_at: "ri_handle_res_open G H T K ?D a B'" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact af, fact bc)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=B'], rule conjI, fact res_at, rule conjI, fact open_at, fact rel_end)
qed

lemma ri_causal_local_seal_foreign_match:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L a A"
    and seal_a: "ri_handle_seal G (H(a := Some L)) T h K A A'"
  shows "\<exists>B'. ri_weak_bout_at k G H T V u L a B' \<and>
    R G (H(a := Some L)) T A' B'"
proof -
  let ?J = "H(h := Some K)"
  let ?C = "ri_handle_res_class G ?J T L a A"
  have ac: "A \<in> ri_config_carrier G (?J(a := Some L)) T" by (rule ri_bout_class_target, fact edge_at)
  have carr_at: "?C \<in> ri_handle_res_carrier G ?J T L"
    by (rule ri_handle_res_carrier_intro, fact af, fact ac)
  have res_at: "ri_bout_res_step k G ?J T X u L ?C" unfolding ri_bout_res_step_def
    by (rule exI[where x=a], rule exI[where x=A], rule conjI, fact edge_at, rule refl)
  have open_a: "ri_handle_res_open G ?J T L ?C a A" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact af, fact ac)
  have ex_at: "\<exists>D M B. ri_weak_bout_res k G ?J T Y u L D \<and>
    ri_handle_res_open G ?J T L ?C a M \<and> ri_handle_res_open G ?J T L D a B \<and>
    R G (?J(a := Some L)) T M B"
    by (rule ri_causal_local_bout_match, fact child_obs, fact res_at, fact af)
  from ex_at obtain D M B where weak_at: "ri_weak_bout_res k G ?J T Y u L D"
    and open_m: "ri_handle_res_open G ?J T L ?C a M"
    and open_b: "ri_handle_res_open G ?J T L D a B"
    and rel_end: "R G (?J(a := Some L)) T M B" by (elim exE conjE)
  have alpha_m: "ri_handle_res_alpha G ?J T L a A a M" by (fact open_m[unfolded ri_handle_res_open_rep])
  have alpha_a: "ri_handle_res_alpha G ?J T L a A a A" by (fact open_a[unfolded ri_handle_res_open_rep])
  have eq_at: "M = A" by (rule ri_handle_res_alpha_unique, fact alpha_m, fact alpha_a)
  have dc: "D \<in> ri_handle_res_carrier G ?J T L" by (rule ri_weak_bout_res_target, fact weak_at)
  have weak_b: "ri_weak_bout_at k G ?J T Y u L a B"
    by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact dc, fact open_b, fact weak_at)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u L a B'"
    and seal_b: "ri_handle_seal G (H(a := Some L)) T h K B B'"
    using ri_seal_weak_foreign_open[OF seal_y ref_at af weak_b] by (elim exE conjE)
  have ah: "a \<noteq> h" using af unfolding ri_scope_dom_update by auto
  have comm_at: "(H(a := Some L))(h := Some K) = (?J(a := Some L))"
    by (rule ri_prom_distinct_updates, fact ah)
  have rel_mid: "R G ((H(a := Some L))(h := Some K)) T A B"
    unfolding comm_at by (fact rel_end[unfolded eq_at])
  have pair_new: "R G (H(a := Some L)) T A' B'"
    by (rule ri_causal_target_seal, fact closed, fact rel_mid, fact seal_a, fact seal_b)
  show ?thesis by (rule exI[where x=B'], rule conjI, fact weak_new, fact pair_new)
qed

lemma ri_causal_local_seal_foreign_res_match:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and bf: "b \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b A"
    and seal_a: "ri_handle_seal G (H(b := Some L)) T h K A A'"
    and carr_at: "C \<in> ri_handle_res_carrier G H T L"
    and open_b: "ri_handle_res_open G H T L C b A'"
    and open_a: "ri_handle_res_open G H T L C a M"
  shows "\<exists>D N. ri_weak_bout_res k G H T V u L D \<and>
    ri_handle_res_open G H T L D a N \<and> R G (H(a := Some L)) T M N"
proof -
  obtain B' where weak_at: "ri_weak_bout_at k G H T V u L b B'"
    and rel_mid: "R G (H(b := Some L)) T A' B'"
    using ri_causal_local_seal_foreign_match[OF closed adm child_obs seal_y ref_at bf edge_at seal_a] by (elim exE conjE)
  have bf0: "b \<notin> dom H" using bf unfolding ri_scope_dom_update by auto
  have af: "a \<notin> dom H" by (rule ri_handle_res_open_data(1), fact carr_at, fact open_a)
  have cls_at: "C = ri_handle_res_class G H T L b A'"
    by (rule ri_handle_res_open_data(3), fact carr_at, fact open_b)
  have al_a: "ri_handle_res_alpha G H T L b A' a M" by (fact open_a[unfolded cls_at ri_handle_res_open_rep])
  have bc: "B' \<in> ri_config_carrier G (H(b := Some L)) T" by (rule ri_weak_bout_at_parts(2), fact weak_at)
  have ex_at: "\<exists>N. ri_handle_res_alpha G H T L b B' a N"
    by (rule ri_handle_res_alpha_total, fact bf0, fact af, fact bc)
  from ex_at obtain N where al_b: "ri_handle_res_alpha G H T L b B' a N" by (elim exE)
  have field_at: "ri_nwss_world_at R G (H(b := Some L)) T A' B'"
    by (rule ri_admin_parts(6), fact adm, fact rel_mid)
  have act_a: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) A' M"
    by (rule ri_handle_res_alpha_parts(3), fact al_a)
  have act_b: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) B' N"
    by (rule ri_handle_res_alpha_parts(3), fact al_b)
  have rel_new: "R G (H(a := Some L)) T M N"
    using field_at act_a act_b unfolding ri_nwss_world_at_def by blast
  let ?D = "ri_handle_res_class G H T L b B'"
  have res_at: "ri_weak_bout_res k G H T V u L ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=b], rule exI[where x=B'], rule conjI, fact weak_at, rule refl)
  have op_at: "ri_handle_res_open G H T L ?D a N" unfolding ri_handle_res_open_rep by (fact al_b)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=N], rule conjI, fact res_at, rule conjI, fact op_at, fact rel_new)
qed

lemma ri_causal_local_open_pair_transport:
  fixes G :: "'d::fs ri_nctx"
  assumes adm: "ri_admin_closed R"
    and cc: "C \<in> ri_handle_res_carrier G H T L" and dc: "D \<in> ri_handle_res_carrier G H T L"
    and cb: "ri_handle_res_open G H T L C b A" and db: "ri_handle_res_open G H T L D b B"
    and ca: "ri_handle_res_open G H T L C a M" and af: "a \<notin> dom H"
    and rel_at: "R G (H(b := Some L)) T A B"
  shows "\<exists>N. ri_handle_res_open G H T L D a N \<and> R G (H(a := Some L)) T M N"
proof -
  have bf: "b \<notin> dom H" by (rule ri_handle_res_open_data(1), fact cc, fact cb)
  have bc: "B \<in> ri_config_carrier G (H(b := Some L)) T" by (rule ri_handle_res_open_data(2), fact dc, fact db)
  have cls_c: "C = ri_handle_res_class G H T L b A" by (rule ri_handle_res_open_data(3), fact cc, fact cb)
  have cls_d: "D = ri_handle_res_class G H T L b B" by (rule ri_handle_res_open_data(3), fact dc, fact db)
  have al_a: "ri_handle_res_alpha G H T L b A a M" by (fact ca[unfolded cls_c ri_handle_res_open_rep])
  have ex_at: "\<exists>N. ri_handle_res_alpha G H T L b B a N" by (rule ri_handle_res_alpha_total, fact bf, fact af, fact bc)
  from ex_at obtain N where al_b: "ri_handle_res_alpha G H T L b B a N" by (elim exE)
  have act_a: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) A M"
    by (rule ri_handle_res_alpha_parts(3), fact al_a)
  have act_b: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) B N"
    by (rule ri_handle_res_alpha_parts(3), fact al_b)
  have field_at: "ri_nwss_world_at R G (H(b := Some L)) T A B"
    by (rule ri_admin_parts(6), fact adm, fact rel_at)
  have rel_new: "R G (H(a := Some L)) T M N" using field_at act_a act_b unfolding ri_nwss_world_at_def by blast
  have op_at: "ri_handle_res_open G H T L D a N" unfolding cls_d ri_handle_res_open_rep by (fact al_b)
  show ?thesis by (rule exI[where x=N], rule conjI, fact op_at, fact rel_new)
qed

lemma ri_causal_local_seal_bout:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and adm: "ri_admin_closed R"
    and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_bout_at k R G H T U V"
proof (unfold ri_nwss_bout_at_def, intro allI impI)
  fix u L C a
  assume st: "ri_bout_res_step k G H T U u L C" and af: "a \<notin> dom H"
  have cc: "C \<in> ri_handle_res_carrier G H T L" by (rule ri_bout_res_step_target, fact st)
  have ex_a: "\<exists>!M. ri_handle_res_open G H T L C a M" by (rule ri_handle_res_open_total_unique, fact cc, fact af)
  from ex_a obtain M where ca: "ri_handle_res_open G H T L C a M" by (elim ex1E)
  from sx obtain c P where cp: "ri_config_rep G (H(h := Some K)) T c P" unfolding ri_handle_seal_def ri_config_graph_def by (elim conjE exE)
  have fh: "finite (dom (H(h := Some K)))" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have fin: "finite (atom ` dom (H(h := Some K)))" using fh by simp
  obtain b :: ri_handle where avoid: "atom b \<notin> atom ` dom (H(h := Some K))" by (rule obtain_at_base[OF fin])
  have bf: "b \<notin> dom (H(h := Some K))" using avoid by auto
  have bf0: "b \<notin> dom H" using bf unfolding ri_scope_dom_update by auto
  have ex_b: "\<exists>!M'. ri_handle_res_open G H T L C b M'" by (rule ri_handle_res_open_total_unique, fact cc, fact bf0)
  from ex_b obtain M' where cb: "ri_handle_res_open G H T L C b M'" by (elim ex1E)
  have opened_step: "ri_bout_class_step k G H T U u L b M'" by (rule ri_bout_res_step_open, fact st, fact cb)
  have ref_at: "u \<in> ri_refs G H" by (fact opened_step[unfolded ri_bout_class_step_def, THEN conjunct1])
  have cases_at: "(K = L \<and> (\<exists>A. ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A \<and>
      ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M')) \<or>
    (\<exists>A. ri_bout_class_step k G (H(h := Some K)) T X u L b A \<and>
      ri_handle_seal G (H(b := Some L)) T h K A M')"
    by (rule ri_seal_bout_class_inversion, fact sx, fact bf, fact opened_step)
  from cases_at show "\<exists>D A B. ri_weak_bout_res k G H T V u L D \<and>
      ri_handle_res_open G H T L C a A \<and> ri_handle_res_open G H T L D a B \<and>
      R G (H(a := Some L)) T A B"
  proof (rule disjE)
    assume own_at: "K = L \<and> (\<exists>A. ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A \<and>
      ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M')"
    have kinds: "K = L" by (fact own_at[THEN conjunct1])
    from own_at[THEN conjunct2] obtain A where edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
      and move_at: "ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M'" by (elim exE conjE)
    have ex_at: "\<exists>D B. ri_weak_bout_res k G H T V u K D \<and>
      ri_handle_res_open G H T K D b B \<and> R G (H(b := Some K)) T M' B"
      by (rule ri_causal_local_seal_own_res_match, fact closed, fact adm, fact child_obs, fact sy, fact ref_at, fact bf0, fact edge_at, fact move_at)
    from ex_at[unfolded kinds] obtain D B where weak_at: "ri_weak_bout_res k G H T V u L D"
      and db: "ri_handle_res_open G H T L D b B" and rel_mid: "R G (H(b := Some L)) T M' B" by (elim exE conjE)
    have dc: "D \<in> ri_handle_res_carrier G H T L" by (rule ri_weak_bout_res_target, fact weak_at)
    have rel_img: "R G (H(b := Some L)) T M' B" by (fact rel_mid)
    have ex_n: "\<exists>N. ri_handle_res_open G H T L D a N \<and> R G (H(a := Some L)) T M N"
      by (rule ri_causal_local_open_pair_transport, fact adm, fact cc, fact dc, fact cb, fact db, fact ca, fact af, fact rel_img)
    from ex_n obtain N where da: "ri_handle_res_open G H T L D a N" and rel_new: "R G (H(a := Some L)) T M N" by (elim exE conjE)
    show ?thesis by (rule exI[where x=D], rule exI[where x=M], rule exI[where x=N], rule conjI, fact weak_at, rule conjI, fact ca, rule conjI, fact da, fact rel_new)
  next
    assume foreign_at: "\<exists>A. ri_bout_class_step k G (H(h := Some K)) T X u L b A \<and>
      ri_handle_seal G (H(b := Some L)) T h K A M'"
    from foreign_at obtain A where child_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b A"
      and seal_at: "ri_handle_seal G (H(b := Some L)) T h K A M'" by (elim exE conjE)
    have ex_at: "\<exists>D N. ri_weak_bout_res k G H T V u L D \<and>
      ri_handle_res_open G H T L D a N \<and> R G (H(a := Some L)) T M N"
      by (rule ri_causal_local_seal_foreign_res_match, fact closed, fact adm, fact child_obs, fact sy, fact ref_at, fact bf,
          fact child_at, fact seal_at, fact cc, fact cb, fact ca)
    from ex_at obtain D N where weak_at: "ri_weak_bout_res k G H T V u L D"
      and da: "ri_handle_res_open G H T L D a N" and rel_new: "R G (H(a := Some L)) T M N" by (elim exE conjE)
    show ?thesis by (rule exI[where x=D], rule exI[where x=M], rule exI[where x=N], rule conjI, fact weak_at, rule conjI, fact ca, rule conjI, fact da, fact rel_new)
  qed
qed


end
