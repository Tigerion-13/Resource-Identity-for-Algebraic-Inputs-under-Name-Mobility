theory RI_NWSS_Seal_BOut_Field
  imports RI_Seal_Semantic_BOut_Inversion
begin

lemma ri_seal_image_open_pair_transport:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R"
    and cc: "C \<in> ri_handle_res_carrier G H T L" and dc: "D \<in> ri_handle_res_carrier G H T L"
    and cb: "ri_handle_res_open G H T L C b A" and db: "ri_handle_res_open G H T L D b B"
    and ca: "ri_handle_res_open G H T L C a M" and af: "a \<notin> dom H"
    and rel_at: "ri_nwss_seal_image R G (H(b := Some L)) T A B"
  shows "\<exists>N. ri_handle_res_open G H T L D a N \<and> ri_nwss_seal_image R G (H(a := Some L)) T M N"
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
  have field_at: "ri_nwss_world_at (ri_nwss_seal_image R) G (H(b := Some L)) T A B"
    by (rule ri_nwss_seal_image_world, fact family_at, fact rel_at)
  have rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T M N" using field_at act_a act_b unfolding ri_nwss_world_at_def by blast
  have op_at: "ri_handle_res_open G H T L D a N" unfolding cls_d ri_handle_res_open_rep by (fact al_b)
  show ?thesis by (rule exI[where x=N], rule conjI, fact op_at, fact rel_new)
qed

text \<open>The selected-owner consumers of RI6c9/10 now receive their
endpoint certificates from arbitrary actual outer BOut transitions.
The auxiliary opening b is fresh in the inner world. The final opening
a is arbitrary in the outer world, including the old handle h.\<close>
lemma ri_nwss_seal_bout_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V"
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
      ri_nwss_seal_image R G (H(a := Some L)) T A B"
  proof (rule disjE)
    assume own_at: "K = L \<and> (\<exists>A. ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A \<and>
      ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M')"
    have kinds: "K = L" by (fact own_at[THEN conjunct1])
    from own_at[THEN conjunct2] obtain A where edge_at: "ri_nb_class_step k G (H(h := Some K)) T X (RISNNOut u (RIHandle h)) A"
      and move_at: "ri_world_action G (H(h := Some K)) T G (H(b := Some K)) id (ri_single_move h b) A M'" by (elim exE conjE)
    have ex_at: "\<exists>D B. ri_weak_bout_res k G H T V u K D \<and>
      ri_handle_res_open G H T K D b B \<and> R G (H(b := Some K)) T M' B"
      by (rule ri_nwss_seal_own_res_match, fact family_at, fact rel_at, fact sy, fact ref_at, fact bf0, fact edge_at, fact move_at)
    from ex_at[unfolded kinds] obtain D B where weak_at: "ri_weak_bout_res k G H T V u L D"
      and db: "ri_handle_res_open G H T L D b B" and rel_mid: "R G (H(b := Some L)) T M' B" by (elim exE conjE)
    have dc: "D \<in> ri_handle_res_carrier G H T L" by (rule ri_weak_bout_res_target, fact weak_at)
    have rel_img: "ri_nwss_seal_image R G (H(b := Some L)) T M' B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_mid)
    have ex_n: "\<exists>N. ri_handle_res_open G H T L D a N \<and> ri_nwss_seal_image R G (H(a := Some L)) T M N"
      by (rule ri_seal_image_open_pair_transport, fact family_at, fact cc, fact dc, fact cb, fact db, fact ca, fact af, fact rel_img)
    from ex_n obtain N where da: "ri_handle_res_open G H T L D a N" and rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T M N" by (elim exE conjE)
    show ?thesis by (rule exI[where x=D], rule exI[where x=M], rule exI[where x=N], rule conjI, fact weak_at, rule conjI, fact ca, rule conjI, fact da, fact rel_new)
  next
    assume foreign_at: "\<exists>A. ri_bout_class_step k G (H(h := Some K)) T X u L b A \<and>
      ri_handle_seal G (H(b := Some L)) T h K A M'"
    from foreign_at obtain A where child_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b A"
      and seal_at: "ri_handle_seal G (H(b := Some L)) T h K A M'" by (elim exE conjE)
    have ex_at: "\<exists>D N. ri_weak_bout_res k G H T V u L D \<and>
      ri_handle_res_open G H T L D a N \<and> ri_nwss_seal_image R G (H(a := Some L)) T M N"
      by (rule ri_nwss_seal_foreign_res_match, fact family_at, fact rel_at, fact sy, fact ref_at, fact bf,
          fact child_at, fact seal_at, fact cc, fact cb, fact ca)
    from ex_at obtain D N where weak_at: "ri_weak_bout_res k G H T V u L D"
      and da: "ri_handle_res_open G H T L D a N" and rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T M N" by (elim exE conjE)
    show ?thesis by (rule exI[where x=D], rule exI[where x=M], rule exI[where x=N], rule conjI, fact weak_at, rule conjI, fact ca, rule conjI, fact da, fact rel_new)
  qed
qed

lemma ri_nwss_seal_image_bout:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_bout_at k R G H T U V" by (rule ri_nwss_obligations_parts(5), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_bout_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_bout_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_bout_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_bout_world:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_bout, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_world, fact family_at, fact pair_at)

end
