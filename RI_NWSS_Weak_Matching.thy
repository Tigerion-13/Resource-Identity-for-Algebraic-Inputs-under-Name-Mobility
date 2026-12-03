theory RI_NWSS_Weak_Matching
  imports RI_NWSS_Reflexivity
begin

text \<open>Weak matching for an arbitrary actual NWSS family, without
transitivity or context closure. Bound output tails stay in the opened world.\<close>
lemma ri_nwss_out_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and label_at: "ri_sem_output_label l" and step_at: "ri_nb_class_step k G H T X l A"
  shows "\<exists>B. ri_sem_weak_out k G H T Y l B \<and> R G H T A B"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_out_at k R G H T X Y" by (rule ri_nwss_obligations_parts(4), fact obs_at)
  show ?thesis using field_at label_at step_at unfolding ri_nwss_out_at_def by blast
qed

lemma ri_nwss_bout_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and step_at: "ri_bout_res_step k G H T X u K C" and fresh_at: "a \<notin> dom H"
  shows "\<exists>D A B. ri_weak_bout_res k G H T Y u K D \<and> ri_handle_res_open G H T K C a A \<and>
    ri_handle_res_open G H T K D a B \<and> R G (H(a := Some K)) T A B"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_bout_at k R G H T X Y" by (rule ri_nwss_obligations_parts(5), fact obs_at)
  show ?thesis using field_at step_at fresh_at unfolding ri_nwss_bout_at_def by blast
qed

lemma ri_sem_weak_out_prepend:
  assumes pre_at: "ri_sem_tau_star k G H T X A" and weak_at: "ri_sem_weak_out k G H T A l B"
  shows "ri_sem_weak_out k G H T X l B"
proof -
  from weak_at obtain U V where label_at: "ri_sem_output_label l" and pre_mid: "ri_sem_tau_star k G H T A U"
    and step_at: "ri_nb_class_step k G H T U l V" and post_at: "ri_sem_tau_star k G H T V B"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  show ?thesis unfolding ri_sem_weak_out_def
    by (rule conjI, fact label_at, rule exI[where x=U], rule exI[where x=V], rule conjI,
        rule ri_sem_tau_star_trans, fact pre_at, fact pre_mid, rule conjI, fact step_at, fact post_at)
qed

lemma ri_sem_weak_out_append:
  assumes weak_at: "ri_sem_weak_out k G H T X l A" and post_at: "ri_sem_tau_star k G H T A B"
  shows "ri_sem_weak_out k G H T X l B"
proof -
  from weak_at obtain U V where label_at: "ri_sem_output_label l" and pre_mid: "ri_sem_tau_star k G H T X U"
    and step_at: "ri_nb_class_step k G H T U l V" and post_mid: "ri_sem_tau_star k G H T V A"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  show ?thesis unfolding ri_sem_weak_out_def
    by (rule conjI, fact label_at, rule exI[where x=U], rule exI[where x=V], rule conjI, fact pre_mid,
        rule conjI, fact step_at, rule ri_sem_tau_star_trans, fact post_mid, fact post_at)
qed

lemma ri_nwss_weak_out_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and weak_at: "ri_sem_weak_out k G H T X l A"
  shows "\<exists>B. ri_sem_weak_out k G H T Y l B \<and> R G H T A B"
proof -
  from weak_at obtain U V where label_at: "ri_sem_output_label l" and pre_at: "ri_sem_tau_star k G H T X U"
    and step_at: "ri_nb_class_step k G H T U l V" and post_at: "ri_sem_tau_star k G H T V A"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  obtain U' where pre_def: "ri_sem_tau_star k G H T Y U'" and rel_mid: "R G H T U U'"
    using ri_nwss_tau_star_match[OF family_at rel_at pre_at] by (elim exE conjE)
  obtain V' where vis_def: "ri_sem_weak_out k G H T U' l V'" and rel_vis: "R G H T V V'"
    using ri_nwss_out_match[OF family_at rel_mid label_at step_at] by (elim exE conjE)
  obtain B where post_def: "ri_sem_tau_star k G H T V' B" and rel_end: "R G H T A B"
    using ri_nwss_tau_star_match[OF family_at rel_vis post_at] by (elim exE conjE)
  have mid_at: "ri_sem_weak_out k G H T Y l V'" by (rule ri_sem_weak_out_prepend, fact pre_def, fact vis_def)
  show ?thesis by (rule exI[where x=B], rule conjI, rule ri_sem_weak_out_append, fact mid_at, fact post_def, fact rel_end)
qed

lemma ri_weak_bout_at_prepend:
  assumes pre_at: "ri_sem_tau_star k G H T X A" and weak_at: "ri_weak_bout_at k G H T A u K a B"
  shows "ri_weak_bout_at k G H T X u K a B"
proof -
  from weak_at obtain U V where pre_mid: "ri_sem_tau_star k G H T A U"
    and step_at: "ri_bout_class_step k G H T U u K a V" and post_at: "ri_sem_tau_star k G (H(a := Some K)) T V B"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  show ?thesis unfolding ri_weak_bout_at_def
    by (rule exI[where x=U], rule exI[where x=V], rule conjI, rule ri_sem_tau_star_trans, fact pre_at, fact pre_mid,
        rule conjI, fact step_at, fact post_at)
qed

lemma ri_weak_bout_at_append:
  assumes weak_at: "ri_weak_bout_at k G H T X u K a A" and post_at: "ri_sem_tau_star k G (H(a := Some K)) T A B"
  shows "ri_weak_bout_at k G H T X u K a B"
proof -
  from weak_at obtain U V where pre_mid: "ri_sem_tau_star k G H T X U"
    and step_at: "ri_bout_class_step k G H T U u K a V" and post_mid: "ri_sem_tau_star k G (H(a := Some K)) T V A"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  show ?thesis unfolding ri_weak_bout_at_def
    by (rule exI[where x=U], rule exI[where x=V], rule conjI, fact pre_mid,
        rule conjI, fact step_at, rule ri_sem_tau_star_trans, fact post_mid, fact post_at)
qed

lemma ri_nwss_weak_bout_at_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and weak_at: "ri_weak_bout_at k G H T X u K a A"
  shows "\<exists>B. ri_weak_bout_at k G H T Y u K a B \<and> R G (H(a := Some K)) T A B"
proof -
  from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T X U"
    and step_at: "ri_bout_class_step k G H T U u K a V" and post_at: "ri_sem_tau_star k G (H(a := Some K)) T V A"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  have fresh_at: "a \<notin> dom H" by (rule ri_weak_bout_at_parts(1), fact weak_at)
  have vc: "V \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_bout_class_target, fact step_at)
  let ?C = "ri_handle_res_class G H T K a V"
  have cc: "?C \<in> ri_handle_res_carrier G H T K" by (rule ri_handle_res_carrier_intro, fact fresh_at, fact vc)
  have open_at: "ri_handle_res_open G H T K ?C a V" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact fresh_at, fact vc)
  have strong_at: "ri_bout_res_step k G H T U u K ?C" unfolding ri_bout_res_step_def
    by (rule exI[where x=a], rule exI[where x=V], rule conjI, fact step_at, rule refl)
  obtain U' where pre_def: "ri_sem_tau_star k G H T Y U'" and rel_mid: "R G H T U U'"
    using ri_nwss_tau_star_match[OF family_at rel_at pre_at] by (elim exE conjE)
  obtain D M N where vis_def: "ri_weak_bout_res k G H T U' u K D" and open_mid: "ri_handle_res_open G H T K ?C a M"
    and open_def: "ri_handle_res_open G H T K D a N" and rel_vis: "R G (H(a := Some K)) T M N"
    using ri_nwss_bout_match[OF family_at rel_mid strong_at fresh_at] by (elim exE conjE)
  have eq_at: "M = V"
  proof -
    have uniq_at: "\<exists>!Z. ri_handle_res_open G H T K ?C a Z" by (rule ri_handle_res_open_total_unique, fact cc, fact fresh_at)
    from uniq_at open_mid open_at show ?thesis by blast
  qed
  have dc: "D \<in> ri_handle_res_carrier G H T K" by (rule ri_weak_bout_res_target, fact vis_def)
  have vis_open: "ri_weak_bout_at k G H T U' u K a N" by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact dc, fact open_def, fact vis_def)
  obtain B where post_def: "ri_sem_tau_star k G (H(a := Some K)) T N B" and rel_end: "R G (H(a := Some K)) T A B"
    using ri_nwss_tau_star_match[OF family_at rel_vis[unfolded eq_at] post_at] by (elim exE conjE)
  have mid_at: "ri_weak_bout_at k G H T Y u K a N" by (rule ri_weak_bout_at_prepend, fact pre_def, fact vis_open)
  show ?thesis by (rule exI[where x=B], rule conjI, rule ri_weak_bout_at_append, fact mid_at, fact post_def, fact rel_end)
qed

lemma ri_nwss_weak_bout_res_match:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and weak_at: "ri_weak_bout_res k G H T X u K C" and fresh_at: "a \<notin> dom H"
  shows "\<exists>D A B. ri_weak_bout_res k G H T Y u K D \<and> ri_handle_res_open G H T K C a A \<and>
    ri_handle_res_open G H T K D a B \<and> R G (H(a := Some K)) T A B"
proof -
  have cc: "C \<in> ri_handle_res_carrier G H T K" by (rule ri_weak_bout_res_target, fact weak_at)
  obtain A where open_at: "ri_handle_res_open G H T K C a A"
    using ri_handle_res_open_total_unique[OF cc fresh_at] by (elim ex1E)
  have at_a: "ri_weak_bout_at k G H T X u K a A" by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact cc, fact open_at, fact weak_at)
  obtain B where matched_at: "ri_weak_bout_at k G H T Y u K a B" and rel_end: "R G (H(a := Some K)) T A B"
    using ri_nwss_weak_bout_at_match[OF family_at rel_at at_a] by (elim exE conjE)
  let ?D = "ri_handle_res_class G H T K a B"
  have bc: "B \<in> ri_config_carrier G (H(a := Some K)) T" by (rule ri_weak_bout_at_parts(2), fact matched_at)
  have open_def: "ri_handle_res_open G H T K ?D a B" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact fresh_at, fact bc)
  have weak_def: "ri_weak_bout_res k G H T Y u K ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=a], rule exI[where x=B], rule conjI, fact matched_at, rule refl)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=A], rule exI[where x=B], rule conjI, fact weak_def,
      rule conjI, fact open_at, rule conjI, fact open_def, fact rel_end)
qed

end
