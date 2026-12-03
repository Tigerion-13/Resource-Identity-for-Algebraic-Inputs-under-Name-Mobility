theory RI_NWSS_Barb_Preservation
  imports RI_Barb_Output_Equivalence
begin

text \<open>Lift (B.74) through the actual chart and residual operations.
The reached defender observation is at the PRE-output state, not the
consumed derivative. No independent barb field is added to NWSS.\<close>
lemma ri_sem_value_output_barb:
  assumes step_at: "ri_nb_class_step k G H T X (RISNVOut u v) A"
  shows "ri_sem_barb G H T X u"
proof -
  from step_at obtain c P Q where ok_at: "ri_nb_ok G H T (RISNVOut u v)" and rep_at: "ri_config_rep G H T c P"
    and src_eq: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c (RISNVOut u v)) Q"
    unfolding ri_nb_class_step_def by (elim conjE exE)
  have ref_at: "u \<in> ri_refs G H" by (rule ri_nb_vout_mem, fact ok_at)
  show ?thesis unfolding src_eq
    by (rule ri_sem_barb_rep[THEN iffD2], fact rep_at, fact ref_at, rule ri_lts_output_barb,
        fact raw_at[unfolded ri_nb_realize.simps], simp)
qed

lemma ri_sem_name_output_barb:
  assumes step_at: "ri_nb_class_step k G H T X (RISNNOut u w) A"
  shows "ri_sem_barb G H T X u"
proof -
  from step_at obtain c P Q where ok_at: "ri_nb_ok G H T (RISNNOut u w)" and rep_at: "ri_config_rep G H T c P"
    and src_eq: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c (RISNNOut u w)) Q"
    unfolding ri_nb_class_step_def by (elim conjE exE)
  have ref_at: "u \<in> ri_refs G H" by (rule ri_nb_nout_mem(1), fact ok_at)
  show ?thesis unfolding src_eq
    by (rule ri_sem_barb_rep[THEN iffD2], fact rep_at, fact ref_at, rule ri_lts_output_barb,
        fact raw_at[unfolded ri_nb_realize.simps], simp)
qed

lemma ri_sem_bound_output_barb:
  assumes step_at: "ri_bout_class_step k G H T X u K a A"
  shows "ri_sem_barb G H T X u"
proof -
  from step_at obtain c P m Q where ref_at: "u \<in> ri_refs G H" and rep_at: "ri_config_rep G H T c P"
    and src_eq: "X = ri_config_class G H T c P"
    and raw_at: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
    unfolding ri_bout_class_step_def by (elim conjE exE)
  show ?thesis unfolding src_eq
    by (rule ri_sem_barb_rep[THEN iffD2], fact rep_at, fact ref_at, rule ri_lts_output_barb, fact raw_at, simp)
qed

lemma ri_sem_barb_enabled:
  fixes G :: "'d::fs ri_nctx"
  assumes hit_at: "ri_sem_barb G H T X u"
  shows "(\<exists>v A. ri_nb_class_step k G H T X (RISNVOut u v) A) \<or>
    (\<exists>w A. ri_nb_class_step k G H T X (RISNNOut u w) A) \<or>
    (\<exists>K C. ri_bout_res_step k G H T X u K C)"
proof -
  from hit_at obtain c P where ref_at: "u \<in> ri_refs G H" and rep_at: "ri_config_rep G H T c P"
    and src_eq: "X = ri_config_class G H T c P"
    and raw_hit: "ri_barb (ri_chart_env G H c) T P (ri_realize_ref c u)"
    unfolding ri_sem_barb_def by (elim conjE exE)
  have exists_at: "\<exists>l Q. ri_raw_output_on (ri_realize_ref c u) l \<and>
      ri_lts k (ri_chart_env G H c) T P l Q"
    by (rule ri_barb_output_forward, fact raw_hit)
  from exists_at obtain l Q where out_at: "ri_raw_output_on (ri_realize_ref c u) l"
    and edge_at: "ri_lts k (ri_chart_env G H c) T P l Q" by (elim exE conjE)
  have chart_at: "ri_chart_ok G H c" by (rule ri_config_rep_chart, fact rep_at)
  have ref_eq: "ri_chart_env G H c (ri_realize_ref c u) = ri_ref_kind G H u"
    by (rule ri_chart_ref_at, fact chart_at, fact ref_at)
  have label_at: "ri_action_wf (ri_chart_env G H c) T l" by (rule ri_lts_label, fact edge_at)
  show ?thesis
  proof (cases l)
    case RITau then show ?thesis using out_at by simp
  next
    case RIANIn then show ?thesis using out_at by simp
  next
    case RIADemand then show ?thesis using out_at by simp
  next
    case (RIAVOut a v)
    have name_eq: "a = ri_realize_ref c u" using out_at unfolding RIAVOut by simp
    have ok_at: "ri_nb_ok G H T (RISNVOut u v)" unfolding ri_nb_ok.simps
      by (fact label_at[unfolded RIAVOut name_eq ri_action_wf.simps ref_eq])
    have raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c (RISNVOut u v)) Q"
      unfolding ri_nb_realize.simps by (fact edge_at[unfolded RIAVOut name_eq])
    have st_at: "ri_nb_class_step k G H T X (RISNVOut u v) (ri_config_class G H T c Q)" unfolding src_eq
      by (rule ri_nb_class_step_intro[where l="RISNVOut u v", unfolded ri_nb_target.simps], fact rep_at, fact ok_at, fact raw_at)
    show ?thesis by (rule disjI1, rule exI[where x=v], rule exI, fact st_at)
  next
    case (RIANOut a b)
    have name_eq: "a = ri_realize_ref c u" using out_at unfolding RIANOut by simp
    note typed_at = label_at[unfolded RIANOut name_eq ri_action_wf.simps ref_eq]
    have obj_at: "b \<in> dom (ri_chart_env G H c)" by (fact typed_at[THEN conjunct2])
    have im_at: "b \<in> ri_realize_ref c ` ri_refs G H" by (fact obj_at[unfolded ri_chart_ref_image[symmetric]])
    from im_at obtain w where w_at: "w \<in> ri_refs G H" and obj_eq: "b = ri_realize_ref c w" by (elim imageE)
    have ok_at: "ri_nb_ok G H T (RISNNOut u w)" unfolding ri_nb_ok.simps by (rule conjI, fact typed_at[THEN conjunct1], fact w_at)
    have raw_at: "ri_lts k (ri_chart_env G H c) T P (ri_nb_realize c (RISNNOut u w)) Q"
      unfolding ri_nb_realize.simps by (fact edge_at[unfolded RIANOut name_eq obj_eq])
    have st_at: "ri_nb_class_step k G H T X (RISNNOut u w) (ri_config_class G H T c Q)" unfolding src_eq
      by (rule ri_nb_class_step_intro[where l="RISNNOut u w", unfolded ri_nb_target.simps], fact rep_at, fact ok_at, fact raw_at)
    show ?thesis by (rule disjI2, rule disjI1, rule exI[where x=w], rule exI, fact st_at)
  next
    case (RIABOut a m K)
    have name_eq: "a = ri_realize_ref c u" using out_at unfolding RIABOut by simp
    have world_at: "ri_world_wf G H T" by (rule ri_config_rep_world, fact rep_at)
    have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact world_at)
    have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
    obtain h :: ri_handle where atom_at: "atom h \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
    have fresh_at: "h \<notin> dom H" using atom_at by auto
    have raw_at: "ri_lts k (ri_chart_env G H c) T P (RIABOut (ri_realize_ref c u) m K) Q"
      by (fact edge_at[unfolded RIABOut name_eq])
    have st_at: "ri_bout_res_step k G H T X u K (ri_handle_res_class G H T K h (ri_config_class G (H(h := Some K)) T (c(h := m)) Q))"
      unfolding src_eq by (rule ri_bout_res_step_rep[THEN iffD2], fact rep_at, fact ref_at, fact fresh_at,
          rule exI[where x=m], rule exI[where x=Q], rule conjI, fact raw_at, rule refl)
    show ?thesis by (rule disjI2, rule disjI2, rule exI[where x=K], rule exI, fact st_at)
  qed
qed

lemma ri_sem_weak_barb_prepend:
  assumes path_at: "ri_sem_tau_star k G H T X Y" and hit_at: "ri_sem_weak_barb k G H T Y u"
  shows "ri_sem_weak_barb k G H T X u"
proof -
  from hit_at obtain Z where tail_at: "ri_sem_tau_star k G H T Y Z" and barb_at: "ri_sem_barb G H T Z u"
    unfolding ri_sem_weak_barb_def by (elim exE conjE)
  show ?thesis unfolding ri_sem_weak_barb_def by (rule exI[where x=Z], rule conjI, rule ri_sem_tau_star_trans, fact path_at, fact tail_at, fact barb_at)
qed

lemma ri_sem_weak_value_barb:
  assumes weak_at: "ri_sem_weak_out k G H T X (RISNVOut u v) A"
  shows "ri_sem_weak_barb k G H T X u"
proof -
  from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T X U" and edge_at: "ri_nb_class_step k G H T U (RISNVOut u v) V"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  show ?thesis unfolding ri_sem_weak_barb_def by (rule exI[where x=U], rule conjI, fact pre_at, rule ri_sem_value_output_barb, fact edge_at)
qed

lemma ri_sem_weak_name_barb:
  assumes weak_at: "ri_sem_weak_out k G H T X (RISNNOut u w) A"
  shows "ri_sem_weak_barb k G H T X u"
proof -
  from weak_at obtain U V where pre_at: "ri_sem_tau_star k G H T X U" and edge_at: "ri_nb_class_step k G H T U (RISNNOut u w) V"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  show ?thesis unfolding ri_sem_weak_barb_def by (rule exI[where x=U], rule conjI, fact pre_at, rule ri_sem_name_output_barb, fact edge_at)
qed

lemma ri_sem_weak_bound_barb:
  assumes weak_at: "ri_weak_bout_res k G H T X u K C"
  shows "ri_sem_weak_barb k G H T X u"
proof -
  from weak_at obtain a A where open_step: "ri_weak_bout_at k G H T X u K a A" unfolding ri_weak_bout_res_def by (elim exE conjE)
  from open_step obtain U V where pre_at: "ri_sem_tau_star k G H T X U" and edge_at: "ri_bout_class_step k G H T U u K a V"
    unfolding ri_weak_bout_at_def by (elim exE conjE)
  show ?thesis unfolding ri_sem_weak_barb_def by (rule exI[where x=U], rule conjI, fact pre_at, rule ri_sem_bound_output_barb, fact edge_at)
qed

lemma ri_nwss_barb_match:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y" and hit_at: "ri_sem_barb G H T X u"
  shows "ri_sem_weak_barb k G H T Y u"
proof -
  from ri_sem_barb_enabled[OF hit_at, where k=k] show ?thesis
  proof (elim disjE exE)
    fix v A assume step_at: "ri_nb_class_step k G H T X (RISNVOut u v) A"
    have label_at: "ri_sem_output_label (RISNVOut u v)" by simp
    obtain B where weak_at: "ri_sem_weak_out k G H T Y (RISNVOut u v) B"
      using ri_nwss_out_match[OF family_at rel_at label_at step_at] by (elim exE conjE)
    show ?thesis by (rule ri_sem_weak_value_barb, fact weak_at)
  next
    fix w A assume step_at: "ri_nb_class_step k G H T X (RISNNOut u w) A"
    have label_at: "ri_sem_output_label (RISNNOut u w)" by simp
    obtain B where weak_at: "ri_sem_weak_out k G H T Y (RISNNOut u w) B"
      using ri_nwss_out_match[OF family_at rel_at label_at step_at] by (elim exE conjE)
    show ?thesis by (rule ri_sem_weak_name_barb, fact weak_at)
  next
    fix K C assume step_at: "ri_bout_res_step k G H T X u K C"
    have xc: "X \<in> ri_config_carrier G H T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
    have world_at: "ri_world_wf G H T" by (rule ri_config_carrier_world, fact xc)
    have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), fact world_at)
    have fa: "finite (atom ` dom H)" by (rule finite_imageI, fact fh)
    obtain a :: ri_handle where atom_at: "atom a \<notin> atom ` dom H" by (rule obtain_at_base[OF fa])
    have fresh_at: "a \<notin> dom H" using atom_at by auto
    obtain D where weak_at: "ri_weak_bout_res k G H T Y u K D"
      using ri_nwss_bout_match[OF family_at rel_at step_at fresh_at] by (elim exE conjE)
    show ?thesis by (rule ri_sem_weak_bound_barb, fact weak_at)
  qed
qed

lemma ri_nwss_weak_barb_forward:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y" and hit_at: "ri_sem_weak_barb k G H T X u"
  shows "ri_sem_weak_barb k G H T Y u"
proof -
  from hit_at obtain A where path_at: "ri_sem_tau_star k G H T X A" and barb_at: "ri_sem_barb G H T A u"
    unfolding ri_sem_weak_barb_def by (elim exE conjE)
  obtain B where path_def: "ri_sem_tau_star k G H T Y B" and rel_end: "R G H T A B"
    using ri_nwss_tau_star_match[OF family_at rel_at path_at] by (elim exE conjE)
  have hit_def: "ri_sem_weak_barb k G H T B u" by (rule ri_nwss_barb_match, fact family_at, fact rel_end, fact barb_at)
  show ?thesis by (rule ri_sem_weak_barb_prepend, fact path_def, fact hit_def)
qed

lemma ri_nwss_weak_barb_iff:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
  shows "ri_sem_weak_barb k G H T X u \<longleftrightarrow> ri_sem_weak_barb k G H T Y u"
proof (rule iffI)
  assume hit_at: "ri_sem_weak_barb k G H T X u"
  show "ri_sem_weak_barb k G H T Y u" by (rule ri_nwss_weak_barb_forward, fact family_at, fact rel_at, fact hit_at)
next
  assume hit_at: "ri_sem_weak_barb k G H T Y u"
  have reverse_at: "R G H T Y X" by (rule ri_nwss_parts(3), fact family_at, fact rel_at)
  show "ri_sem_weak_barb k G H T X u" by (rule ri_nwss_weak_barb_forward, fact family_at, fact reverse_at, fact hit_at)
qed

lemma ri_nwss_equiv_weak_barb_iff:
  assumes rel_at: "ri_nwss_equiv k G H T X Y"
  shows "ri_sem_weak_barb k G H T X u \<longleftrightarrow> ri_sem_weak_barb k G H T Y u"
  by (rule ri_nwss_weak_barb_iff, rule ri_nwss_equiv_is_nwss, fact rel_at)

end
