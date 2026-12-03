theory RI_NWSS_Seal_VIn_Field
  imports RI_Seal_Semantic_Demand_Inversion
begin

lemma ri_nwss_seal_vin_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_vin_at_def, intro allI impI)
  fix d A v
  assume edge_at: "ri_sem_demand_class_step k G H T U d A"
    and pay_at: "ri_sem_supply_ok G H T d v"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have ok: "ri_sem_demand_ok G H T d" by (fact edge_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have pay_old: "ri_sem_supply_ok G (H(h := Some K)) T d v"
    by (rule ri_seal_supply_iff[THEN iffD2], fact ok, fact hf, fact pay_at)
  from ri_seal_demand_inversion[OF sx edge_at] obtain A0 where
    old_step: "ri_sem_demand_class_step k G (H(h := Some K)) T X d A0"
    and sa: "ri_handle_seal G H (ri_sem_demand_target G H T d) h K A0 A" by (elim exE conjE)
  have obs_at: "ri_nwss_obligations k R G (H(h := Some K)) T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have vin_at: "ri_nwss_vin_at k R G (H(h := Some K)) T X Y" by (rule ri_nwss_obligations_parts(3), fact obs_at)
  have ex_at: "\<exists>B C Z. ri_sem_discharge G (H(h := Some K)) T d v A0 B \<and>
      ri_demand_challenge G (H(h := Some K)) T d v Y C \<and>
      ri_sem_tau_star k G (H(h := Some K)) T C Z \<and> R G (H(h := Some K)) T B Z"
    using vin_at old_step pay_old unfolding ri_nwss_vin_at_def by blast
  from ex_at obtain B0 C0 Z0 where dis_at: "ri_sem_discharge G (H(h := Some K)) T d v A0 B0"
    and ch_at: "ri_demand_challenge G (H(h := Some K)) T d v Y C0"
    and path_at: "ri_sem_tau_star k G (H(h := Some K)) T C0 Z0"
    and rel_end: "R G (H(h := Some K)) T B0 Z0" by (elim exE conjE)
  from ri_seal_demand_discharge_forward[OF sa ok dis_at] obtain B where
    new_dis: "ri_sem_discharge G H T d v A B" and sb: "ri_handle_seal G H T h K B0 B" by (elim exE conjE)
  from ri_seal_demand_challenge_forward[OF sy ok ch_at] obtain C where
    new_ch: "ri_demand_challenge G H T d v V C" and sc_at: "ri_handle_seal G H T h K C0 C" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sc_at path_at] obtain Z where
    new_path: "ri_sem_tau_star k G H T C Z" and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
  show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
      ri_demand_challenge G H T d v V C \<and> ri_sem_tau_star k G H T C Z \<and> ri_nwss_seal_image R G H T B Z"
    by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact new_dis,
        rule conjI, fact new_ch, rule conjI, fact new_path, rule ri_nwss_seal_imageI, fact rel_end, fact sb, fact sz)
qed

lemma ri_nwss_seal_image_vin:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_vin_at k R G H T U V" by (rule ri_nwss_obligations_parts(3), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_vin_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_vin_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_vin_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_five_fields:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_vin, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_four_fields, fact family_at, fact pair_at)

end
