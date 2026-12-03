theory RI_NWSS_Promotion_Seven_Fields
  imports RI_NWSS_Promotion_World
begin

text \<open>Every pair of the unchanged promotion candidate satisfies the
seven fields established so far. NIn and VIn are deliberately not included
in this assertion: the input challenge squares are still required.\<close>
lemma ri_nwss_prom_image_seven_fields:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_pdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_vdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_world_at (ri_nwss_prom_image R) G J T U V"
proof -
  have four_at: "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_prom_image_four_fields, fact family_at, fact pair_at)
  have rest_at: "ri_nwss_pdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_vdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_world_at (ri_nwss_prom_image R) G J T U V"
  proof (cases "R G J T U V")
    case True
    have obs_at: "ri_nwss_obligations k R G J T U V"
      by (rule ri_nwss_parts(4), fact family_at, fact True)
    have pdis_at: "ri_nwss_pdis_at (ri_nwss_prom_image R) G J T U V"
      by (rule ri_nwss_pdis_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(6), fact obs_at)
    have vdis_at: "ri_nwss_vdis_at (ri_nwss_prom_image R) G J T U V"
      by (rule ri_nwss_vdis_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(7), fact obs_at)
    have world_at: "ri_nwss_world_at (ri_nwss_prom_image R) G J T U V"
      by (rule ri_nwss_world_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(9), fact obs_at)
    show ?thesis by (rule conjI, fact pdis_at, rule conjI, fact vdis_at, fact world_at)
  next
    case False
    have ex_at: "\<exists>H n h K X Y. J = H(h := Some K) \<and> R (G(n := Some K)) H T X Y \<and>
      ri_promotion G H T n h K X U \<and> ri_promotion G H T n h K Y V"
      using pair_at False unfolding ri_nwss_prom_image_def by blast
    from ex_at obtain H n h K X Y where jeq: "J = H(h := Some K)" and rel_at: "R (G(n := Some K)) H T X Y"
      and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V" by (elim exE conjE)
    show ?thesis unfolding jeq
      by (rule conjI, rule ri_nwss_prom_pdis_field, fact family_at, fact rel_at, fact px, fact py,
          rule conjI, rule ri_nwss_prom_vdis_field, fact family_at, fact rel_at, fact px, fact py,
          rule ri_nwss_prom_world_field, fact family_at, fact rel_at, fact px, fact py)
  qed
  show ?thesis
    by (rule conjI, fact four_at[THEN conjunct1],
        rule conjI, fact four_at[THEN conjunct2, THEN conjunct1],
        rule conjI, fact four_at[THEN conjunct2, THEN conjunct2, THEN conjunct1],
        rule conjI, fact rest_at[THEN conjunct1],
        rule conjI, fact rest_at[THEN conjunct2, THEN conjunct1],
        rule conjI, fact four_at[THEN conjunct2, THEN conjunct2, THEN conjunct2],
        fact rest_at[THEN conjunct2, THEN conjunct2])
qed

end
