theory RI_NWSS_Seal_Closure
  imports RI_NWSS_Seal_Operations
begin

text \<open>All nine clauses for the unchanged one-Seal image. Neither
common parallel nor transitivity, Root, or Pack is used. FV157
r29:lem:c1-r11-unary-recheck, single Seal part.\<close>
lemma ri_nwss_seal_image_obligations:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_obligations k (ri_nwss_seal_image R) G H T U V"
proof -
  have six_at: "ri_nwss_nin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
    by (rule ri_nwss_seal_image_six_fields, fact family_at, fact pair_at)
  have pd: "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V" by (rule ri_nwss_seal_image_pdis, fact family_at, fact pair_at)
  have vd: "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V" by (rule ri_nwss_seal_image_vdis, fact family_at, fact pair_at)
  have mo: "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V" by (rule ri_nwss_seal_image_mon, fact family_at, fact pair_at)
  show ?thesis
    by (rule ri_nwss_obligationsI,
        fact six_at[THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact six_at[THEN conjunct1], fact six_at[THEN conjunct2, THEN conjunct1],
        fact six_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact six_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact pd, fact vd, fact mo,
        fact six_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

lemma ri_nwss_seal_image_is_nwss:
  fixes R :: "'d::fs ri_nwss_family"
  assumes family_at: "ri_nwss k R"
  shows "ri_nwss k (ri_nwss_seal_image R)"
proof (rule ri_nwssI)
  fix G H T X Y assume pair_at: "ri_nwss_seal_image R G H T X Y"
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    by (rule ri_nwss_seal_image_carriers, fact family_at, fact pair_at)
next
  fix G H T X Y assume pair_at: "ri_nwss_seal_image R G H T X Y"
  show "ri_nwss_seal_image R G H T Y X" by (rule ri_nwss_seal_image_sym, fact family_at, fact pair_at)
next
  fix G H T X Y assume pair_at: "ri_nwss_seal_image R G H T X Y"
  show "ri_nwss_obligations k (ri_nwss_seal_image R) G H T X Y"
    by (rule ri_nwss_seal_image_obligations, fact family_at, fact pair_at)
qed

lemma ri_nwss_equiv_sealing:
  fixes G :: "'d::fs ri_nctx"
  assumes rel_at: "ri_nwss_equiv k G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_equiv k G H T U V"
proof -
  have nwss_at: "ri_nwss k (ri_nwss_seal_image (ri_nwss_equiv k :: 'd ri_nwss_family))"
    by (rule ri_nwss_seal_image_is_nwss, rule ri_nwss_equiv_is_nwss)
  have pair_at: "ri_nwss_seal_image (ri_nwss_equiv k) G H T U V"
    by (rule ri_nwss_seal_imageI, fact rel_at, fact sx, fact sy)
  show ?thesis by (rule ri_nwss_equiv_greatest, fact nwss_at, fact pair_at)
qed

end
