theory RI_NWSS_Promotion_Closure
  imports RI_NWSS_Promotion_NIn
begin

text \<open>The unchanged one-promotion image satisfies all nine original
NWSS clauses. No sealing, common parallel, or transitivity assumption
is used. Greatestness therefore closes the maximal NWSS under promotion.\<close>
lemma ri_nwss_prom_image_obligations:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_obligations k (ri_nwss_prom_image R) G J T U V"
proof -
  have seven_at: "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_pdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_vdis_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_world_at (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_prom_image_seven_fields, fact family_at, fact pair_at)
  have nin_at: "ri_nwss_nin_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_prom_image_nin, fact family_at, fact pair_at)
  have vin_at: "ri_nwss_vin_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_prom_image_vin, fact family_at, fact pair_at)
  show ?thesis
    by (rule ri_nwss_obligationsI,
        fact seven_at[THEN conjunct1], fact nin_at, fact vin_at,
        fact seven_at[THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1],
        fact seven_at[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2])
qed

lemma ri_nwss_prom_image_is_nwss:
  fixes R :: "'d::fs ri_nwss_family"
  assumes family_at: "ri_nwss k R"
  shows "ri_nwss k (ri_nwss_prom_image R)"
proof (rule ri_nwssI)
  fix G H T X Y assume pair_at: "ri_nwss_prom_image R G H T X Y"
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T"
    by (rule conjI, rule ri_nwss_prom_image_carriers(1), fact family_at, fact pair_at,
        rule ri_nwss_prom_image_carriers(2), fact family_at, fact pair_at)
next
  fix G H T X Y assume pair_at: "ri_nwss_prom_image R G H T X Y"
  show "ri_nwss_prom_image R G H T Y X" by (rule ri_nwss_prom_image_sym, fact family_at, fact pair_at)
next
  fix G H T X Y assume pair_at: "ri_nwss_prom_image R G H T X Y"
  show "ri_nwss_obligations k (ri_nwss_prom_image R) G H T X Y"
    by (rule ri_nwss_prom_image_obligations, fact family_at, fact pair_at)
qed

lemma ri_nwss_equiv_promotion:
  fixes G :: "'d::fs ri_nctx"
  assumes rel_at: "ri_nwss_equiv k (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_equiv k G (H(h := Some K)) T U V"
proof -
  have nwss_at: "ri_nwss k (ri_nwss_prom_image (ri_nwss_equiv k :: 'd ri_nwss_family))"
    by (rule ri_nwss_prom_image_is_nwss, rule ri_nwss_equiv_is_nwss)
  have pair_at: "ri_nwss_prom_image (ri_nwss_equiv k) G (H(h := Some K)) T U V"
    by (rule ri_nwss_prom_imageI, fact rel_at, fact px, fact py)
  show ?thesis by (rule ri_nwss_equiv_greatest, fact nwss_at, fact pair_at)
qed

end
