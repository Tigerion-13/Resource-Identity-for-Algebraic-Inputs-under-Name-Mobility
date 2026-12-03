theory RI_NWSS_Promotion_Discharge
  imports RI_Promotion_Discharge_Squares
begin

lemma ri_nwss_prom_pdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_pdis_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J a L b A B
  assume env_at: "G = J(a := Some L)"
    and dx: "ri_public_discharge J (H(h := Some K)) T a L b U A"
    and dy: "ri_public_discharge J (H(h := Some K)) T a L b V B"
  obtain A0 where da: "ri_public_discharge (J(n := Some K)) H T a L b X A0"
    and pa: "ri_promotion J H T n h K A0 A"
    using ri_prom_public_discharge_pull[OF px env_at dx] by (elim exE conjE)
  obtain B0 where db: "ri_public_discharge (J(n := Some K)) H T a L b Y B0"
    and pb: "ri_promotion J H T n h K B0 B"
    using ri_prom_public_discharge_pull[OF py env_at dy] by (elim exE conjE)
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have nf_at: "n \<notin> insert a (dom J)" by (fact nf[unfolded env_at ri_scope_dom_update])
  have an: "a \<noteq> n" using nf_at by auto
  have comm_at: "G(n := Some K) = (J(n := Some K))(a := Some L)"
    unfolding env_at by (rule ri_prom_distinct_updates, fact an)
  have obs_at: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_pdis_at R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_obligations_parts(6), fact obs_at)
  have rel_end: "R (J(n := Some K)) H T A0 B0"
    using field_at comm_at da db unfolding ri_nwss_pdis_at_def by blast
  show "ri_nwss_prom_image R J (H(h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed

lemma ri_nwss_prom_vdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_vdis_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix E x D v A B
  assume env_at: "T = E(x := Some D)"
    and dx: "ri_value_discharge G (H(h := Some K)) E x D v U A"
    and dy: "ri_value_discharge G (H(h := Some K)) E x D v V B"
  obtain A0 where da: "ri_value_discharge (G(n := Some K)) H E x D v X A0"
    and pa: "ri_promotion G H E n h K A0 A"
    using ri_prom_value_discharge_pull[OF px env_at dx] by (elim exE conjE)
  obtain B0 where db: "ri_value_discharge (G(n := Some K)) H E x D v Y B0"
    and pb: "ri_promotion G H E n h K B0 B"
    using ri_prom_value_discharge_pull[OF py env_at dy] by (elim exE conjE)
  have obs_at: "ri_nwss_obligations k R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_vdis_at R (G(n := Some K)) H T X Y"
    by (rule ri_nwss_obligations_parts(7), fact obs_at)
  have rel_end: "R (G(n := Some K)) H E A0 B0"
    using field_at env_at da db unfolding ri_nwss_vdis_at_def by blast
  show "ri_nwss_prom_image R G (H(h := Some K)) E A B"
    by (rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed

end
