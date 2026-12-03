theory RI_NWSS_Promotion_Mon
  imports RI_NWSS_Promotion_Matching
begin

text \<open>B.96 at the actual NWSS-Mon consumer. The same fresh public
coordinate is used on both sides, even when the original promoted name
is among the new public declarations. No transitivity of R is assumed.\<close>
lemma ri_nwss_world_apply:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and ax: "ri_world_action G H T J L f g X U" and ay: "ri_world_action G H T J L f g Y V"
  shows "R J L T U V"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_world_at R G H T X Y" by (rule ri_nwss_obligations_parts(9), fact obs_at)
  show ?thesis using field_at ax ay unfolding ri_nwss_world_at_def by blast
qed

lemma ri_nwss_mon_apply:
  assumes family_at: "ri_nwss k R" and rel_at: "R G H T X Y"
    and ax: "ri_public_extension G H T J X U" and ay: "ri_public_extension G H T J Y V"
  shows "R J H T U V"
proof -
  have obs_at: "ri_nwss_obligations k R G H T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have field_at: "ri_nwss_mon_at R G H T X Y" by (rule ri_nwss_obligations_parts(8), fact obs_at)
  show ?thesis using field_at ax ay unfolding ri_nwss_mon_at_def by blast
qed

lemma ri_nwss_prom_mon_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_mon_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B assume ext_x: "ri_public_extension G (H(h := Some K)) T J U A"
    and ext_y: "ri_public_extension G (H(h := Some K)) T J V B"
  have nf: "n \<notin> dom G" by (rule ri_prom_fresh_parts(1), fact px)
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have ext_at: "ri_ctx_extends G J" by (fact ext_x[unfolded ri_public_extension_def, THEN conjunct1])
  have fin_at: "finite (dom J)" by (fact ext_x[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have atoms_at: "finite (atom ` dom J)" by (rule finite_imageI, fact fin_at)
  obtain m :: ri_name where atom_at: "atom m \<notin> atom ` dom J" by (rule obtain_at_base[OF atoms_at])
  have mf: "m \<notin> dom J" using atom_at by auto
  have xc: "X \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_promotion_carriers(1), fact px)
  have yc: "Y \<in> ri_config_carrier (G(n := Some K)) H T" by (rule ri_promotion_carriers(1), fact py)
  have ex_x: "\<exists>U0 X1 X2 A0. ri_promotion G H T n h K X U0 \<and>
    ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X X1 \<and>
    ri_public_extension G (H(h := Some K)) T J U0 A0 \<and>
    ri_public_extension (G(m := Some K)) H T (J(m := Some K)) X1 X2 \<and>
    ri_promotion J H T m h K X2 A0"
    by (rule ri_promotion_extension_square_total, fact xc, fact nf, fact hf, fact ext_at, fact fin_at, fact mf)
  from ex_x obtain U0 X1 X2 A0 where px0: "ri_promotion G H T n h K X U0"
    and iso_x: "ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id X X1"
    and ex0: "ri_public_extension G (H(h := Some K)) T J U0 A0"
    and ex1_at: "ri_public_extension (G(m := Some K)) H T (J(m := Some K)) X1 X2"
    and px2: "ri_promotion J H T m h K X2 A0" by (elim exE conjE)
  have ex_y: "\<exists>V0 Y1 Y2 B0. ri_promotion G H T n h K Y V0 \<and>
    ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id Y Y1 \<and>
    ri_public_extension G (H(h := Some K)) T J V0 B0 \<and>
    ri_public_extension (G(m := Some K)) H T (J(m := Some K)) Y1 Y2 \<and>
    ri_promotion J H T m h K Y2 B0"
    by (rule ri_promotion_extension_square_total, fact yc, fact nf, fact hf, fact ext_at, fact fin_at, fact mf)
  from ex_y obtain V0 Y1 Y2 B0 where py0: "ri_promotion G H T n h K Y V0"
    and iso_y: "ri_world_action (G(n := Some K)) H T (G(m := Some K)) H (ri_single_move n m) id Y Y1"
    and ey0: "ri_public_extension G (H(h := Some K)) T J V0 B0"
    and ey1_at: "ri_public_extension (G(m := Some K)) H T (J(m := Some K)) Y1 Y2"
    and py2: "ri_promotion J H T m h K Y2 B0" by (elim exE conjE)
  have ueq: "U0 = U" by (rule ri_promotion_unique, fact px0, fact px)
  have veq: "V0 = V" by (rule ri_promotion_unique, fact py0, fact py)
  have aeq: "A0 = A" by (rule ri_public_extension_unique, fact ex0[unfolded ueq], fact ext_x)
  have beq: "B0 = B" by (rule ri_public_extension_unique, fact ey0[unfolded veq], fact ext_y)
  have middle_at: "R (G(m := Some K)) H T X1 Y1" by (rule ri_nwss_world_apply, fact family_at, fact rel_at, fact iso_x, fact iso_y)
  have final_at: "R (J(m := Some K)) H T X2 Y2" by (rule ri_nwss_mon_apply, fact family_at, fact middle_at, fact ex1_at, fact ey1_at)
  show "ri_nwss_prom_image R J (H(h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact final_at, fact px2[unfolded aeq], fact py2[unfolded beq])
qed

text \<open>The following theorem covers EVERY pair of the candidate,
including the base family. It certifies four fields only. The five
remaining fields cannot be replaced by an assumption of promotion closure.\<close>
lemma ri_nwss_prom_image_includes:
  assumes rel_at: "R G H T X Y"
  shows "ri_nwss_prom_image R G H T X Y"
  unfolding ri_nwss_prom_image_def by (rule disjI1, fact rel_at)

lemma ri_nwss_prom_image_four_fields:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_prom_image R G J T U V"
  shows "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V"
proof (cases "R G J T U V")
  case True
  have obs_at: "ri_nwss_obligations k R G J T U V"
    by (rule ri_nwss_parts(4), fact family_at, fact True)
  have tau_at: "ri_nwss_tau_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_tau_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(1), fact obs_at)
  have out_at: "ri_nwss_out_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_out_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(4), fact obs_at)
  have bout_at: "ri_nwss_bout_at k (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_bout_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(5), fact obs_at)
  have mon_at: "ri_nwss_mon_at (ri_nwss_prom_image R) G J T U V"
    by (rule ri_nwss_mon_mono, rule ri_nwss_prom_image_includes, assumption, rule ri_nwss_obligations_parts(8), fact obs_at)
  show ?thesis by (rule conjI, fact tau_at, rule conjI, fact out_at, rule conjI, fact bout_at, fact mon_at)
next
  case False
  have ex_at: "\<exists>H n h K X Y. J = H(h := Some K) \<and> R (G(n := Some K)) H T X Y \<and>
      ri_promotion G H T n h K X U \<and> ri_promotion G H T n h K Y V"
    using pair_at False unfolding ri_nwss_prom_image_def by blast
  from ex_at obtain H n h K X Y where jeq: "J = H(h := Some K)" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V" by (elim exE conjE)
  show ?thesis unfolding jeq
    by (rule conjI, rule ri_nwss_prom_tau_field, fact family_at, fact rel_at, fact px, fact py,
        rule conjI, rule ri_nwss_prom_out_field, fact family_at, fact rel_at, fact px, fact py,
        rule conjI, rule ri_nwss_prom_bout_field, fact family_at, fact rel_at, fact px, fact py,
        rule ri_nwss_prom_mon_field, fact family_at, fact rel_at, fact px, fact py)
qed

end
