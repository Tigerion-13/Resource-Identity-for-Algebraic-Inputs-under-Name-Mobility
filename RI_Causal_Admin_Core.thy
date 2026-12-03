theory RI_Causal_Admin_Core
  imports RI_Causal_Parallel_Core
begin

text \<open>Only the administrative part of NWSS, on typed carriers. It does
not assume any of the five action fields or even symmetry.\<close>
definition ri_admin_closed :: "'d::fs ri_nwss_family \<Rightarrow> bool" where
  "ri_admin_closed R \<longleftrightarrow> (\<forall>G H T X Y. R G H T X Y \<longrightarrow>
    X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at R G H T X Y \<and> ri_nwss_vdis_at R G H T X Y \<and>
    ri_nwss_mon_at R G H T X Y \<and> ri_nwss_world_at R G H T X Y)"

lemma ri_admin_parts:
  assumes adm: "ri_admin_closed R" and rel: "R G H T X Y"
  shows "X \<in> ri_config_carrier G H T" "Y \<in> ri_config_carrier G H T"
    "ri_nwss_pdis_at R G H T X Y" "ri_nwss_vdis_at R G H T X Y"
    "ri_nwss_mon_at R G H T X Y" "ri_nwss_world_at R G H T X Y"
  using adm rel unfolding ri_admin_closed_def by blast+

lemma ri_admin_closedI:
  assumes fields: "\<And>G H T X Y. R G H T X Y \<Longrightarrow>
    X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at R G H T X Y \<and> ri_nwss_vdis_at R G H T X Y \<and>
    ri_nwss_mon_at R G H T X Y \<and> ri_nwss_world_at R G H T X Y"
  shows "ri_admin_closed R"
  unfolding ri_admin_closed_def by (intro allI impI, rule fields, assumption)

lemma ri_nwss_admin_closed:
  assumes nw: "ri_nwss k R"
  shows "ri_admin_closed R"
proof (rule ri_admin_closedI)
  fix G H T X Y assume r: "R G H T X Y"
  note typed = ri_nwss_parts(1,2)[OF nw r]
  note fields = ri_nwss_obligations_parts[OF ri_nwss_parts(4)[OF nw r]]
  show "X \<in> ri_config_carrier G H T \<and> Y \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at R G H T X Y \<and> ri_nwss_vdis_at R G H T X Y \<and>
    ri_nwss_mon_at R G H T X Y \<and> ri_nwss_world_at R G H T X Y"
    by (rule conjI, fact typed(1), rule conjI, fact typed(2), rule conjI, fact fields(6),
      rule conjI, fact fields(7), rule conjI, fact fields(8), fact fields(9))
qed

lemma ri_admin_world_apply:
  assumes family_at: "ri_admin_closed R" and rel_at: "R G H T X Y"
    and ax: "ri_world_action G H T J L f g X U" and ay: "ri_world_action G H T J L f g Y V"
  shows "R J L T U V"
proof -
  have field_at: "ri_nwss_world_at R G H T X Y" by (rule ri_admin_parts(6), fact family_at, fact rel_at)
  show ?thesis using field_at ax ay unfolding ri_nwss_world_at_def by blast
qed

lemma ri_admin_mon_apply:
  assumes family_at: "ri_admin_closed R" and rel_at: "R G H T X Y"
    and ax: "ri_public_extension G H T J X U" and ay: "ri_public_extension G H T J Y V"
  shows "R J H T U V"
proof -
  have field_at: "ri_nwss_mon_at R G H T X Y" by (rule ri_admin_parts(5), fact family_at, fact rel_at)
  show ?thesis using field_at ax ay unfolding ri_nwss_mon_at_def by blast
qed

lemma ri_admin_prom_pdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R (G(n := Some K)) H T X Y"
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
  have field_at: "ri_nwss_pdis_at R (G(n := Some K)) H T X Y"
    by (rule ri_admin_parts(3), fact family_at, fact rel_at)
  have rel_end: "R (J(n := Some K)) H T A0 B0"
    using field_at comm_at da db unfolding ri_nwss_pdis_at_def by blast
  show "ri_nwss_prom_image R J (H(h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed

lemma ri_admin_prom_vdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R (G(n := Some K)) H T X Y"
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
  have field_at: "ri_nwss_vdis_at R (G(n := Some K)) H T X Y"
    by (rule ri_admin_parts(4), fact family_at, fact rel_at)
  have rel_end: "R (G(n := Some K)) H E A0 B0"
    using field_at env_at da db unfolding ri_nwss_vdis_at_def by blast
  show "ri_nwss_prom_image R G (H(h := Some K)) E A B"
    by (rule ri_nwss_prom_imageI, fact rel_end, fact pa, fact pb)
qed

lemma ri_admin_prom_mon_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R (G(n := Some K)) H T X Y"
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
  have middle_at: "R (G(m := Some K)) H T X1 Y1" by (rule ri_admin_world_apply, fact family_at, fact rel_at, fact iso_x, fact iso_y)
  have final_at: "R (J(m := Some K)) H T X2 Y2" by (rule ri_admin_mon_apply, fact family_at, fact middle_at, fact ex1_at, fact ey1_at)
  show "ri_nwss_prom_image R J (H(h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact final_at, fact px2[unfolded aeq], fact py2[unfolded beq])
qed

lemma ri_admin_prom_world_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R (G(n := Some K)) H T X Y"
    and px: "ri_promotion G H T n h K X U" and py: "ri_promotion G H T n h K Y V"
  shows "ri_nwss_world_at (ri_nwss_prom_image R) G (H(h := Some K)) T U V"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J M f g A B
  assume ax: "ri_world_action G (H(h := Some K)) T J M f g U A"
    and ay: "ri_world_action G (H(h := Some K)) T J M f g V B"
  have ac: "A \<in> ri_config_carrier J M T" by (rule ri_world_action_target, fact ax)
  from ac obtain c P where cp: "ri_config_rep J M T c P" unfolding ri_config_carrier_def mem_Collect_eq by blast
  have fin_at: "finite (dom J)" by (rule ri_world_finite_parts(1), rule ri_config_rep_world, fact cp)
  have atoms_at: "finite (atom ` dom J)" by (rule finite_imageI, fact fin_at)
  obtain m :: ri_name where atom_at: "atom m \<notin> atom ` dom J" by (rule obtain_at_base[OF atoms_at])
  have mf: "m \<notin> dom J" using atom_at by auto
  let ?L = "M(g h := None)"
  obtain A0 where ax0: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g X A0"
    and pa: "ri_promotion J ?L T m (g h) K A0 A"
    using ri_prom_world_pull[OF px ax mf] by (elim exE conjE)
  obtain B0 where ay0: "ri_world_action (G(n := Some K)) H T (J(m := Some K)) ?L (f(n := m)) g Y B0"
    and pb: "ri_promotion J ?L T m (g h) K B0 B"
    using ri_prom_world_pull[OF py ay mf] by (elim exE conjE)
  have end_rel: "R (J(m := Some K)) ?L T A0 B0"
    by (rule ri_admin_world_apply, fact family_at, fact rel_at, fact ax0, fact ay0)
  have iso_at: "ri_world_iso G (H(h := Some K)) J M f g" by (fact ax[unfolded ri_world_action_def, THEN conjunct1])
  have hf: "h \<notin> dom H" by (rule ri_prom_fresh_parts(2), fact px)
  have recover_at: "(?L(g h := Some K)) = M" by (rule ri_prom_world_remove_handle(3), fact iso_at, fact hf)
  have result_at: "ri_nwss_prom_image R J (?L(g h := Some K)) T A B"
    by (rule ri_nwss_prom_imageI, fact end_rel, fact pa, fact pb)
  show "ri_nwss_prom_image R J M T A B" by (fact result_at[unfolded recover_at])
qed

lemma ri_admin_seal_pdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n L b A B
  assume env_at: "G = J(n := Some L)" and dx: "ri_public_discharge J H T n L b U A"
    and dy: "ri_public_discharge J H T n L b V B"
  let ?H = "H(h := Some K)"
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(2), fact family_at, fact rel_at)
  from ri_seal_public_discharge_pull[OF sx[unfolded env_at] dx xc[unfolded env_at]] obtain A0 where da: "ri_public_discharge J ?H T n L b X A0"
    and sa: "ri_handle_seal J H T h K A0 A" by (elim exE conjE)
  from ri_seal_public_discharge_pull[OF sy[unfolded env_at] dy yc[unfolded env_at]] obtain B0 where db: "ri_public_discharge J ?H T n L b Y B0"
    and sb: "ri_handle_seal J H T h K B0 B" by (elim exE conjE)
  have field_at: "ri_nwss_pdis_at R G ?H T X Y" by (rule ri_admin_parts(3), fact family_at, fact rel_at)
  have rel_end: "R J ?H T A0 B0" using field_at env_at da db unfolding ri_nwss_pdis_at_def by blast
  show "ri_nwss_seal_image R J H T A B" by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_admin_seal_vdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix E x D v A B
  assume env_at: "T = E(x := Some D)" and dx: "ri_value_discharge G H E x D v U A"
    and dy: "ri_value_discharge G H E x D v V B"
  let ?H = "H(h := Some K)"
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(2), fact family_at, fact rel_at)
  from ri_seal_value_discharge_pull[OF sx[unfolded env_at] dx xc[unfolded env_at]] obtain A0 where da: "ri_value_discharge G ?H E x D v X A0"
    and sa: "ri_handle_seal G H E h K A0 A" by (elim exE conjE)
  from ri_seal_value_discharge_pull[OF sy[unfolded env_at] dy yc[unfolded env_at]] obtain B0 where db: "ri_value_discharge G ?H E x D v Y B0"
    and sb: "ri_handle_seal G H E h K B0 B" by (elim exE conjE)
  have field_at: "ri_nwss_vdis_at R G ?H T X Y" by (rule ri_admin_parts(4), fact family_at, fact rel_at)
  have rel_end: "R G ?H E A0 B0" using field_at env_at da db unfolding ri_nwss_vdis_at_def by blast
  show "ri_nwss_seal_image R G H E A B" by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_admin_seal_mon_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B assume ax: "ri_public_extension G H T J U A" and ay: "ri_public_extension G H T J V B"
  let ?H = "H(h := Some K)"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have ext: "ri_ctx_extends G J" by (fact ax[unfolded ri_public_extension_def, THEN conjunct1])
  have fj: "finite (dom J)" by (fact ax[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_admin_parts(2), fact family_at, fact rel_at)
  from ri_public_extension_total[OF xc ext fj] obtain A0 where ex_at: "ri_public_extension G ?H T J X A0" by (elim exE)
  from ri_public_extension_total[OF yc ext fj] obtain B0 where ey_at: "ri_public_extension G ?H T J Y B0" by (elim exE)
  have ac: "A0 \<in> ri_config_carrier J ?H T" by (rule ri_public_extension_target, fact ex_at)
  have bc: "B0 \<in> ri_config_carrier J ?H T" by (rule ri_public_extension_target, fact ey_at)
  from ri_handle_seal_total[OF hf ac] obtain A' where sa: "ri_handle_seal J H T h K A0 A'" by (elim exE)
  from ri_handle_seal_total[OF hf bc] obtain B' where sb: "ri_handle_seal J H T h K B0 B'" by (elim exE)
  have eq_a: "A = A'" by (rule ri_seal_extension_naturality, fact sx, fact ex_at, fact ax, fact sa)
  have eq_b: "B = B'" by (rule ri_seal_extension_naturality, fact sy, fact ey_at, fact ay, fact sb)
  have rel_end: "R J ?H T A0 B0" by (rule ri_admin_mon_apply, fact family_at, fact rel_at, fact ex_at, fact ey_at)
  show "ri_nwss_seal_image R J H T A B" unfolding eq_a eq_b
    by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_admin_seal_world_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_admin_closed R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_world_at_def, intro allI impI)
  fix J L f g A B
  assume ax: "ri_world_action G H T J L f g U A"
    and ay: "ri_world_action G H T J L f g V B"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have iso_at: "ri_world_iso G H J L f g" by (fact ax[unfolded ri_world_action_def, THEN conjunct1])
  have ac: "A \<in> ri_config_carrier J L T" by (rule ri_world_action_target, fact ax)
  from ac obtain c P where cp: "ri_config_rep J L T c P" unfolding ri_config_carrier_def mem_Collect_eq by blast
  have fin_at: "finite (dom L)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  have atoms_at: "finite (atom ` dom L)" by (rule finite_imageI, fact fin_at)
  obtain j :: ri_handle where atom_at: "atom j \<notin> atom ` dom L" by (rule obtain_at_base[OF atoms_at])
  have jf: "j \<notin> dom L" using atom_at by auto
  have iso_big: "ri_world_iso G (H(h := Some K)) J (L(j := Some K)) f (g(h := j))"
    by (rule ri_world_iso_handle_update, fact iso_at, fact hf, fact jf)
  have xc: "X \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_admin_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_admin_parts(2), fact family_at, fact rel_at)
  have ex_x: "\<exists>X'. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X X'"
    by (rule ri_world_action_total, fact iso_big, fact xc)
  from ex_x obtain X' where xact: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X X'" by (elim exE)
  have ex_y: "\<exists>Y'. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y Y'"
    by (rule ri_world_action_total, fact iso_big, fact yc)
  from ex_y obtain Y' where yact: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y Y'" by (elim exE)
  have rel_new: "R J (L(j := Some K)) T X' Y'"
    by (rule ri_admin_world_apply, fact family_at, fact rel_at, fact xact, fact yact)
  have ex_a: "\<exists>A'. ri_handle_seal J L T j K X' A'"
    by (rule ri_handle_seal_total, fact jf, rule ri_world_action_target, fact xact)
  from ex_a obtain A' where sa: "ri_handle_seal J L T j K X' A'" by (elim exE)
  have ex_b: "\<exists>B'. ri_handle_seal J L T j K Y' B'"
    by (rule ri_handle_seal_total, fact jf, rule ri_world_action_target, fact yact)
  from ex_b obtain B' where sb: "ri_handle_seal J L T j K Y' B'" by (elim exE)
  have eq_a: "A = A'" by (rule ri_seal_world_naturality, fact sx, fact xact, fact ax, fact sa)
  have eq_b: "B = B'" by (rule ri_seal_world_naturality, fact sy, fact yact, fact ay, fact sb)
  show "ri_nwss_seal_image R J L T A B" unfolding eq_a eq_b
    by (rule ri_nwss_seal_imageI, fact rel_new, fact sa, fact sb)
qed

lemma ri_admin_prom_image:
  assumes family_at: "ri_admin_closed R"
  shows "ri_admin_closed (ri_nwss_prom_image R)"
proof (rule ri_admin_closedI)
  fix G H T U V assume pair_at: "ri_nwss_prom_image R G H T U V"
  show "U \<in> ri_config_carrier G H T \<and> V \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_nwss_prom_image R) G H T U V \<and> ri_nwss_vdis_at (ri_nwss_prom_image R) G H T U V \<and>
    ri_nwss_mon_at (ri_nwss_prom_image R) G H T U V \<and> ri_nwss_world_at (ri_nwss_prom_image R) G H T U V"
  proof (cases "R G H T U V")
    case True
    have incl: "\<And>J L W A B. R J L W A B \<Longrightarrow> ri_nwss_prom_image R J L W A B"
      unfolding ri_nwss_prom_image_def by (rule disjI1, assumption)
    note part = ri_admin_parts[OF family_at True]
    have pdis: "ri_nwss_pdis_at (ri_nwss_prom_image R) G H T U V"
      by (rule ri_nwss_pdis_mono[where R=R], rule incl, assumption, fact part(3))
    have vdis: "ri_nwss_vdis_at (ri_nwss_prom_image R) G H T U V"
      by (rule ri_nwss_vdis_mono[where R=R], rule incl, assumption, fact part(4))
    have mon: "ri_nwss_mon_at (ri_nwss_prom_image R) G H T U V"
      by (rule ri_nwss_mon_mono[where R=R], rule incl, assumption, fact part(5))
    have world: "ri_nwss_world_at (ri_nwss_prom_image R) G H T U V"
      by (rule ri_nwss_world_mono[where R=R], rule incl, assumption, fact part(6))
    show ?thesis by (rule conjI, fact part(1), rule conjI, fact part(2), rule conjI, fact pdis, rule conjI, fact vdis, rule conjI, fact mon, fact world)
  next
    case False
    from pair_at False obtain L n h K X Y where eq: "H = L(h := Some K)"
      and rel: "R (G(n := Some K)) L T X Y"
      and px: "ri_promotion G L T n h K X U" and py: "ri_promotion G L T n h K Y V"
      unfolding ri_nwss_prom_image_def by blast
    show ?thesis unfolding eq
      by (rule conjI, rule ri_promotion_carriers(2), fact px,
        rule conjI, rule ri_promotion_carriers(2), fact py,
        rule conjI, rule ri_admin_prom_pdis_field, fact family_at, fact rel, fact px, fact py,
        rule conjI, rule ri_admin_prom_vdis_field, fact family_at, fact rel, fact px, fact py,
        rule conjI, rule ri_admin_prom_mon_field, fact family_at, fact rel, fact px, fact py,
        rule ri_admin_prom_world_field, fact family_at, fact rel, fact px, fact py)
  qed
qed

lemma ri_admin_seal_image:
  assumes family_at: "ri_admin_closed R"
  shows "ri_admin_closed (ri_nwss_seal_image R)"
proof (rule ri_admin_closedI)
  fix G H T U V assume pair_at: "ri_nwss_seal_image R G H T U V"
  show "U \<in> ri_config_carrier G H T \<and> V \<in> ri_config_carrier G H T \<and>
    ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V \<and> ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V \<and> ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  proof (cases "R G H T U V")
    case True
    have incl: "\<And>J L W A B. R J L W A B \<Longrightarrow> ri_nwss_seal_image R J L W A B"
      unfolding ri_nwss_seal_image_def by (rule disjI1, assumption)
    note part = ri_admin_parts[OF family_at True]
    have pdis: "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V"
      by (rule ri_nwss_pdis_mono[where R=R], rule incl, assumption, fact part(3))
    have vdis: "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V"
      by (rule ri_nwss_vdis_mono[where R=R], rule incl, assumption, fact part(4))
    have mon: "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V"
      by (rule ri_nwss_mon_mono[where R=R], rule incl, assumption, fact part(5))
    have world: "ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
      by (rule ri_nwss_world_mono[where R=R], rule incl, assumption, fact part(6))
    show ?thesis by (rule conjI, fact part(1), rule conjI, fact part(2), rule conjI, fact pdis, rule conjI, fact vdis, rule conjI, fact mon, fact world)
  next
    case False
    from pair_at False obtain h K X Y where rel: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
      unfolding ri_nwss_seal_image_def by blast
    show ?thesis
      by (rule conjI, rule ri_handle_seal_target, fact sx,
        rule conjI, rule ri_handle_seal_target, fact sy,
        rule conjI, rule ri_admin_seal_pdis_field, fact family_at, fact rel, fact sx, fact sy,
        rule conjI, rule ri_admin_seal_vdis_field, fact family_at, fact rel, fact sx, fact sy,
        rule conjI, rule ri_admin_seal_mon_field, fact family_at, fact rel, fact sx, fact sy,
        rule ri_admin_seal_world_field, fact family_at, fact rel, fact sx, fact sy)
  qed
qed

end
