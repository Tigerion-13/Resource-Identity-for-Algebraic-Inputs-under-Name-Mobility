theory RI_NWSS_Seal_World
  imports RI_NWSS_Seal_Foreign_Matching
begin

text \<open>World is a genuine closure field of the one-Seal candidate.
Extend the given isomorphism by one common fresh destination handle
and use B.99 with the actual prescribed outer endpoints.\<close>
lemma ri_nwss_seal_world_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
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
  have xc: "X \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G (H(h := Some K)) T" by (rule ri_nwss_parts(2), fact family_at, fact rel_at)
  have ex_x: "\<exists>X'. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X X'"
    by (rule ri_world_action_total, fact iso_big, fact xc)
  from ex_x obtain X' where xact: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) X X'" by (elim exE)
  have ex_y: "\<exists>Y'. ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y Y'"
    by (rule ri_world_action_total, fact iso_big, fact yc)
  from ex_y obtain Y' where yact: "ri_world_action G (H(h := Some K)) T J (L(j := Some K)) f (g(h := j)) Y Y'" by (elim exE)
  have rel_new: "R J (L(j := Some K)) T X' Y'"
    by (rule ri_nwss_world_apply, fact family_at, fact rel_at, fact xact, fact yact)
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

lemma ri_nwss_seal_image_world:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_world_at R G H T U V"
      by (rule ri_nwss_obligations_parts(9), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_world_mono[where R=R])
      fix J L T' A B
      assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_world_at R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_world_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

end
