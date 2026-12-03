theory RI_NWSS_Seal_Foreign_Matching
  imports RI_Seal_Weak_Foreign_Open
begin

text \<open>One-Seal image candidate, not yet a bisimulation. In the
foreign branch the inner matched pair is related at the world containing
both handles; the old handle alone is then sealed.\<close>
definition ri_nwss_seal_image :: "'d::fs ri_nwss_family \<Rightarrow> 'd ri_nwss_family" where
  "ri_nwss_seal_image R G H T U V \<longleftrightarrow> R G H T U V \<or>
    (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)"

lemma ri_nwss_seal_imageI:
  assumes rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_seal_image R G H T U V"
  unfolding ri_nwss_seal_image_def
  by (rule disjI2, rule exI[where x=h], rule exI[where x=K], rule exI[where x=X], rule exI[where x=Y],
    rule conjI, fact rel_at, rule conjI, fact sx, fact sy)

lemma ri_nwss_seal_image_carriers:
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "U \<in> ri_config_carrier G H T \<and> V \<in> ri_config_carrier G H T"
  using pair_at unfolding ri_nwss_seal_image_def
  by (blast intro: ri_nwss_parts(1,2)[OF family_at] ri_handle_seal_target)

lemma ri_nwss_seal_image_sym:
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_seal_image R G H T V U"
  using pair_at unfolding ri_nwss_seal_image_def
  by (blast intro: ri_nwss_parts(3)[OF family_at])

lemma ri_nwss_seal_foreign_match:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L a A"
    and seal_a: "ri_handle_seal G (H(a := Some L)) T h K A A'"
  shows "\<exists>B'. ri_weak_bout_at k G H T V u L a B' \<and>
    ri_nwss_seal_image R G (H(a := Some L)) T A' B'"
proof -
  let ?J = "H(h := Some K)"
  let ?C = "ri_handle_res_class G ?J T L a A"
  have ac: "A \<in> ri_config_carrier G (?J(a := Some L)) T" by (rule ri_bout_class_target, fact edge_at)
  have carr_at: "?C \<in> ri_handle_res_carrier G ?J T L"
    by (rule ri_handle_res_carrier_intro, fact af, fact ac)
  have res_at: "ri_bout_res_step k G ?J T X u L ?C" unfolding ri_bout_res_step_def
    by (rule exI[where x=a], rule exI[where x=A], rule conjI, fact edge_at, rule refl)
  have open_a: "ri_handle_res_open G ?J T L ?C a A" unfolding ri_handle_res_open_rep
    by (rule ri_handle_res_alpha_refl, fact af, fact ac)
  have ex_at: "\<exists>D M B. ri_weak_bout_res k G ?J T Y u L D \<and>
    ri_handle_res_open G ?J T L ?C a M \<and> ri_handle_res_open G ?J T L D a B \<and>
    R G (?J(a := Some L)) T M B"
    by (rule ri_nwss_bout_match, fact family_at, fact rel_at, fact res_at, fact af)
  from ex_at obtain D M B where weak_at: "ri_weak_bout_res k G ?J T Y u L D"
    and open_m: "ri_handle_res_open G ?J T L ?C a M"
    and open_b: "ri_handle_res_open G ?J T L D a B"
    and rel_end: "R G (?J(a := Some L)) T M B" by (elim exE conjE)
  have alpha_m: "ri_handle_res_alpha G ?J T L a A a M" by (fact open_m[unfolded ri_handle_res_open_rep])
  have alpha_a: "ri_handle_res_alpha G ?J T L a A a A" by (fact open_a[unfolded ri_handle_res_open_rep])
  have eq_at: "M = A" by (rule ri_handle_res_alpha_unique, fact alpha_m, fact alpha_a)
  have dc: "D \<in> ri_handle_res_carrier G ?J T L" by (rule ri_weak_bout_res_target, fact weak_at)
  have weak_b: "ri_weak_bout_at k G ?J T Y u L a B"
    by (rule ri_weak_bout_res_open_iff[THEN iffD1], fact dc, fact open_b, fact weak_at)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u L a B'"
    and seal_b: "ri_handle_seal G (H(a := Some L)) T h K B B'"
    using ri_seal_weak_foreign_open[OF seal_y ref_at af weak_b] by (elim exE conjE)
  have ah: "a \<noteq> h" using af unfolding ri_scope_dom_update by auto
  have comm_at: "(H(a := Some L))(h := Some K) = (?J(a := Some L))"
    by (rule ri_prom_distinct_updates, fact ah)
  have rel_mid: "R G ((H(a := Some L))(h := Some K)) T A B"
    unfolding comm_at by (fact rel_end[unfolded eq_at])
  have pair_new: "ri_nwss_seal_image R G (H(a := Some L)) T A' B'"
    by (rule ri_nwss_seal_imageI, fact rel_mid, fact seal_a, fact seal_b)
  show ?thesis by (rule exI[where x=B'], rule conjI, fact weak_new, fact pair_new)
qed

lemma ri_nwss_seal_foreign_selected_pair:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and seal_x: "ri_handle_seal G H T h K X U" and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and af: "a \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L a A"
  shows "\<exists>A' B'. ri_bout_class_step k G H T U u L a A' \<and>
    ri_weak_bout_at k G H T V u L a B' \<and> ri_nwss_seal_image R G (H(a := Some L)) T A' B'"
proof -
  obtain A' where edge_new: "ri_bout_class_step k G H T U u L a A'"
    and seal_a: "ri_handle_seal G (H(a := Some L)) T h K A A'"
    using ri_seal_strong_foreign_open[OF seal_x ref_at af edge_at] by (elim exE conjE)
  obtain B' where weak_new: "ri_weak_bout_at k G H T V u L a B'"
    and rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T A' B'"
    using ri_nwss_seal_foreign_match[OF family_at rel_at seal_y ref_at af edge_at seal_a] by (elim exE conjE)
  show ?thesis by (rule exI[where x=A'], rule exI[where x=B'], rule conjI, fact edge_new, rule conjI, fact weak_new, fact rel_new)
qed

end
