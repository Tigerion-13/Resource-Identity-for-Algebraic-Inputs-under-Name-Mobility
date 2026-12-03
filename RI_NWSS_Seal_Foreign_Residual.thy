theory RI_NWSS_Seal_Foreign_Residual
  imports RI_NWSS_Seal_World
begin

text \<open>Consume a selected foreign-owner certificate at a common
opening b, and then compare at any requested outer opening a. In
particular a may equal the old sealed handle h. Only b is required to
be fresh in the inner world. The certificate identifying the actual
outer attacker's opening with the inner sealed endpoint remains an
explicit premise until original owner-aware inversion is proved.\<close>
lemma ri_nwss_seal_foreign_res_match:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and seal_y: "ri_handle_seal G H T h K Y V"
    and ref_at: "u \<in> ri_refs G H" and bf: "b \<notin> dom (H(h := Some K))"
    and edge_at: "ri_bout_class_step k G (H(h := Some K)) T X u L b A"
    and seal_a: "ri_handle_seal G (H(b := Some L)) T h K A A'"
    and carr_at: "C \<in> ri_handle_res_carrier G H T L"
    and open_b: "ri_handle_res_open G H T L C b A'"
    and open_a: "ri_handle_res_open G H T L C a M"
  shows "\<exists>D N. ri_weak_bout_res k G H T V u L D \<and>
    ri_handle_res_open G H T L D a N \<and> ri_nwss_seal_image R G (H(a := Some L)) T M N"
proof -
  obtain B' where weak_at: "ri_weak_bout_at k G H T V u L b B'"
    and rel_mid: "ri_nwss_seal_image R G (H(b := Some L)) T A' B'"
    using ri_nwss_seal_foreign_match[OF family_at rel_at seal_y ref_at bf edge_at seal_a] by (elim exE conjE)
  have bf0: "b \<notin> dom H" using bf unfolding ri_scope_dom_update by auto
  have af: "a \<notin> dom H" by (rule ri_handle_res_open_data(1), fact carr_at, fact open_a)
  have cls_at: "C = ri_handle_res_class G H T L b A'"
    by (rule ri_handle_res_open_data(3), fact carr_at, fact open_b)
  have al_a: "ri_handle_res_alpha G H T L b A' a M" by (fact open_a[unfolded cls_at ri_handle_res_open_rep])
  have bc: "B' \<in> ri_config_carrier G (H(b := Some L)) T" by (rule ri_weak_bout_at_parts(2), fact weak_at)
  have ex_at: "\<exists>N. ri_handle_res_alpha G H T L b B' a N"
    by (rule ri_handle_res_alpha_total, fact bf0, fact af, fact bc)
  from ex_at obtain N where al_b: "ri_handle_res_alpha G H T L b B' a N" by (elim exE)
  have field_at: "ri_nwss_world_at (ri_nwss_seal_image R) G (H(b := Some L)) T A' B'"
    by (rule ri_nwss_seal_image_world, fact family_at, fact rel_mid)
  have act_a: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) A' M"
    by (rule ri_handle_res_alpha_parts(3), fact al_a)
  have act_b: "ri_world_action G (H(b := Some L)) T G (H(a := Some L)) id (ri_single_move b a) B' N"
    by (rule ri_handle_res_alpha_parts(3), fact al_b)
  have rel_new: "ri_nwss_seal_image R G (H(a := Some L)) T M N"
    using field_at act_a act_b unfolding ri_nwss_world_at_def by blast
  let ?D = "ri_handle_res_class G H T L b B'"
  have res_at: "ri_weak_bout_res k G H T V u L ?D" unfolding ri_weak_bout_res_def
    by (rule exI[where x=b], rule exI[where x=B'], rule conjI, fact weak_at, rule refl)
  have op_at: "ri_handle_res_open G H T L ?D a N" unfolding ri_handle_res_open_rep by (fact al_b)
  show ?thesis by (rule exI[where x="?D"], rule exI[where x=N], rule conjI, fact res_at, rule conjI, fact op_at, fact rel_new)
qed

end
