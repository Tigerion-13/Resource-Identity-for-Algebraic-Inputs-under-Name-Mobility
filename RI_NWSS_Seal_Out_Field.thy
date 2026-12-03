theory RI_NWSS_Seal_Out_Field
  imports RI_Seal_Semantic_Output
begin

text \<open>Transport both actual tau segments around a single visible
output. The sealed handle is not among the observable label references.
No reflection of tau and no NWSS transitivity are assumed.\<close>
lemma ri_seal_weak_output_forward:
  fixes G :: "'d::fs ri_nctx"
  assumes sx: "ri_handle_seal G H T h K X U" and ok: "ri_nb_ok G H T l"
    and weak_at: "ri_sem_weak_out k G (H(h := Some K)) T X l Y"
  shows "\<exists>V. ri_sem_weak_out k G H T U l V \<and> ri_handle_seal G H T h K Y V"
proof -
  from weak_at obtain A B where lab: "ri_sem_output_label l"
    and pre_at: "ri_sem_tau_star k G (H(h := Some K)) T X A"
    and st: "ri_nb_class_step k G (H(h := Some K)) T A l B"
    and post_at: "ri_sem_tau_star k G (H(h := Some K)) T B Y"
    unfolding ri_sem_weak_out_def by (elim conjE exE)
  from ri_seal_tau_star_forward[OF sx pre_at] obtain C where
    pre_new: "ri_sem_tau_star k G H T U C" and sa: "ri_handle_seal G H T h K A C" by (elim exE conjE)
  from ri_seal_output_forward[OF sa lab ok st] obtain D where
    st_new: "ri_nb_class_step k G H T C l D" and sb: "ri_handle_seal G H T h K B D" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sb post_at] obtain V where
    post_new: "ri_sem_tau_star k G H T D V" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
  have weak_new: "ri_sem_weak_out k G H T U l V" unfolding ri_sem_weak_out_def
    by (rule conjI, fact lab, rule exI[where x=C], rule exI[where x=D], rule conjI, fact pre_new, rule conjI, fact st_new, fact post_new)
  show ?thesis by (rule exI[where x=V], rule conjI, fact weak_new, fact sy)
qed

lemma ri_nwss_seal_out_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V"
  unfolding ri_nwss_out_at_def
proof (intro allI impI)
  fix l M
  assume lab: "ri_sem_output_label l" and st: "ri_nb_class_step k G H T U l M"
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  from ri_seal_output_inversion[OF sx lab st] obtain A where
    child: "ri_nb_class_step k G (H(h := Some K)) T X l A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_nwss_out_match[OF family_at rel_at lab child] obtain B where
    weak_at: "ri_sem_weak_out k G (H(h := Some K)) T Y l B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_weak_output_forward[OF sy ok weak_at] obtain N where
    weak_new: "ri_sem_weak_out k G H T V l N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "ri_nwss_seal_image R G H T M N" by (rule ri_nwss_seal_imageI, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_weak_out k G H T V l B \<and> ri_nwss_seal_image R G H T M B"
    by (rule exI[where x=N], rule conjI, fact weak_new, fact pair_new)
qed

lemma ri_nwss_seal_image_out:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_out_at k R G H T U V" by (rule ri_nwss_obligations_parts(4), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_out_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_out_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_out_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_three_fields:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_out, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_bout_world, fact family_at, fact pair_at)

end
