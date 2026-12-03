theory RI_NWSS_Seal_Operations
  imports RI_Seal_Single_Discharge
begin

lemma ri_nwss_seal_pdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_pdis_at_def, intro allI impI)
  fix J n L b A B
  assume env_at: "G = J(n := Some L)" and dx: "ri_public_discharge J H T n L b U A"
    and dy: "ri_public_discharge J H T n L b V B"
  let ?H = "H(h := Some K)"
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(2), fact family_at, fact rel_at)
  from ri_seal_public_discharge_pull[OF sx[unfolded env_at] dx xc[unfolded env_at]] obtain A0 where da: "ri_public_discharge J ?H T n L b X A0"
    and sa: "ri_handle_seal J H T h K A0 A" by (elim exE conjE)
  from ri_seal_public_discharge_pull[OF sy[unfolded env_at] dy yc[unfolded env_at]] obtain B0 where db: "ri_public_discharge J ?H T n L b Y B0"
    and sb: "ri_handle_seal J H T h K B0 B" by (elim exE conjE)
  have field_at: "ri_nwss_pdis_at R G ?H T X Y" by (rule ri_nwss_obligations_parts(6), rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have rel_end: "R J ?H T A0 B0" using field_at env_at da db unfolding ri_nwss_pdis_at_def by blast
  show "ri_nwss_seal_image R J H T A B" by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_nwss_seal_vdis_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_vdis_at_def, intro allI impI)
  fix E x D v A B
  assume env_at: "T = E(x := Some D)" and dx: "ri_value_discharge G H E x D v U A"
    and dy: "ri_value_discharge G H E x D v V B"
  let ?H = "H(h := Some K)"
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(2), fact family_at, fact rel_at)
  from ri_seal_value_discharge_pull[OF sx[unfolded env_at] dx xc[unfolded env_at]] obtain A0 where da: "ri_value_discharge G ?H E x D v X A0"
    and sa: "ri_handle_seal G H E h K A0 A" by (elim exE conjE)
  from ri_seal_value_discharge_pull[OF sy[unfolded env_at] dy yc[unfolded env_at]] obtain B0 where db: "ri_value_discharge G ?H E x D v Y B0"
    and sb: "ri_handle_seal G H E h K B0 B" by (elim exE conjE)
  have field_at: "ri_nwss_vdis_at R G ?H T X Y" by (rule ri_nwss_obligations_parts(7), rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have rel_end: "R G ?H E A0 B0" using field_at env_at da db unfolding ri_nwss_vdis_at_def by blast
  show "ri_nwss_seal_image R G H E A B" by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

text \<open>B.97 with the actual outer extensions fixed. Inner chart
normalization is performed by the original public extension graph.\<close>
lemma ri_nwss_seal_mon_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_mon_at_def, intro allI impI)
  fix J A B assume ax: "ri_public_extension G H T J U A" and ay: "ri_public_extension G H T J V B"
  let ?H = "H(h := Some K)"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have ext: "ri_ctx_extends G J" by (fact ax[unfolded ri_public_extension_def, THEN conjunct1])
  have fj: "finite (dom J)" by (fact ax[unfolded ri_public_extension_def, THEN conjunct2, THEN conjunct1])
  have xc: "X \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(1), fact family_at, fact rel_at)
  have yc: "Y \<in> ri_config_carrier G ?H T" by (rule ri_nwss_parts(2), fact family_at, fact rel_at)
  from ri_public_extension_total[OF xc ext fj] obtain A0 where ex_at: "ri_public_extension G ?H T J X A0" by (elim exE)
  from ri_public_extension_total[OF yc ext fj] obtain B0 where ey_at: "ri_public_extension G ?H T J Y B0" by (elim exE)
  have ac: "A0 \<in> ri_config_carrier J ?H T" by (rule ri_public_extension_target, fact ex_at)
  have bc: "B0 \<in> ri_config_carrier J ?H T" by (rule ri_public_extension_target, fact ey_at)
  from ri_handle_seal_total[OF hf ac] obtain A' where sa: "ri_handle_seal J H T h K A0 A'" by (elim exE)
  from ri_handle_seal_total[OF hf bc] obtain B' where sb: "ri_handle_seal J H T h K B0 B'" by (elim exE)
  have eq_a: "A = A'" by (rule ri_seal_extension_naturality, fact sx, fact ex_at, fact ax, fact sa)
  have eq_b: "B = B'" by (rule ri_seal_extension_naturality, fact sy, fact ey_at, fact ay, fact sb)
  have rel_end: "R J ?H T A0 B0" by (rule ri_nwss_mon_apply, fact family_at, fact rel_at, fact ex_at, fact ey_at)
  show "ri_nwss_seal_image R J H T A B" unfolding eq_a eq_b
    by (rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sb)
qed

lemma ri_nwss_seal_image_pdis:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_pdis_at (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_pdis_at R G H T U V"
      by (rule ri_nwss_obligations_parts(6), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_pdis_mono[where R=R])
      fix J L T' A B
      assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_pdis_at R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_pdis_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_vdis:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_vdis_at (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_vdis_at R G H T U V"
      by (rule ri_nwss_obligations_parts(7), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_vdis_mono[where R=R])
      fix J L T' A B
      assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_vdis_at R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_vdis_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_mon:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_mon_at (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_mon_at R G H T U V"
      by (rule ri_nwss_obligations_parts(8), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_mon_mono[where R=R])
      fix J L T' A B
      assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_mon_at R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_mon_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

end
