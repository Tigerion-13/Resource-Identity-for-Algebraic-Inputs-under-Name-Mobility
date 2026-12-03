theory RI_NWSS_Seal_NIn_Field
  imports RI_Seal_Name_Challenge
begin

text \<open>Consume one reflected inner residual and its common opening.
Known reception uses the original noninjective substitution graph;
fresh reception closes the opening. Fresh challenges retain the
requested public index, which need not equal the common opening.\<close>
lemma ri_nwss_seal_nin_field:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and rel_at: "R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_nin_at k (ri_nwss_seal_image R) G H T U V"
proof (unfold ri_nwss_nin_at_def, intro allI impI)
  fix u L C assume edge_at: "ri_nin_res_step k G H T U u L C"
  let ?J = "H(h := Some K)"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have chan_at: "ri_ref_kind G H u = Some RINameKind" by (fact ri_nin_step_source_parts(2)[OF edge_at])
  have ex_at: "\<exists>D b A B. b \<notin> {} \<and> b \<notin> dom G \<and>
    ri_nin_res_step k G ?J T X u L D \<and>
    ri_name_res_open G ?J T L D b A \<and> ri_name_res_open G H T L C b B \<and>
    ri_handle_seal (G(b := Some L)) H T h K A B"
    by (rule ri_seal_nin_res_inversion, fact sx, fact edge_at, simp)
  from ex_at obtain D b A B where inner_at: "ri_nin_res_step k G ?J T X u L D"
    and oi: "ri_name_res_open G ?J T L D b A" and oo: "ri_name_res_open G H T L C b B"
    and sb: "ri_handle_seal (G(b := Some L)) H T h K A B" by (elim exE conjE)
  have cc: "C \<in> ri_name_res_carrier G H T L" by (rule ri_nin_res_step_target, fact edge_at)
  have obs_at: "ri_nwss_obligations k R G ?J T X Y" by (rule ri_nwss_parts(4), fact family_at, fact rel_at)
  have nin_at: "ri_nwss_nin_at k R G ?J T X Y" by (rule ri_nwss_obligations_parts(2), fact obs_at)
  have matches_at: "(\<forall>w. ri_ref_kind G ?J w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G ?J T L w D A \<and>
        ri_known_challenge G ?J T u w L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z)) \<and>
    (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G ?J T L D A \<and>
        ri_fresh_challenge G ?J T u d L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z))"
    using nin_at inner_at unfolding ri_nwss_nin_at_def by blast
  show "(\<forall>w. ri_ref_kind G H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z)) \<and>
    (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z))"
  proof (rule conjI)
    show "\<forall>w. ri_ref_kind G H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z)"
    proof (intro allI impI)
      fix w assume kind_at: "ri_ref_kind G H w = Some L"
      have kind_big: "ri_ref_kind G ?J w = Some L" by (rule ri_seal_decl_preserved, fact kind_at, fact hf)
      have ex_match: "\<exists>A B Z. ri_known_receive_res G ?J T L w D A \<and>
        ri_known_challenge G ?J T u w L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z"
        using matches_at kind_big by blast
      from ex_match obtain A0 B0 Z0 where recv_at: "ri_known_receive_res G ?J T L w D A0"
        and ch_at: "ri_known_challenge G ?J T u w L Y B0" and path_at: "ri_sem_tau_star k G ?J T B0 Z0"
        and rel_end: "R G ?J T A0 Z0" by (elim exE conjE)
      have recv_open: "ri_known_receive G ?J T b L w A A0" by (rule ri_known_receive_res_open, fact recv_at, fact oi)
      from ri_seal_known_receive_forward[OF sb kind_at recv_open] obtain A1 where recv_new: "ri_known_receive G H T b L w B A1"
        and sa: "ri_handle_seal G H T h K A0 A1" by (elim exE conjE)
      have res_new: "ri_known_receive_res G H T L w C A1" unfolding ri_known_receive_res_def
        by (rule conjI, fact cc, rule exI[where x=b], rule exI[where x=B], rule conjI, fact oo, fact recv_new)
      from ri_seal_known_challenge_forward[OF sy chan_at kind_at ch_at] obtain B1 where ch_new: "ri_known_challenge G H T u w L V B1"
        and s1: "ri_handle_seal G H T h K B0 B1" by (elim exE conjE)
      from ri_seal_tau_star_forward[OF s1 path_at] obtain Z where new_path: "ri_sem_tau_star k G H T B1 Z"
        and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
      show "\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z"
        by (rule exI[where x=A1], rule exI[where x=B1], rule exI[where x=Z], rule conjI, fact res_new,
          rule conjI, fact ch_new, rule conjI, fact new_path, rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sz)
    qed
  next
    show "\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z)"
    proof (intro allI impI)
      fix d assume df: "d \<notin> dom G"
      have ex_match: "\<exists>A B Z. ri_fresh_receive G ?J T L D A \<and>
        ri_fresh_challenge G ?J T u d L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z"
        using matches_at df by blast
      from ex_match obtain A0 B0 Z0 where recv_at: "ri_fresh_receive G ?J T L D A0"
        and ch_at: "ri_fresh_challenge G ?J T u d L Y B0" and path_at: "ri_sem_tau_star k G ?J T B0 Z0"
        and rel_end: "R G ?J T A0 Z0" by (elim exE conjE)
      have recv_open: "ri_name_close_at G ?J T b L A A0" by (rule ri_fresh_receive_open, fact recv_at, fact oi)
      from ri_seal_name_close_forward[OF sb recv_open] obtain A1 where recv_new: "ri_name_close_at G H T b L B A1"
        and sa: "ri_handle_seal G H T h K A0 A1" by (elim exE conjE)
      have res_new: "ri_fresh_receive G H T L C A1" unfolding ri_fresh_receive_def
        by (rule conjI, fact cc, rule exI[where x=b], rule exI[where x=B], rule conjI, fact oo, fact recv_new)
      from ri_seal_fresh_challenge_forward[OF sy chan_at ch_at] obtain B1 where ch_new: "ri_fresh_challenge G H T u d L V B1"
        and s1: "ri_handle_seal G H T h K B0 B1" by (elim exE conjE)
      from ri_seal_tau_star_forward[OF s1 path_at] obtain Z where new_path: "ri_sem_tau_star k G H T B1 Z"
        and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
      show "\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> ri_nwss_seal_image R G H T A Z"
        by (rule exI[where x=A1], rule exI[where x=B1], rule exI[where x=Z], rule conjI, fact res_new,
          rule conjI, fact ch_new, rule conjI, fact new_path, rule ri_nwss_seal_imageI, fact rel_end, fact sa, fact sz)
    qed
  qed
qed

lemma ri_nwss_seal_image_nin:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_nin_at k (ri_nwss_seal_image R) G H T U V"
proof -
  from pair_at have cases_at: "R G H T U V \<or> (\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
    ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V)" unfolding ri_nwss_seal_image_def .
  from cases_at show ?thesis
  proof (rule disjE)
    assume rel_at: "R G H T U V"
    have field_at: "ri_nwss_nin_at k R G H T U V" by (rule ri_nwss_obligations_parts(2), rule ri_nwss_parts(4), fact family_at, fact rel_at)
    show ?thesis
    proof (rule ri_nwss_nin_mono[where R=R])
      fix J L T' A B assume rel_new: "R J L T' A B"
      show "ri_nwss_seal_image R J L T' A B" unfolding ri_nwss_seal_image_def by (rule disjI1, fact rel_new)
    next
      show "ri_nwss_nin_at k R G H T U V" by (fact field_at)
    qed
  next
    assume ex_at: "\<exists>h K X Y. R G (H(h := Some K)) T X Y \<and>
      ri_handle_seal G H T h K X U \<and> ri_handle_seal G H T h K Y V"
    from ex_at obtain h K X Y where rel_at: "R G (H(h := Some K)) T X Y"
      and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V" by (elim exE conjE)
    show ?thesis by (rule ri_nwss_seal_nin_field, fact family_at, fact rel_at, fact sx, fact sy)
  qed
qed

lemma ri_nwss_seal_image_six_fields:
  fixes G :: "'d::fs ri_nctx"
  assumes family_at: "ri_nwss k R" and pair_at: "ri_nwss_seal_image R G H T U V"
  shows "ri_nwss_nin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_vin_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_tau_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_out_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_bout_at k (ri_nwss_seal_image R) G H T U V \<and>
    ri_nwss_world_at (ri_nwss_seal_image R) G H T U V"
  by (rule conjI, rule ri_nwss_seal_image_nin, fact family_at, fact pair_at,
      rule ri_nwss_seal_image_five_fields, fact family_at, fact pair_at)

end
