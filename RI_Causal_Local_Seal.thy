theory RI_Causal_Local_Seal
  imports RI_Causal_Local_Promotion
begin

lemma ri_causal_local_seal_tau:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_tau_at k R G H T U V"
  unfolding ri_nwss_tau_at_def
proof (intro allI impI)
  fix M assume st: "ri_sem_tau k G H T U M"
  from ri_seal_tau_inversion[OF sx st] obtain A where
    child: "ri_sem_tau k G (H(h := Some K)) T X A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_causal_local_tau_match[OF child_obs child] obtain B where
    run_at: "ri_sem_tau_star k G (H(h := Some K)) T Y B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sy run_at] obtain N where
    run_new: "ri_sem_tau_star k G H T V N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "R G H T M N" by (rule ri_causal_target_seal, fact closed, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_tau_star k G H T V B \<and> R G H T M B"
    by (rule exI[where x=N], rule conjI, fact run_new, fact pair_new)
qed

lemma ri_causal_local_seal_out:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_out_at k R G H T U V"
  unfolding ri_nwss_out_at_def
proof (intro allI impI)
  fix l M
  assume lab: "ri_sem_output_label l" and st: "ri_nb_class_step k G H T U l M"
  have ok: "ri_nb_ok G H T l" by (fact st[unfolded ri_nb_class_step_def, THEN conjunct1])
  from ri_seal_output_inversion[OF sx lab st] obtain A where
    child: "ri_nb_class_step k G (H(h := Some K)) T X l A"
    and sa: "ri_handle_seal G H T h K A M" by (elim exE conjE)
  from ri_causal_local_out_match[OF child_obs lab child] obtain B where
    weak_at: "ri_sem_weak_out k G (H(h := Some K)) T Y l B"
    and rel_new: "R G (H(h := Some K)) T A B" by (elim exE conjE)
  from ri_seal_weak_output_forward[OF sy ok weak_at] obtain N where
    weak_new: "ri_sem_weak_out k G H T V l N" and sb: "ri_handle_seal G H T h K B N" by (elim exE conjE)
  have pair_new: "R G H T M N" by (rule ri_causal_target_seal, fact closed, fact rel_new, fact sa, fact sb)
  show "\<exists>B. ri_sem_weak_out k G H T V l B \<and> R G H T M B"
    by (rule exI[where x=N], rule conjI, fact weak_new, fact pair_new)
qed

lemma ri_causal_local_seal_nin:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_nin_at k R G H T U V"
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
  have nin_at: "ri_nwss_nin_at k R G ?J T X Y" by (rule ri_nwss_obligations_parts(2), fact child_obs)
  have matches_at: "(\<forall>w. ri_ref_kind G ?J w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G ?J T L w D A \<and>
        ri_known_challenge G ?J T u w L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z)) \<and>
    (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G ?J T L D A \<and>
        ri_fresh_challenge G ?J T u d L Y B \<and> ri_sem_tau_star k G ?J T B Z \<and> R G ?J T A Z))"
    using nin_at inner_at unfolding ri_nwss_nin_at_def by blast
  show "(\<forall>w. ri_ref_kind G H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z)) \<and>
    (\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z))"
  proof (rule conjI)
    show "\<forall>w. ri_ref_kind G H w = Some L \<longrightarrow>
      (\<exists>A B Z. ri_known_receive_res G H T L w C A \<and>
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z)"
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
        ri_known_challenge G H T u w L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z"
        by (rule exI[where x=A1], rule exI[where x=B1], rule exI[where x=Z], rule conjI, fact res_new,
          rule conjI, fact ch_new, rule conjI, fact new_path, rule ri_causal_target_seal, fact closed, fact rel_end, fact sa, fact sz)
    qed
  next
    show "\<forall>d. d \<notin> dom G \<longrightarrow>
      (\<exists>A B Z. ri_fresh_receive G H T L C A \<and>
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z)"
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
        ri_fresh_challenge G H T u d L V B \<and> ri_sem_tau_star k G H T B Z \<and> R G H T A Z"
        by (rule exI[where x=A1], rule exI[where x=B1], rule exI[where x=Z], rule conjI, fact res_new,
          rule conjI, fact ch_new, rule conjI, fact new_path, rule ri_causal_target_seal, fact closed, fact rel_end, fact sa, fact sz)
    qed
  qed
qed

lemma ri_causal_local_seal_vin:
  fixes G :: "'d::fs ri_nctx"
  assumes closed: "ri_causal_unary_closed R" and child_obs: "ri_nwss_obligations k R G (H(h := Some K)) T X Y"
    and sx: "ri_handle_seal G H T h K X U" and sy: "ri_handle_seal G H T h K Y V"
  shows "ri_nwss_vin_at k R G H T U V"
proof (unfold ri_nwss_vin_at_def, intro allI impI)
  fix d A v
  assume edge_at: "ri_sem_demand_class_step k G H T U d A"
    and pay_at: "ri_sem_supply_ok G H T d v"
  have hf: "h \<notin> dom H" by (fact sx[unfolded ri_handle_seal_def, THEN conjunct1])
  have ok: "ri_sem_demand_ok G H T d" by (fact edge_at[unfolded ri_sem_demand_class_step_def, THEN conjunct1])
  have pay_old: "ri_sem_supply_ok G (H(h := Some K)) T d v"
    by (rule ri_seal_supply_iff[THEN iffD2], fact ok, fact hf, fact pay_at)
  from ri_seal_demand_inversion[OF sx edge_at] obtain A0 where
    old_step: "ri_sem_demand_class_step k G (H(h := Some K)) T X d A0"
    and sa: "ri_handle_seal G H (ri_sem_demand_target G H T d) h K A0 A" by (elim exE conjE)
  have vin_at: "ri_nwss_vin_at k R G (H(h := Some K)) T X Y" by (rule ri_nwss_obligations_parts(3), fact child_obs)
  have ex_at: "\<exists>B C Z. ri_sem_discharge G (H(h := Some K)) T d v A0 B \<and>
      ri_demand_challenge G (H(h := Some K)) T d v Y C \<and>
      ri_sem_tau_star k G (H(h := Some K)) T C Z \<and> R G (H(h := Some K)) T B Z"
    using vin_at old_step pay_old unfolding ri_nwss_vin_at_def by blast
  from ex_at obtain B0 C0 Z0 where dis_at: "ri_sem_discharge G (H(h := Some K)) T d v A0 B0"
    and ch_at: "ri_demand_challenge G (H(h := Some K)) T d v Y C0"
    and path_at: "ri_sem_tau_star k G (H(h := Some K)) T C0 Z0"
    and rel_end: "R G (H(h := Some K)) T B0 Z0" by (elim exE conjE)
  from ri_seal_demand_discharge_forward[OF sa ok dis_at] obtain B where
    new_dis: "ri_sem_discharge G H T d v A B" and sb: "ri_handle_seal G H T h K B0 B" by (elim exE conjE)
  from ri_seal_demand_challenge_forward[OF sy ok ch_at] obtain C where
    new_ch: "ri_demand_challenge G H T d v V C" and sc_at: "ri_handle_seal G H T h K C0 C" by (elim exE conjE)
  from ri_seal_tau_star_forward[OF sc_at path_at] obtain Z where
    new_path: "ri_sem_tau_star k G H T C Z" and sz: "ri_handle_seal G H T h K Z0 Z" by (elim exE conjE)
  show "\<exists>B C Z. ri_sem_discharge G H T d v A B \<and>
      ri_demand_challenge G H T d v V C \<and> ri_sem_tau_star k G H T C Z \<and> R G H T B Z"
    by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z], rule conjI, fact new_dis,
        rule conjI, fact new_ch, rule conjI, fact new_path, rule ri_causal_target_seal, fact closed, fact rel_end, fact sb, fact sz)
qed


end
