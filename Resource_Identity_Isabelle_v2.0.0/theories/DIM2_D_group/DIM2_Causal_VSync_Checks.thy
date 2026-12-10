theory DIM2_Causal_VSync_Checks
  imports DIM2_Seal_Causal_Checks RI_Causal_Actual_VSync
begin

text \<open>Actual routed V-Sync, with source occurrence indices and the original reduction certificate.
  This checkpoint does not establish all Tau cases or that the causal family is an NWSS.\<close>

lemmas dim2_b5c1_replay = ri_cpar_route_pullback_cuts
  ri_cpar_record_vsync_partition ri_cpar_record_vsync_public_left_packet
  ri_cpar_record_slot_provenance ri_cpar_record_vsync_joint_residual
  ri_red_cert_joint_normalize_fixed_leaf ri_cpar_record_vsync_joint_partition
  ri_cpar_record_vsync_routed_partition ri_record_vsync_role_owner
  ri_cpar_vsync_cross_role_public ri_cpar_vsync_left_public_automatic
  ri_cpar_record_vsync_left_packet_from_receiver ri_cpar_record_cross_payload
  ri_all_cut_unique ri_all_sc_route_cut_square ri_all_sc_route_cuts_exists
  ri_colour_factor ri_colour_context_factor ri_all_spectator_terminal_recombine
  ri_cpar_vsync_local_source_recombined ri_cpar_record_vsync_localized_demand_recombined
  ri_cpar_actual_demand_match ri_cpar_actual_vsync_right

lemma dim2_empty_all_cut_square:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes h: "ri_all_sc_route G T P Q c M"
  shows "ri_all_cut_square G T P Q M"
  by (rule ri_all_sc_route_cut_square[OF h])

lemma dim2_empty_routed_partition:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct js"
  shows "\<exists>F0 P0 Z d q b N. 
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r js) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) \<and>
    ri_sc_route G T Z (ri_act_plug (ri_red_path r)
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs)))) b N \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    (\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r) \<and>
    (\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r) \<and>
    ri_act_wf G T (ri_red_path r) H U \<and>
    ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
    (ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address (ri_red_path r) @ [RIBLeft])
      \<in> ri_prefix_route RITagVIn (RIBCTrans d b) \<and>
    ri_sc_route G T (RIPPar F0 P0) (ri_act_plug (ri_red_path r) (RIPPar (RIPVIn e x A)
      (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs))))
      (RIBCTrans d b) (ri_route_comp (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) N) \<and>
    (\<exists>Packet b0 N0. Z = ri_act_plug (ri_red_path r) (RIPPar Packet (RIPVIn e x A)) \<and>
      ri_sc_route H U (RIPPar Packet (RIPVIn e x A))
        (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs))) b0 N0 \<and>
      ([RIBRight],[RIBLeft]) \<in> ri_prefix_route RITagVIn b0 \<and>
      (\<forall>t. ri_prefix_route t b = ri_prefix_context_route t (ri_red_path r) (ri_prefix_route t b0)))"
  by (rule ri_cpar_record_vsync_routed_partition[OF red leaf idx dis])

lemma dim2_empty_actual_vsync_right:
  fixes G :: "dim2_empty_grade ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and cross: "ri_causal_external_indices r rs \<noteq> []"
    and field: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>z delta zs nu F0 B Y d Q'.
    inj_on z (ri_resources k e) \<and> z ` ri_resources k e \<inter> insert x (dom U) = {} \<and>
    delta = ri_demand_restrict (ri_canonical_demand k e z) (z ` set (map ((!) rs) (ri_causal_external_indices r rs))) \<and>
    zs = map z (map ((!) rs) (ri_causal_external_indices r rs)) \<and>
    distinct zs \<and> set zs = dom delta \<and> dom delta \<noteq> {} \<and>
    ri_boundary_cuts (ri_chart_env G H c) T F (ri_cpar_left_paths (ri_cpar_vsync_sources r (ri_causal_external_indices r rs))) F0 \<and>
    ri_sc (ri_chart_env G H c) T F (RIPPar (ri_demand_providers delta nu zs) F0) \<and>
    (\<forall>n\<in>set (ri_causal_external_indices r rs). ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ri_chart_env G H c (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_lts k (ri_chart_env G H c) T P (RIADemand delta) B \<and>
    ri_proc_subst (ri_chart_env G H c) (ri_demand_target (ri_chart_env G H c) T delta)
      (ri_chart_env G H c) T id (ri_demand_subst (dom delta) nu) B Y \<and>
    ri_sc (ri_chart_env G H c) T (RIPPar F0 Y) V \<and>
    ri_sem_demand_ok G H T d \<and> ri_realize_demand c d = delta \<and> ri_sem_supply_ok G H T d nu \<and>
    ri_sem_demand_class_step k G H T (ri_config_class G H T c P) d
      (ri_config_class G H (ri_sem_demand_target G H T d) c B) \<and>
    ri_sem_discharge G H T d nu (ri_config_class G H (ri_sem_demand_target G H T d) c B)
      (ri_config_class G H T c Y) \<and>
    ri_red_star k (ri_chart_env G H c) T (RIPPar (ri_demand_providers delta nu zs) Q) Q' \<and>
    R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F0 Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F0 Q'))"
  by (rule ri_cpar_actual_vsync_right[OF cf cp cq red leaf recv cross field])

declare [[show_sorts = true]]
thm dim2_b5c1_replay

ML \<open>
  val dim2_b5c1_facts = @{thms dim2_b5c1_replay dim2_empty_all_cut_square
    dim2_empty_routed_partition dim2_empty_actual_vsync_right};
  val dim2_b5c1_oracles = Thm_Deps.all_oracles dim2_b5c1_facts;
  val _ = if null dim2_b5c1_oracles then
    writeln ("DIM2 B5c1 selected-fact oracle audit: 0 oracles; facts=" ^
      Int.toString (length dim2_b5c1_facts))
    else error "DIM2 B5c1 selected-fact oracle audit failed";
\<close>

end
