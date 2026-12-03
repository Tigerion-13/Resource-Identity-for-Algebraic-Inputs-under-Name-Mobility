theory RI_Causal_Actual_VSync
  imports RI_Causal_Actual_Value_Matching
begin

text \<open>Actual right-receiver mixed V-Sync. The selected list is the
  complete list of LEFT-origin providers of the supplied reduction record.
  Fresh resource indices are constructed; no public-provider or
  packet-presentation hypothesis is imposed.\<close>
theorem ri_cpar_actual_vsync_right:
  fixes G :: "'d::fs ri_nctx"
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
proof -
  let ?G = "ri_chart_env G H c"
  let ?js = "ri_causal_external_indices r rs"
  have idx: "\<forall>n\<in>set ?js. n < length rs" by (rule ri_causal_external_indices_valid(2))
  have dis: "distinct ?js" by (rule ri_causal_external_indices_valid(1))
  have left: "\<forall>n\<in>set ?js. \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    by (rule ri_causal_external_indices_valid(3))
  have right: "\<forall>n<length rs. n \<notin> set ?js \<longrightarrow> (\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j)"
    by (rule ri_causal_external_indices_cover, fact red, fact leaf)
  from ri_causal_record_fresh_coordinates[OF red leaf] obtain z where
    inj: "inj_on z (ri_resources k e)" and fresh: "z ` ri_resources k e \<inter> insert x (dom U) = {}" by (elim exE conjE)
  let ?E = "set (map ((!) rs) ?js)"
  let ?delta = "ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E)"
  let ?zs = "map z (map ((!) rs) ?js)"
  have assembled: "\<exists>nu F0 C0 B Y0 Y1 Z d M ps q.
    ri_demand_ok ?G T ?delta \<and> ri_demand_assignment ?G T ?delta nu \<and>
    distinct ?zs \<and> set ?zs = dom ?delta \<and> dom ?delta \<noteq> {} \<and>
    ri_boundary_cuts ?G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r ?js)) F0 \<and>
    ri_sc ?G T F (RIPPar (ri_demand_providers ?delta nu ?zs) F0) \<and>
    (\<forall>n\<in>set ?js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_all_sc_route ?G T (RIPPar F0 P) Z d M \<and>
    ri_act_wf ?G T C0 J U \<and> ri_active_address C0 = ri_active_address (ri_red_path r) \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf J U B \<longrightarrow> ri_all_cuts ?G T (ri_act_plug (ri_red_path r) B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)) \<and>
    ri_sc_route ?G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_lts k ?G T P (RIADemand ?delta) B \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) (v \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y1 \<and>
    ri_sc ?G T Y1 Y0 \<and> ri_sc ?G T Y0 (ri_act_plug C0 W) \<and>
    ri_sc ?G T (RIPPar F0 Y1) V"
    by (rule ri_cpar_record_vsync_localized_demand_recombined[OF red leaf idx dis cross recv left right inj fresh]; (rule reflexive | rule refl))
  from assembled obtain nu F0 C0 B Y0 Y Z d M ps q where
    ok: "ri_demand_ok ?G T ?delta" and pay: "ri_demand_assignment ?G T ?delta nu"
    and dz: "distinct ?zs" and sz: "set ?zs = dom ?delta" and ne: "dom ?delta \<noteq> {}"
    and cut: "ri_boundary_cuts ?G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r ?js)) F0"
    and exposed: "ri_sc ?G T F (RIPPar (ri_demand_providers ?delta nu ?zs) F0)"
    and payload: "\<forall>n\<in>set ?js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))"
    and step: "ri_lts k ?G T P (RIADemand ?delta) B"
    and graph: "ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y"
    and terminal: "ri_sc ?G T (RIPPar F0 Y) V" by (elim exE conjE)
  from ri_cpar_actual_demand_match[OF cf cp cq ok pay dz sz ne exposed step graph terminal field] obtain sem Q' where
    good: "ri_sem_demand_ok G H T sem" and real: "ri_realize_demand c sem = ?delta"
    and supply_ok: "ri_sem_supply_ok G H T sem nu"
    and input: "ri_sem_demand_class_step k G H T (ri_config_class G H T c P) sem
      (ri_config_class G H (ri_sem_demand_target G H T sem) c B)"
    and discharge: "ri_sem_discharge G H T sem nu (ri_config_class G H (ri_sem_demand_target G H T sem) c B) (ri_config_class G H T c Y)"
    and raw: "ri_red_star k ?G T (RIPPar (ri_demand_providers ?delta nu ?zs) Q) Q'"
    and related: "R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q')"
    and defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F0 Q'))"
    and rel_end: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F0 Q'))" by (elim exE conjE)
  have package: "inj_on z (ri_resources k e) \<and> z ` ri_resources k e \<inter> insert x (dom U) = {} \<and>
    ?delta = ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E) \<and> ?zs = map z (map ((!) rs) ?js) \<and>
    distinct ?zs \<and> set ?zs = dom ?delta \<and> dom ?delta \<noteq> {} \<and>
    ri_boundary_cuts ?G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r ?js)) F0 \<and>
    ri_sc ?G T F (RIPPar (ri_demand_providers ?delta nu ?zs) F0) \<and>
    (\<forall>n\<in>set ?js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_lts k ?G T P (RIADemand ?delta) B \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y \<and>
    ri_sc ?G T (RIPPar F0 Y) V \<and>
    ri_sem_demand_ok G H T sem \<and> ri_realize_demand c sem = ?delta \<and> ri_sem_supply_ok G H T sem nu \<and>
    ri_sem_demand_class_step k G H T (ri_config_class G H T c P) sem (ri_config_class G H (ri_sem_demand_target G H T sem) c B) \<and>
    ri_sem_discharge G H T sem nu (ri_config_class G H (ri_sem_demand_target G H T sem) c B) (ri_config_class G H T c Y) \<and>
    ri_red_star k ?G T (RIPPar (ri_demand_providers ?delta nu ?zs) Q) Q' \<and>
    R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F0 Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F0 Q'))"
    by (rule conjI, fact inj, rule conjI, fact fresh, rule conjI, rule refl, rule conjI, rule refl,
      rule conjI, fact dz, rule conjI, fact sz, rule conjI, fact ne, rule conjI, fact cut,
      rule conjI, fact exposed, rule conjI, fact payload, rule conjI, fact step, rule conjI, fact graph, rule conjI, fact terminal,
      rule conjI, fact good, rule conjI, fact real, rule conjI, fact supply_ok, rule conjI, fact input,
      rule conjI, fact discharge, rule conjI, fact raw, rule conjI, fact related, rule conjI, fact defender, fact rel_end)
  show ?thesis by (rule exI[where x=z], rule exI[where x="?delta"], rule exI[where x="?zs"], rule exI[where x=nu],
    rule exI[where x=F0], rule exI[where x=B], rule exI[where x=Y], rule exI[where x=sem], rule exI[where x=Q'], fact package)
qed

end
