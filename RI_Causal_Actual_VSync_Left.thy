theory RI_Causal_Actual_VSync_Left
  imports RI_Causal_Spectator_VSync
begin

text \<open>Crossing V-Sync with its receiver in F. Swap only the source
  certificate, so the selected providers in P come from the original
  record. The extracted receiver endpoint Y is the common spectator
  after the actual communication.\<close>
theorem ri_cpar_actual_vsync_left:
  fixes G :: "'d::fs ri_nctx"
  assumes field: "\<And>X Z. R G H T X Z \<Longrightarrow> ri_nwss_out_at k R G H T X Z"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # i"
    and provider: "n < length rs" "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_swap_record[OF red leaf] obtain r' where
    red_swap: "ri_red_cert k (ri_chart_env G H c) T (RIPPar P F) V r'"
    and leaf_eq: "ri_red_leaf r' = ri_red_leaf r"
    and side: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v)) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBLeft # j)"
    by (elim exE conjE)
  have leaf_swap: "ri_red_leaf r' = (J,U,L,W0,RIBPVSync e D x A W rs v)" by (fact leaf_eq[unfolded leaf])
  have recv_slot: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  have idx_n: "n \<in> set [0..<length rs]" using provider(1) by simp
  have out_mem: "(RITagVOut,ri_boundary_slot n) \<in> set (map (\<lambda>j. (RITagVOut,ri_boundary_slot j)) [0..<length rs])"
    by (simp only: set_map, rule imageI, fact idx_n)
  have out_slot: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
    using out_mem by simp
  have recv_swap: "ri_record_prefix_origin r' RITagVIn [RIBRight] = RIBRight # i"
    using side recv_slot recv by blast
  have out_swap: "ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    using side out_slot provider(2) by blast
  have mem: "n \<in> set (ri_causal_external_indices r' rs)"
    unfolding ri_causal_external_indices_exact using provider(1) out_swap by blast
  have cross_swap: "ri_causal_external_indices r' rs \<noteq> []" using mem by auto
  let ?G = "ri_chart_env G H c"
  let ?js = "ri_causal_external_indices r' rs"
  have idx: "\<forall>n\<in>set ?js. n < length rs" by (rule ri_causal_external_indices_valid(2))
  have dis: "distinct ?js" by (rule ri_causal_external_indices_valid(1))
  have left: "\<forall>n\<in>set ?js. \<exists>j. ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    by (rule ri_causal_external_indices_valid(3))
  have right: "\<forall>n<length rs. n \<notin> set ?js \<longrightarrow> (\<exists>j. ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n) = RIBRight # j)"
    by (rule ri_causal_external_indices_cover, fact red_swap, fact leaf_swap)
  from ri_causal_record_fresh_coordinates[OF red_swap leaf_swap] obtain z where
    inj: "inj_on z (ri_resources k e)" and fresh: "z ` ri_resources k e \<inter> insert x (dom U) = {}" by (elim exE conjE)
  let ?E = "set (map ((!) rs) ?js)"
  let ?delta = "ri_demand_restrict (ri_canonical_demand k e z) (z ` ?E)"
  let ?zs = "map z (map ((!) rs) ?js)"
  have assembled: "\<exists>nu F0 C0 B Y0 Y1 Z d M ps q.
    ri_demand_ok ?G T ?delta \<and> ri_demand_assignment ?G T ?delta nu \<and>
    distinct ?zs \<and> set ?zs = dom ?delta \<and> dom ?delta \<noteq> {} \<and>
    ri_boundary_cuts ?G T P (ri_cpar_left_paths (ri_cpar_vsync_sources r' ?js)) F0 \<and>
    ri_sc ?G T P (RIPPar (ri_demand_providers ?delta nu ?zs) F0) \<and>
    (\<forall>n\<in>set ?js. ri_public_output_at P
      (tl (ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_all_sc_route ?G T (RIPPar F0 F) Z d M \<and>
    ri_act_wf ?G T C0 J U \<and> ri_active_address C0 = ri_active_address (ri_red_path r') \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf J U B \<longrightarrow> ri_all_cuts ?G T (ri_act_plug (ri_red_path r') B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)) \<and>
    ri_sc_route ?G T (ri_act_plug (ri_red_path r') W) V q (ri_red_post_route r') \<and>
    ri_lts k ?G T F (RIADemand ?delta) B \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) (v \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y1 \<and>
    ri_sc ?G T Y1 Y0 \<and> ri_sc ?G T Y0 (ri_act_plug C0 W) \<and>
    ri_sc ?G T (RIPPar F0 Y1) V"
    by (rule ri_cpar_record_vsync_localized_demand_recombined[OF red_swap leaf_swap idx dis cross_swap recv_swap left right inj fresh]; (rule reflexive | rule refl))
  from assembled obtain nu F0 C0 B Y0 Y Z d M ps q where
    ok: "ri_demand_ok ?G T ?delta" and pay: "ri_demand_assignment ?G T ?delta nu"
    and dz: "distinct ?zs" and sz: "set ?zs = dom ?delta" and ne: "dom ?delta \<noteq> {}"
    and cut: "ri_boundary_cuts ?G T P (ri_cpar_left_paths (ri_cpar_vsync_sources r' ?js)) F0"
    and exposed: "ri_sc ?G T P (RIPPar (ri_demand_providers ?delta nu ?zs) F0)"
    and payload: "\<forall>n\<in>set ?js. ri_public_output_at P
      (tl (ri_record_prefix_origin r' RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. ?G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))"
    and step: "ri_lts k ?G T F (RIADemand ?delta) B"
    and graph: "ri_proc_subst ?G (ri_demand_target ?G T ?delta) ?G T id (ri_demand_subst (dom ?delta) nu) B Y"
    and terminal: "ri_sc ?G T (RIPPar F0 Y) V" by (elim exE conjE)
  have result: "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c F0) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (ri_demand_providers ?delta nu ?zs) Q')) \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar Y Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_cpar_spectator_demand_match, (rule field; assumption), fact cf, fact cp, fact cq, fact rel,
        fact exposed, fact pay, fact dz, fact sz, fact step, fact graph, fact terminal)
  from result obtain Q' where
    run: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar Y Q'))"
    and related: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))"
    by (elim exE conjE)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPPar Y Q')"], rule conjI, fact run, fact related)
qed

end
