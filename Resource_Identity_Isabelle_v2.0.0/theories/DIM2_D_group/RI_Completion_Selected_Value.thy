theory RI_Completion_Selected_Value
  imports RI_Completion_Selected_Path
    RI_Causal_Actual_VSync
    RI_Causal_Closure_Complete
begin

text \<open>Extract the complete packet selected by the actual mixed V-Sync
  certificate, before invoking any relational matching theorem. The
  selected indices, typed payload comparison, receiver discharge graph,
  and mixed terminal SC share the same existential witnesses.\<close>
lemma ri_rc_b_selected_value_packet:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and cross: "ri_causal_external_indices r rs \<noteq> []"
  shows "\<exists>z delta zs nu F0 B Y.
    inj_on z (ri_resources k e) \<and> z ` ri_resources k e \<inter> insert x (dom U) = {} \<and>
    delta = ri_demand_restrict (ri_canonical_demand k e z) (z ` set (map ((!) rs) (ri_causal_external_indices r rs))) \<and>
    zs = map z (map ((!) rs) (ri_causal_external_indices r rs)) \<and>
    ri_demand_ok G T delta \<and> ri_demand_assignment G T delta nu \<and>
    distinct zs \<and> set zs = dom delta \<and> dom delta \<noteq> {} \<and>
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r (ri_causal_external_indices r rs))) F0 \<and>
    ri_sc G T F (RIPPar (ri_demand_providers delta nu zs) F0) \<and>
    (\<forall>n\<in>set (ri_causal_external_indices r rs). ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_lts k G T P (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) B Y \<and>
    ri_sc G T (RIPPar F0 Y) V"
proof -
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
    ri_demand_ok G T ?delta \<and> ri_demand_assignment G T ?delta nu \<and>
    distinct ?zs \<and> set ?zs = dom ?delta \<and> dom ?delta \<noteq> {} \<and>
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r ?js)) F0 \<and>
    ri_sc G T F (RIPPar (ri_demand_providers ?delta nu ?zs) F0) \<and>
    (\<forall>n\<in>set ?js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_all_sc_route G T (RIPPar F0 P) Z d M \<and>
    ri_act_wf G T C0 J U \<and> ri_active_address C0 = ri_active_address (ri_red_path r) \<and>
    distinct ps \<and> set ps = ri_all_positions F0 \<and>
    (\<forall>B. ri_proc_wf J U B \<longrightarrow> ri_all_cuts G T (ri_act_plug (ri_red_path r) B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_lts k G T P (RIADemand ?delta) B \<and>
    ri_proc_subst G (ri_demand_target G T ?delta) G T id (ri_demand_subst (dom ?delta) (v \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst G (ri_demand_target G T ?delta) G T id (ri_demand_subst (dom ?delta) nu) B Y1 \<and>
    ri_sc G T Y1 Y0 \<and> ri_sc G T Y0 (ri_act_plug C0 W) \<and>
    ri_sc G T (RIPPar F0 Y1) V"
    by (rule ri_cpar_record_vsync_localized_demand_recombined[OF red leaf idx dis cross recv left right inj fresh]; (rule reflexive | rule refl))
  from assembled obtain nu F0 C0 B Y0 Y Z d M ps q where
    ok: "ri_demand_ok G T ?delta" and pay: "ri_demand_assignment G T ?delta nu"
    and dz: "distinct ?zs" and sz: "set ?zs = dom ?delta" and ne: "dom ?delta \<noteq> {}"
    and cut: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r ?js)) F0"
    and exposed: "ri_sc G T F (RIPPar (ri_demand_providers ?delta nu ?zs) F0)"
    and payload: "\<forall>n\<in>set ?js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))"
    and step: "ri_lts k G T P (RIADemand ?delta) B"
    and graph: "ri_proc_subst G (ri_demand_target G T ?delta) G T id (ri_demand_subst (dom ?delta) nu) B Y"
    and terminal: "ri_sc G T (RIPPar F0 Y) V" by (elim exE conjE)
  show ?thesis
    by (rule exI[where x=z], rule exI[where x="?delta"], rule exI[where x="?zs"],
      rule exI[where x=nu], rule exI[where x=F0], rule exI[where x=B], rule exI[where x=Y],
      rule conjI, fact inj, rule conjI, fact fresh, rule conjI, rule refl, rule conjI, rule refl,
      rule conjI, fact ok, rule conjI, fact pay, rule conjI, fact dz, rule conjI, fact sz, rule conjI, fact ne,
      rule conjI, fact cut, rule conjI, fact exposed, rule conjI, fact payload,
      rule conjI, fact step, rule conjI, fact graph, fact terminal)
qed


text \<open>For a single selected provider, its output action uses the
  actual primitive's payload (up to the original polynomial equality).
  This does not infer that a general value observer has exactly one slot:
  that property must follow from the observer's input expression.\<close>
lemma ri_rc_b_selected_value_single:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and one: "ri_causal_external_indices r rs = [j]"
  shows "\<exists>p z delta nu F0 B Y K.
    ri_record_prefix_origin r RITagVOut (ri_boundary_slot j) = RIBLeft # p \<and>
    ri_boundary_cut G T F p F0 \<and>
    G (ri_rho e (rs ! j)) = Some (RIValueKind K) \<and>
    ri_value_eq T K (nu (z (rs ! j))) (v (rs ! j)) \<and>
    ri_lts k G T F (RIAVOut (ri_rho e (rs ! j)) (v (rs ! j))) F0 \<and>
    ri_lts k G T P (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) B Y \<and>
    ri_sc G T (RIPPar F0 Y) V"
proof -
  have cross: "ri_causal_external_indices r rs \<noteq> []" unfolding one by simp
  from ri_rc_b_selected_value_packet[OF red leaf recv cross] obtain z delta zs nu F0 B Y where
    cut: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r (ri_causal_external_indices r rs))) F0"
    and payload: "\<forall>n\<in>set (ri_causal_external_indices r rs). ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))"
    and input: "ri_lts k G T P (RIADemand delta) B"
    and graph: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) B Y"
    and post_sc: "ri_sc G T (RIPPar F0 Y) V" by (elim exE conjE)
  have jm: "j \<in> set (ri_causal_external_indices r rs)" unfolding one by simp
  from ri_causal_external_indices_valid(3)[THEN bspec, OF jm] obtain p where
    origin: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot j) = RIBLeft # p" by (elim exE)
  have paths: "ri_cpar_left_paths (ri_cpar_vsync_sources r (ri_causal_external_indices r rs)) = [p]"
    unfolding one ri_cpar_left_paths_def ri_cpar_vsync_sources_def ri_cpar_vsync_slots_def
    using origin[unfolded ri_record_provider_origin_exact[OF red]] by simp
  have cut_one: "ri_boundary_cuts G T F [p] F0" by (fact cut[unfolded paths])
  from ri_boundary_cuts_cons_inv[OF cut_one] obtain C where first: "ri_boundary_cut G T F p C"
    and tail: "ri_boundary_cuts G T C [] F0" by (elim exE conjE)
  have ce: "C = F0" by (rule ri_boundary_cuts_nil_inv[OF tail])
  have exact_cut: "ri_boundary_cut G T F p F0" by (fact first[unfolded ce])
  from payload[THEN bspec, OF jm] obtain K where
    look0: "ri_public_output_at F (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot j)))
      (ri_rho e (rs ! j)) (nu (z (rs ! j)))"
    and decl: "G (ri_rho e (rs ! j)) = Some (RIValueKind K)"
    and eq: "ri_value_eq T K (nu (z (rs ! j))) (v (rs ! j))" by (elim conjE exE)
  have look: "ri_public_output_at F p (ri_rho e (rs ! j)) (nu (z (rs ! j)))"
    using look0 unfolding origin by simp
  have reverse_eq: "ri_value_eq T K (v (rs ! j)) (nu (z (rs ! j)))"
    using eq unfolding ri_value_eq_def by (blast intro: ri_poly_eq_sym)
  have visible: "ri_lts k G T F (RIAVOut (ri_rho e (rs ! j)) (v (rs ! j))) F0"
    by (rule ri_causal_value_cut_output, fact exact_cut, fact look, fact decl, fact reverse_eq)
  show ?thesis by (rule exI[where x=p], rule exI[where x=z], rule exI[where x=delta], rule exI[where x=nu],
      rule exI[where x=F0], rule exI[where x=B], rule exI[where x=Y], rule exI[where x=K],
      rule conjI, fact origin, rule conjI, fact exact_cut, rule conjI, fact decl, rule conjI, fact eq,
      rule conjI, fact visible, rule conjI, fact input, rule conjI, fact graph, fact post_sc)
qed

end
