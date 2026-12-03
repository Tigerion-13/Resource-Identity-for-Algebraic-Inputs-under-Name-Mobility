theory RI_Causal_Primitive_Provenance
  imports RI_Causal_Prefix_Record
begin

text \<open>Inverting the exact pre-route of the given reduction record.
  In particular the V-Sync receiver and every provider come from the
  SAME record, not from independently chosen reductions.\<close>

definition ri_record_prefix_origin where
  "ri_record_prefix_origin r t i =
    ri_route_at (converse (ri_red_prefix_pre t r)) (ri_active_address (ri_red_path r) @ i)"

lemma ri_cpar_prefix_partition:
  assumes pos: "i \<in> ri_prefix_positions t (RIPPar F P)"
  shows "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_prefix_positions t F) \<or>
    (\<exists>j. i = RIBRight # j \<and> j \<in> ri_prefix_positions t P)"
  using pos unfolding ri_prefix_positions_par ri_path_prefix_def by auto

lemma ri_record_prefix_slot_pair:
  assumes red: "ri_red_cert k G T X Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,p)"
    and selected: "(t,i) \<in> set (ri_primitive_slots p)"
  shows "(ri_record_prefix_origin r t i,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
    and "\<exists>!j. (j,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
    and "ri_record_prefix_origin r t i \<in> ri_prefix_positions t X"
proof -
  let ?C = "ri_red_path r"
  let ?M = "ri_red_prefix_pre t r"
  let ?j = "ri_active_address ?C @ i"
  let ?src = "ri_record_prefix_origin r t i"
  have ex: "\<exists>c d. ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L V p \<and>
      ri_sc_route G T X (ri_act_plug ?C L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug ?C V) Y d (ri_red_post_route r)"
    by (rule ri_red_cert_normalize_fixed_leaf, fact red, fact leaf)
  from ex obtain c d where prim: "ri_prim_cert k H U L V p" by (elim exE conjE)
  have loc: "i \<in> ri_prefix_positions t L" by (rule ri_primitive_slot_member, fact prim, fact selected)
  have dst: "?j \<in> ri_prefix_positions t (ri_act_plug ?C L)" by (rule ri_prefix_address_member, fact loc)
  have raw: "ri_route_bij (ri_prefix_positions t X)
    (ri_prefix_positions t (ri_act_plug ?C (ri_prefix_leaf_source (ri_red_leaf r)))) ?M"
    by (rule ri_red_prefix_pre_bij, fact red)
  have bij: "ri_route_bij (ri_prefix_positions t X) (ri_prefix_positions t (ri_act_plug ?C L)) ?M"
    by (fact raw[unfolded leaf ri_prefix_leaf_source.simps])
  have pair: "(?src,?j) \<in> ?M" unfolding ri_record_prefix_origin_def
    by (rule ri_cpar_route_inverse_pair, fact bij, fact dst)
  show "(?src,?j) \<in> ?M" by (fact pair)
  show "\<exists>!j. (j,?j) \<in> ?M"
  proof (rule ex1I[where a="?src"])
    show "(?src,?j) \<in> ?M" by (fact pair)
    fix h assume hp: "(h,?j) \<in> ?M"
    show "h = ?src" unfolding ri_record_prefix_origin_def
      by (rule ri_cpar_route_inverse_unique, fact bij, fact dst, fact hp)
  qed
  have mem: "?src \<in> Domain ?M" by (rule DomainI, fact pair)
  show "?src \<in> ri_prefix_positions t X" by (fact mem[unfolded ri_route_bij_parts(1)[OF bij]])
qed

theorem ri_cpar_record_slot_provenance:
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,p)"
    and selected: "(t,i) \<in> set (ri_primitive_slots p)"
  shows "(ri_record_prefix_origin r t i,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
    and "(\<exists>j. ri_record_prefix_origin r t i = RIBLeft # j \<and> ri_prefix_exposed_at t G T F j) \<or>
      (\<exists>j. ri_record_prefix_origin r t i = RIBRight # j \<and> ri_prefix_exposed_at t G T P j)"
proof -
  let ?src = "ri_record_prefix_origin r t i"
  show "(?src,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
    by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact selected)
  have pos: "?src \<in> ri_prefix_positions t (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact selected)
  have wf: "ri_proc_wf G T (RIPPar F P)"
    by (rule ri_red_typed[THEN conjunct1], rule ri_red_cert_forget, fact red)
  note parts = ri_completion_wf_par_components[OF wf]
  from ri_cpar_prefix_partition[OF pos] show "(\<exists>j. ?src = RIBLeft # j \<and> ri_prefix_exposed_at t G T F j) \<or>
      (\<exists>j. ?src = RIBRight # j \<and> ri_prefix_exposed_at t G T P j)"
  proof (rule disjE)
    assume ex: "\<exists>j. ?src = RIBLeft # j \<and> j \<in> ri_prefix_positions t F"
    from ex obtain j where eq: "?src = RIBLeft # j" and j: "j \<in> ri_prefix_positions t F" by (elim exE conjE)
    have at: "ri_prefix_exposed_at t G T F j" by (rule ri_prefix_exposed_total, fact parts[THEN conjunct1], fact j)
    show ?thesis by (rule disjI1, rule exI[where x=j], rule conjI, fact eq, fact at)
  next
    assume ex: "\<exists>j. ?src = RIBRight # j \<and> j \<in> ri_prefix_positions t P"
    from ex obtain j where eq: "?src = RIBRight # j" and j: "j \<in> ri_prefix_positions t P" by (elim exE conjE)
    have at: "ri_prefix_exposed_at t G T P j" by (rule ri_prefix_exposed_total, fact parts[THEN conjunct2], fact j)
    show ?thesis by (rule disjI2, rule exI[where x=j], rule conjI, fact eq, fact at)
  qed
qed

lemma ri_cpar_vsync_receiver_origin:
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,RIBPVSync e D x A W rs v)"
  shows "(ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_red_prefix_pre RITagVIn r"
    and "(\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # j \<and> ri_prefix_exposed_at RITagVIn G T F j) \<or>
      (\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # j \<and> ri_prefix_exposed_at RITagVIn G T P j)"
proof -
  have selected: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  show "(ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address (ri_red_path r) @ [RIBRight]) \<in> ri_red_prefix_pre RITagVIn r"
    by (rule ri_cpar_record_slot_provenance(1), fact red, fact leaf, fact selected)
  show "(\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # j \<and> ri_prefix_exposed_at RITagVIn G T F j) \<or>
      (\<exists>j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # j \<and> ri_prefix_exposed_at RITagVIn G T P j)"
    by (rule ri_cpar_record_slot_provenance(2), fact red, fact leaf, fact selected)
qed

lemma ri_record_provider_origin_exact:
  assumes red: "ri_red_cert k G T X Y r"
  shows "ri_record_prefix_origin r RITagVOut (ri_boundary_slot j) =
    ri_route_at (converse (ri_red_pre_route r)) (ri_vsync_slot (ri_red_path r) j)"
proof -
  have eq: "ri_red_prefix_pre RITagVOut r = ri_red_pre_route r"
    by (rule ri_red_prefix_pre_value_exact, fact red)
  show ?thesis unfolding ri_record_prefix_origin_def eq ri_vsync_slot_def by (rule refl)
qed

text \<open>The actual primitive context determines the local declarations
  of all input subjects. This is a lexical certificate on that actual
  path; it does NOT yet match private owner coordinates across SC.\<close>
lemma ri_record_vsync_subject_lexical_owner:
  assumes red: "ri_red_cert k G T X Y r"
    and leaf: "ri_red_leaf r = (H,U,L,V,RIBPVSync e D x A W rs v)"
    and sub: "a \<in> ri_input_names e"
  shows "(a \<in> dom G \<and> H a = G a) \<or>
    (a \<notin> dom G \<and> (\<exists>!j. j < length (ri_prefix_binder_list (ri_red_path r)) \<and>
      ri_prefix_binder_list (ri_red_path r) ! j = a))"
proof -
  let ?C = "ri_red_path r"
  have ex: "\<exists>c d. ri_act_wf G T ?C H U \<and>
      ri_prim_cert k H U L V (RIBPVSync e D x A W rs v) \<and>
      ri_sc_route G T X (ri_act_plug ?C L) c (ri_red_pre_route r) \<and>
      ri_sc_route G T (ri_act_plug ?C V) Y d (ri_red_post_route r)"
    by (rule ri_red_cert_normalize_fixed_leaf, fact red, fact leaf)
  from ex obtain c d where ctx: "ri_act_wf G T ?C H U"
    and prim: "ri_prim_cert k H U L V (RIBPVSync e D x A W rs v)" by (elim exE conjE)
  have dim: "ri_input_dim H e D" using ri_prim_cert_vsync_data[OF prim] by blast
  have dom: "a \<in> dom H" by (rule subsetD, rule ri_input_names_typed, fact dim, fact sub)
  from dom obtain K where local_decl: "H a = Some K" unfolding dom_def by auto
  show ?thesis
  proof (cases "a \<in> dom G")
    case True
    have dis: "dom G \<inter> ri_boundary_binders ?C = {}" by (rule ri_prefix_context_binders_disjoint, fact ctx)
    have fresh: "a \<notin> ri_boundary_binders ?C" using True dis by auto
    have eq: "H a = G a" by (rule ri_boundary_context_decl, fact ctx, fact fresh)
    show ?thesis by (rule disjI1, rule conjI, fact True, fact eq)
  next
    case False
    have owner: "\<exists>!j. j < length (ri_prefix_binder_list ?C) \<and> ri_prefix_binder_list ?C ! j = a"
      by (rule ri_prefix_private_binder_unique, fact ctx, fact local_decl, fact False)
    show ?thesis by (rule disjI2, rule conjI, fact False, fact owner)
  qed
qed

end
