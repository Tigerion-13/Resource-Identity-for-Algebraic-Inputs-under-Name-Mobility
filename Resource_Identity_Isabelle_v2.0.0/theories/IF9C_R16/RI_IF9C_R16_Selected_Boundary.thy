theory RI_IF9C_R16_Selected_Boundary
  imports "DIM2_D_group.RI_Boundary_Record_Decomposition"
begin

text \<open>On an already selected certificate, explicit occurrence pairs
and the coverage predicate are equivalent. The route is that of r, not
an independently chosen structural-congruence witness.\<close>
lemma ri_if9c_record_consumes_iff_pairs:
  assumes route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) X c (ri_red_pre_route r)"
  shows "ri_record_consumes r zs rs \<longleftrightarrow>
    (\<forall>i<length zs. \<exists>j<length rs.
       (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r)"
proof
  assume h: "ri_record_consumes r zs rs"
  show "\<forall>i<length zs. \<exists>j<length rs.
       (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
    using ri_record_consumes_pairD[OF route h] by blast
next
  assume h: "\<forall>i<length zs. \<exists>j<length rs.
       (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
  show "ri_record_consumes r zs rs" by (rule ri_record_consumes_pairs[OF route]) (use h in blast)
qed

lemma ri_if9c_selected_boundary_slots:
  assumes red: "ri_red_cert k G T (RIPPar (ri_demand_providers delta nu zs) S) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x P W rs v)"
    and pairs: "\<forall>i<length zs. \<exists>j<length rs.
      (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
  shows "ri_record_consumes r zs rs \<and>
    (\<exists>f. inj_on f {i. i < length zs} \<and>
      (\<forall>i<length zs. f i < length rs \<and>
        (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) (f i)) \<in> ri_red_pre_route r))"
proof -
  from ri_red_cert_normalize_fixed_leaf[OF red leaf] obtain c d where
    prim: "ri_prim_cert k H U L R (RIBPVSync e D x P W rs v)"
    and pre: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)" by blast
  have src: "L = RIPPar (ri_provider_list e v rs) (RIPVIn e x P)"
    using ri_prim_cert_vsync_data[OF prim] by blast
  have cv: "ri_record_consumes r zs rs" using ri_if9c_record_consumes_iff_pairs[OF pre] pairs by blast
  have slots: "\<exists>f. inj_on f {i. i < length zs} \<and>
      (\<forall>i<length zs. f i < length rs \<and>
        (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) (f i)) \<in> ri_red_pre_route r)"
    by (rule ri_boundary_slot_transfer[OF pre[unfolded src]], rule ri_record_consumesD[OF cv], assumption)
  show ?thesis using cv slots by blast
qed

text \<open>Public selected-boundary interface: same source, same record,
same selected leaf, actual occurrence pairs, and same target V modulo SC.
This is not an existence theorem for another reduction of the same label.\<close>
theorem ri_if9c_boundary_selected_pairs:
  assumes red: "ri_red_cert k G T (RIPPar (ri_demand_providers delta nu zs) S) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x P W rs v)"
    and ok: "ri_demand_ok G T delta" and pay: "ri_demand_assignment G T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and pairs: "\<forall>i<length zs. \<exists>j<length rs.
      (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
  shows "(\<exists>f. inj_on f {i. i < length zs} \<and>
      (\<forall>i<length zs. f i < length rs \<and>
        (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) (f i)) \<in> ri_red_pre_route r)) \<and>
    (\<exists>A Z. ri_lts k G T S (RIADemand delta) A \<and>
      ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A Z \<and>
      ri_sc G T Z V)"
proof -
  note slot = ri_if9c_selected_boundary_slots[OF red leaf pairs]
  have cv: "ri_record_consumes r zs rs" by (rule slot[THEN conjunct1])
  show ?thesis by (rule conjI, rule slot[THEN conjunct2], rule ri_boundary_record_vsync[OF red leaf ok pay dz sz ne cv])
qed

lemmas ri_if9c_equal_provider_occurrence_regression = ri_equal_output_routes_distinct
lemmas ri_if9c_boundary_binder_matching = ri_boundary_decode_matching

end
