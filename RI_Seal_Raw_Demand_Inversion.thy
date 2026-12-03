theory RI_Seal_Raw_Demand_Inversion
  imports RI_Owner_Demand_Restriction
begin

lemma ri_owner_demand_fill:
  fixes G :: "'d::fs ri_nctx"
  assumes old: "ri_lts k G T P (RIADemand d) A"
    and tr: "ri_owner_demand_transport k G T P d A"
    and dist: "distinct js" and ne: "set js \<noteq> {}" and proper: "set js \<subset> dom d"
    and pay: "ri_demand_assignment G T (ri_demand_restrict d (set js)) u"
    and sc_at: "ri_sc G T Q (RIPPar (ri_demand_providers (ri_demand_restrict d (set js)) u js) Q')"
    and graph: "ri_proc_subst G (ri_demand_target G T d) G
      (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) id (ri_demand_subst (set js) u) A R"
    and form: "ri_lts_ok G T (RIPPar P Q) (RIADemand (ri_demand_restrict d (dom d - set js))) (RIPPar R Q')"
  shows "ri_owner_demand_transport k G T (RIPPar P Q) (ri_demand_restrict d (dom d - set js)) (RIPPar R Q')"
proof (rule ri_owner_demand_transportI)
  fix n K C assume ext_at: "ri_owner_extract G T n K (RIPPar P Q) C"
  from ri_owner_extract_par_inv[OF ext_at] show "\<exists>B. ri_lts k (G(n := Some K)) T C (RIADemand (ri_demand_restrict d (dom d - set js))) B \<and>
    ri_sc G (ri_demand_target G T (ri_demand_restrict d (dom d - set js))) (RIPPar R Q') (RIPNew n K B)"
  proof (rule disjE)
    assume ex_at: "\<exists>D. C = RIPPar D Q \<and> ri_owner_extract G T n K P D"
    from ex_at obtain D where eq_at: "C = RIPPar D Q" and ed: "ri_owner_extract G T n K P D" by (elim exE conjE)
    from ri_owner_demand_transport_at[OF tr ed] obtain E where child: "ri_lts k (G(n := Some K)) T D (RIADemand d) E"
      and child_post: "ri_sc G (ri_demand_target G T d) A (RIPNew n K E)" by (elim exE conjE)
    show ?thesis unfolding eq_at
      by (rule ri_owner_fill_input_transport, fact old, fact ed, fact child, fact child_post,
          fact dist, fact ne, fact proper, fact pay, fact sc_at, fact graph, fact form)
  next
    assume ex_at: "\<exists>D. C = RIPPar P D \<and> ri_owner_extract G T n K Q D"
    from ex_at obtain D where eq_at: "C = RIPPar P D" and ed: "ri_owner_extract G T n K Q D" by (elim exE conjE)
    show ?thesis unfolding eq_at
      by (rule ri_owner_fill_provider_transport, fact old, fact ed, fact dist, fact ne, fact proper,
          fact pay, fact sc_at, fact graph, fact form)
  qed
qed

lemma ri_owner_demand_vin_empty:
  "ri_owner_demand_transport k G T (RIPVIn e x P) d Q"
proof (rule ri_owner_demand_transportI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPVIn e x P) A"
  from ri_owner_extract_vin_impossible ext_at
  show "\<exists>B. ri_lts k (G(n := Some K)) T A (RIADemand d) B \<and>
    ri_sc G (ri_demand_target G T d) Q (RIPNew n K B)" by (rule notE)
qed

lemma ri_owner_demand_transport_aux:
  assumes st: "ri_lts k G T P l Q" and eq_at: "l = RIADemand d"
  shows "ri_owner_demand_transport k G T P d Q"
  using st eq_at
proof (induction arbitrary: d rule: ri_lts.induct)
  case LNIn then show ?case by simp
next
  case LVIn
  show ?case by (rule ri_owner_demand_vin_empty)
next
  case LVOut then show ?case by simp
next
  case LNOut then show ?case by simp
next
  case LPar
  show ?case by (rule ri_owner_demand_par, fact LPar.hyps(1)[unfolded LPar.prems],
      rule LPar.IH, fact LPar.prems, fact LPar.hyps(2))
next
  case LRes
  show ?case by (rule ri_owner_demand_new, fact LRes.hyps(3), fact LRes.hyps(1), fact LRes.hyps(2),
      fact LRes.hyps(4)[unfolded LRes.prems], rule LRes.IH, fact LRes.prems,
      fact LRes.hyps(5)[unfolded LRes.prems], fact LRes.hyps(6)[unfolded LRes.prems])
next
  case LOpen then show ?case by simp
next
  case LCong
  show ?case by (rule ri_owner_demand_cong, fact LCong.hyps(1), fact LCong.hyps(2)[unfolded LCong.prems],
      rule LCong.IH, fact LCong.prems,
      fact LCong.hyps(3)[unfolded LCong.prems ri_action_nctx.simps ri_action_vctx.simps])
next
  case LTau then show ?case by simp
next
  case LVFill
  note child = ri_owner_demand_fill[OF LVFill.hyps(1) LVFill.IH[OF refl] LVFill.hyps(2,3,4,5,6,7,8)]
  note deq = LVFill.prems[unfolded ri_action.inject]
  show ?case by (fact child[unfolded deq])
qed

lemma ri_owner_demand_transport_all:
  assumes st: "ri_lts k G T P (RIADemand d) Q"
  shows "ri_owner_demand_transport k G T P d Q"
  by (rule ri_owner_demand_transport_aux, fact st, rule refl)

lemma ri_seal_raw_demand_inversion:
  assumes nf: "n \<notin> dom G" and outer_at: "ri_lts k G T (RIPNew n K P) (RIADemand d) Q"
  shows "\<exists>S. ri_lts k (G(n := Some K)) T P (RIADemand d) S \<and>
    ri_sc G (ri_demand_target G T d) Q (RIPNew n K S)"
proof -
  have body_at: "ri_proc_wf (G(n := Some K)) T P"
    by (rule ri_boundary_wf_new_body, rule ri_lts_source, fact outer_at, fact nf)
  have ext_at: "ri_owner_extract G T n K (RIPNew n K P) P"
    by (rule ri_owner_extract.OEHere, fact nf, fact body_at)
  show ?thesis by (rule ri_owner_demand_transport_at, rule ri_owner_demand_transport_all, fact outer_at, fact ext_at)
qed

end
