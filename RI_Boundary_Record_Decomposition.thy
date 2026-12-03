theory RI_Boundary_Record_Decomposition
  imports RI_Boundary_Binder_Refresh
begin

text \<open>Consumption refers to the fixed primitive's actual provider
slots and to the computed pre-route of the fixed reduction record.
This definition does not assert that every reduction of a source with
providers consumes them. The V-Sync leaf condition is separate.\<close>
definition ri_record_consumes where
  "ri_record_consumes r zs rs \<longleftrightarrow>
    (\<forall>i<length zs. ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
       \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs})"

lemma ri_record_consumesD:
  assumes h: "ri_record_consumes r zs rs" and i: "i < length zs"
  shows "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
       \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs}"
proof -
  have point: "i < length zs \<longrightarrow> ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
       \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs}"
    by (rule spec[where x=i], fact h[unfolded ri_record_consumes_def])
  show ?thesis by (rule mp, rule point, rule i)
qed

text \<open>The coverage condition may equivalently be supplied as
membership pairs of the actual normalized route. It is not necessary
to reason about the Hilbert-choice presentation of the route function.\<close>
lemma ri_record_consumes_pairs:
  fixes G :: "'d::fs ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) X c (ri_red_pre_route r)"
    and pair: "\<And>i. i < length zs \<Longrightarrow> \<exists>j<length rs.
       (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
  shows "ri_record_consumes r zs rs"
  unfolding ri_record_consumes_def
proof (intro allI impI)
  fix i assume i: "i < length zs"
  have exists_slot: "\<exists>j<length rs. (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
    by (rule pair, rule i)
  from exists_slot obtain j where j: "j < length rs"
    and p: "(ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
    by (elim exE conjE)
  have src: "ri_boundary_slot i \<in> ri_output_positions (RIPPar (ri_demand_providers delta nu zs) S :: 'd ri_proc)"
    by (rule ri_external_slot_member, rule i)
  note bij = ri_sc_route_bij[OF route]
  have at: "(ri_boundary_slot i, ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)) \<in> ri_red_pre_route r"
    by (rule ri_route_at_pair, rule bij, rule src)
  have fun_route: "ri_route_functional (ri_red_pre_route r)" by (rule ri_route_bij_parts(3)[OF bij])
  have eq: "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i) = ri_vsync_slot (ri_red_path r) j"
    by (rule ri_route_functional_at, rule fun_route, rule at, rule p)
  have mem: "j \<in> {j. j < length rs}" using j by (simp only: mem_Collect_eq)
  show "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
       \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs}"
    unfolding eq by (rule imageI, rule mem)
qed

lemma ri_record_consumes_pairD:
  fixes G :: "'d::fs ri_nctx"
  assumes route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) X c (ri_red_pre_route r)"
    and cover: "ri_record_consumes r zs rs" and i: "i < length zs"
  shows "\<exists>j<length rs. (ri_boundary_slot i, ri_vsync_slot (ri_red_path r) j) \<in> ri_red_pre_route r"
proof -
  have im: "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)
      \<in> ri_vsync_slot (ri_red_path r) ` {j. j < length rs}"
    by (rule ri_record_consumesD, rule cover, rule i)
  from im obtain j where j: "j \<in> {j. j < length rs}"
    and eq: "ri_route_at (ri_red_pre_route r) (ri_boundary_slot i) = ri_vsync_slot (ri_red_path r) j"
    by (elim imageE)
  have src: "ri_boundary_slot i \<in> ri_output_positions (RIPPar (ri_demand_providers delta nu zs) S :: 'd ri_proc)"
    by (rule ri_external_slot_member, rule i)
  have at: "(ri_boundary_slot i, ri_route_at (ri_red_pre_route r) (ri_boundary_slot i)) \<in> ri_red_pre_route r"
    by (rule ri_route_at_pair, rule ri_sc_route_bij, rule route, rule src)
  have bound: "j < length rs" by (fact j[unfolded mem_Collect_eq])
  show ?thesis by (rule exI[where x=j], rule conjI, rule bound, fact at[unfolded eq])
qed

text \<open>Boundary decomposition on the actual fixed record. No flattened
SC route, active context, or external/internal matching is an additional
existential input. Local input freshness is discharged by alpha
refresh of the presentation without changing the recorded route or endpoint.\<close>
theorem ri_boundary_record_vsync:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar (ri_demand_providers delta nu zs) S) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x P W rs v)"
    and ok: "ri_demand_ok G T delta" and pay: "ri_demand_assignment G T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and cover: "ri_record_consumes r zs rs"
  shows "\<exists>A Z. ri_lts k G T S (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A Z \<and>
    ri_sc G T Z V"
proof -
  let ?C = "ri_red_path r"
  let ?M = "ri_red_pre_route r"
  have normalized: "\<exists>c d. ri_act_wf G T ?C H U \<and> ri_prim_cert k H U L R (RIBPVSync e D x P W rs v) \<and>
      ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) (ri_act_plug ?C L) c ?M \<and>
      ri_sc_route G T (ri_act_plug ?C R) V d (ri_red_post_route r)"
    by (rule ri_red_cert_normalize_fixed_leaf, rule red, rule leaf)
  from normalized obtain c d where ctx: "ri_act_wf G T ?C H U"
    and prim: "ri_prim_cert k H U L R (RIBPVSync e D x P W rs v)"
    and pre: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S) (ri_act_plug ?C L) c ?M"
    and post: "ri_sc_route G T (ri_act_plug ?C R) V d (ri_red_post_route r)"
    by (elim exE conjE)
  note data = ri_prim_cert_vsync_data[OF prim]
  note src_eq = data[THEN conjunct1]
  note dst_eq = data[THEN conjunct2, THEN conjunct1]
  note tail_data = data[THEN conjunct2, THEN conjunct2]
  note en = tail_data[THEN conjunct1]
  note vp = tail_data[THEN conjunct2, THEN conjunct1]
  note dim = tail_data[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note fr = tail_data[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note recv = tail_data[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have pre': "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
       (ri_act_plug ?C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c ?M"
    by (fact pre[unfolded src_eq])
  have post': "ri_sc G T (ri_act_plug ?C W) V"
    by (rule ri_sc_route_forget, fact post[unfolded dst_eq])
  show ?thesis
  proof (rule ri_boundary_routed_vsync_fresh_free[where C="?C" and H=H and U=U and zs=zs and rs=rs and e=e and v=v
        and D=D and x=x and P=P and R=W and c=c and M="?M"])
    show "ri_act_wf G T ?C H U" by (rule ctx)
    show "ri_demand_ok G T delta" by (rule ok)
    show "ri_demand_assignment G T delta nu" by (rule pay)
    show "distinct zs" by (rule dz)
    show "set zs = dom delta" by (rule sz)
    show "dom delta \<noteq> {}" by (fact ne)
    show "ri_provider_enum k e rs" by (rule en)
    show "ri_payload_resources H U k e v" by (rule vp)
    show "ri_input_dim H e D" by (rule dim)
    show "x \<notin> dom U" by (fact fr)
    show "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P W" by (rule recv)
    show "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
        (ri_act_plug ?C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c ?M" by (rule pre')
    fix i assume i: "i < length zs"
    show "ri_route_at ?M (ri_boundary_slot i) \<in> ri_vsync_slot ?C ` {j. j < length rs}"
      by (rule ri_record_consumesD, rule cover, rule i)
  next
    show "ri_sc G T (ri_act_plug ?C W) V" by (rule post')
  qed
qed

end
