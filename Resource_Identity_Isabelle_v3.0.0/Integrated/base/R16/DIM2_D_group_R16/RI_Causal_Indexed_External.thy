theory RI_Causal_Indexed_External
  imports RI_Causal_Cross_Provider_Packet
    RI_Boundary_Demand_Semantics
    RI_Boundary_Prescribed_Matching
begin

text \<open>The payload at a selected source occurrence need not be syntactically
  the payload in the primitive record: AlgOut may have intervened. Use
  the original pre-route and typed polynomial equality, not label matching.\<close>
lemma ri_cpar_record_cross_payload:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "n < length rs"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and prov: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
  shows "\<exists>w E. ri_public_output_at F j (ri_rho e (rs ! n)) w \<and>
    G (ri_rho e (rs ! n)) = Some (RIValueKind E) \<and> ri_value_eq T E w (v (rs ! n))"
proof -
  let ?a = "ri_rho e (rs ! n)"
  let ?C = "ri_red_path r"
  from ri_cpar_vsync_cross_provider_left[OF red leaf idx recv prov] obtain w where
    out: "ri_public_output_at F j ?a w" by (elim exE)
  from ri_red_cert_normalize_fixed_leaf[OF red leaf] obtain c q where
    prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and pre: "ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c (ri_red_pre_route r)"
    by (elim exE conjE)
  have src: "L = RIPPar (ri_provider_list e v rs) (RIPVIn e x A)"
    by (rule ri_prim_cert_vsync_data[THEN conjunct1], fact prim)
  have sel: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
    using idx by auto
  have raw: "(ri_record_prefix_origin r RITagVOut (ri_boundary_slot n),
    ri_active_address ?C @ ri_boundary_slot n) \<in> ri_red_prefix_pre RITagVOut r"
    by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact sel)
  have value_route: "ri_red_prefix_pre RITagVOut r = ri_red_pre_route r"
    by (rule ri_red_prefix_pre_value_exact, fact red)
  have pair: "(RIBLeft # j,ri_vsync_slot ?C n) \<in> ri_red_pre_route r"
    by (fact raw[unfolded prov value_route, folded ri_vsync_slot_def])
  have source_out: "ri_public_output_at (RIPPar F P) (RIBLeft # j) ?a w"
    by (rule ri_public_output_at.POLeft, fact out)
  from ri_sc_route_public_typed[OF pre pair source_out] obtain w' E where
    target_out: "ri_public_output_at (ri_act_plug ?C L) (ri_vsync_slot ?C n) ?a w'"
    and dec: "G ?a = Some (RIValueKind E)" and eq: "ri_value_eq T E w w'"
    by (elim exE conjE)
  have payload: "w' = v (rs ! n)"
    by (rule ri_vsync_slot_lookup_inner[THEN conjunct2], fact idx, fact target_out[unfolded src])
  show ?thesis by (rule exI[where x=w], rule exI[where x=E], rule conjI, fact out,
    rule conjI, fact dec, fact eq[unfolded payload])
qed

lemma ri_causal_selected_indices:
  assumes sub: "E \<subseteq> ri_resources k e" and inj: "inj_on z (ri_resources k e)"
    and fresh: "z ` ri_resources k e \<inter> insert x (dom U) = {}" and same_vctx: "T = U"
    and typed: "\<And>a. a \<in> E \<Longrightarrow> \<exists>D. G (ri_rho e a) = Some (RIValueKind D) \<and> ri_value_eq T D (w a) (v a)"
    and delta_def: "delta = ri_demand_restrict (ri_canonical_demand k e z) (z ` E)"
    and nu_def: "nu = w \<circ> inv_into (ri_resources k e) z"
    and eta_def: "eta = v \<circ> inv_into (ri_resources k e) z"
  shows "dom delta = z ` E"
    and "ri_demand_ok G T delta"
    and "ri_demand_assignment G T delta nu"
    and "ri_demand_assignment G T delta eta"
    and "dom delta \<inter> insert x (dom U) = {}"
    and "\<And>a. a \<in> E \<Longrightarrow> delta (z a) = Some (ri_rho e a)"
    and "\<And>a. a \<in> E \<Longrightarrow> eta (z a) = v a"
    and "\<And>y a D. delta y = Some a \<Longrightarrow> G a = Some (RIValueKind D) \<Longrightarrow> ri_value_eq T D (nu y) (eta y)"
proof -
  have dom_eq: "dom delta = z ` E" unfolding delta_def ri_demand_restrict_dom ri_canonical_demand_dom using sub by auto
  show "dom delta = z ` E" by (fact dom_eq)
  have fr: "dom delta \<inter> insert x (dom U) = {}" unfolding dom_eq using fresh sub by auto
  show "dom delta \<inter> insert x (dom U) = {}" by (fact fr)
  have point: "\<And>a. a \<in> E \<Longrightarrow> delta (z a) = Some (ri_rho e a)"
  proof -
    fix a assume a: "a \<in> E"
    have mem: "z a \<in> z ` E" by (rule imageI, fact a)
    have res: "a \<in> ri_resources k e" by (rule subsetD, fact sub, fact a)
    show "delta (z a) = Some (ri_rho e a)" unfolding delta_def
      by (rule trans, rule ri_demand_restrict_at, fact mem, rule ri_canonical_demand_at, fact inj, fact res)
  qed
  show "\<And>a. a \<in> E \<Longrightarrow> delta (z a) = Some (ri_rho e a)" by (rule point)
  have ep: "\<And>a. a \<in> E \<Longrightarrow> eta (z a) = v a"
  proof -
    fix a assume mem: "a \<in> E"
    have res: "a \<in> ri_resources k e" by (rule subsetD, fact sub, fact mem)
    have inv: "inv_into (ri_resources k e) z (z a) = a"
      by (rule inv_into_f_f, fact inj, fact res)
    show "eta (z a) = v a" by (simp only: eta_def comp_apply inv)
  qed
  show "\<And>a. a \<in> E \<Longrightarrow> eta (z a) = v a" by (rule ep)
  have np: "\<And>a. a \<in> E \<Longrightarrow> nu (z a) = w a"
  proof -
    fix a assume mem: "a \<in> E"
    have res: "a \<in> ri_resources k e" by (rule subsetD, fact sub, fact mem)
    have inv: "inv_into (ri_resources k e) z (z a) = a"
      by (rule inv_into_f_f, fact inj, fact res)
    show "nu (z a) = w a" by (simp only: nu_def comp_apply inv)
  qed
  have at: "\<And>y a. delta y = Some a \<Longrightarrow> \<exists>D. G a = Some (RIValueKind D) \<and> ri_value_eq T D (nu y) (eta y)"
  proof -
    fix y a assume dy: "delta y = Some a"
    have mem: "y \<in> dom delta" using dy by (simp add: dom_def)
    from mem[unfolded dom_eq] obtain t where t: "t \<in> E" and y: "y = z t" by (elim imageE) auto
    have decl: "delta (z t) = Some (ri_rho e t)" by (rule point, fact t)
    have ae: "a = ri_rho e t" using dy[unfolded y] decl by simp
    from typed[OF t] obtain D where d: "G (ri_rho e t) = Some (RIValueKind D)"
      and eq: "ri_value_eq T D (w t) (v t)" by (elim exE conjE)
    have eq': "ri_value_eq T D (nu y) (eta y)" unfolding y np[OF t] ep[OF t] by (fact eq)
    have da: "G a = Some (RIValueKind D)" by (simp only: ae, fact d)
    show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_eq T D (nu y) (eta y)"
      by (rule exI[where x=D], rule conjI, fact da, fact eq')
  qed
  have fin: "finite (dom delta)" unfolding dom_eq by (rule finite_imageI, rule finite_subset, fact sub, rule ri_resources_finite)
  have fresh_T: "dom delta \<inter> dom T = {}" using fr same_vctx by auto
  have decls: "\<forall>y a. delta y = Some a \<longrightarrow> (\<exists>D. G a = Some (RIValueKind D))"
  proof (intro allI impI)
    fix y a assume dy: "delta y = Some a"
    from at[OF dy] obtain D where d: "G a = Some (RIValueKind D)" by (elim exE conjE)
    show "\<exists>D. G a = Some (RIValueKind D)" by (rule exI[where x=D], fact d)
  qed
  show "ri_demand_ok G T delta" unfolding ri_demand_ok_def
    by (rule conjI, fact fin, rule conjI, fact fresh_T, fact decls)
  show "ri_demand_assignment G T delta nu" unfolding ri_demand_assignment_def
  proof (intro allI impI)
    fix y a assume dy: "delta y = Some a"
    from at[OF dy] obtain D where dec: "G a = Some (RIValueKind D)"
      and eq: "ri_value_eq T D (nu y) (eta y)" by (elim exE conjE)
    have adm: "ri_value_adm T (nu y) D" by (fact eq[unfolded ri_value_eq_def, THEN conjunct1])
    show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (nu y) D"
      by (rule exI[where x=D], rule conjI, fact dec, fact adm)
  qed
  show "ri_demand_assignment G T delta eta" unfolding ri_demand_assignment_def
  proof (intro allI impI)
    fix y a assume dy: "delta y = Some a"
    from at[OF dy] obtain D where dec: "G a = Some (RIValueKind D)"
      and eq: "ri_value_eq T D (nu y) (eta y)" by (elim exE conjE)
    have adm: "ri_value_adm T (eta y) D" by (fact eq[unfolded ri_value_eq_def, THEN conjunct2, THEN conjunct1])
    show "\<exists>D. G a = Some (RIValueKind D) \<and> ri_value_adm T (eta y) D"
      by (rule exI[where x=D], rule conjI, fact dec, fact adm)
  qed
  fix y a D assume dy: "delta y = Some a" and d: "G a = Some (RIValueKind D)"
  from at[OF dy] obtain K where dec: "G a = Some (RIValueKind K)" and eq: "ri_value_eq T K (nu y) (eta y)" by (elim exE conjE)
  have same: "K = D" using dec d by simp
  show "ri_value_eq T D (nu y) (eta y)" by (fact eq[unfolded same])
qed

end
