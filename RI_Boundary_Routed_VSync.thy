theory RI_Boundary_Routed_VSync
  imports RI_Boundary_Slot_Matching
begin

text \<open>Boundary decomposition for a fixed routed exposure of a V-Sync.
The displayed providers must all be consumed by that exposure, as
witnessed by the actual pre-SC route.  The provider enumeration and
receive graph of the leaf are never changed.  The only additional
presentation condition is freshness of the chosen local input binder.
This is not yet a derivation-indexed normalization theorem for arbitrary
nested RedCong/Act proofs.\<close>
theorem ri_boundary_routed_vsync:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U"
    and ok: "ri_demand_ok G T delta" and pay: "ri_demand_assignment G T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta" and ne: "dom delta \<noteq> {}"
    and en: "ri_provider_enum k e rs" and vp: "ri_payload_resources H U k e v"
    and dim: "ri_input_dim H e D" and x: "x \<notin> dom U"
    and recv: "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R"
    and fresh: "dom delta \<inter> insert x (dom U) = {}"
    and route: "ri_sc_route G T (RIPPar (ri_demand_providers delta nu zs) S)
      (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) c M"
    and cover: "\<And>i. i < length zs \<Longrightarrow>
      ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}"
    and post: "ri_sc G T (ri_act_plug C R) V"
  shows "\<exists>A W. ri_lts k G T S (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A W \<and>
    ri_sc G T W V"
proof -
  have transfer: "\<exists>f. inj_on f {i. i < length zs} \<and>
    (\<forall>i<length zs. f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M \<and>
      the (delta (zs ! i)) = ri_rho e (rs ! f i) \<and>
      (\<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i))))"
  proof (rule ri_boundary_slot_typed_transfer[OF route])
    fix i assume i: "i < length zs"
    show "ri_route_at M (ri_boundary_slot i) \<in> ri_vsync_slot C ` {j. j < length rs}" by (rule cover[OF i])
  qed
  from transfer obtain f where fi: "inj_on f {i. i < length zs}" and point: "\<forall>i<length zs.
    f i < length rs \<and> (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M \<and>
    the (delta (zs ! i)) = ri_rho e (rs ! f i) \<and>
    (\<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i)))"
    by (elim exE conjE)
  let ?js = "map f [0..<length zs]"
  let ?E = "set (map ((!) rs) ?js)"
  let ?is = "filter (\<lambda>r. r \<notin> ?E) rs"
  let ?ps = "map (\<lambda>i. (ri_boundary_slot i, ri_vsync_slot C (f i))) [0..<length zs]"
  have bound: "\<forall>i<length zs. f i < length rs" using point by auto
  have pairs: "\<forall>i<length zs. (ri_boundary_slot i, ri_vsync_slot C (f i)) \<in> M" using point by auto
  have subjects: "\<forall>i<length zs. the (delta (zs ! i)) = ri_rho e (rs ! f i)" using point by auto
  have sem: "\<forall>i<length zs. \<exists>D. G (the (delta (zs ! i))) = Some (RIValueKind D) \<and> ri_value_eq T D (nu (zs ! i)) (v (rs ! f i))" using point by auto
  have dr: "distinct rs" and sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by auto
  have decoded: "\<exists>b u. inj_on b ?E \<and> b ` ?E = dom delta \<and>
    (\<forall>r\<in>?E. delta (b r) = Some (ri_rho e r) \<and> u (b r) = v r) \<and>
    (\<forall>z a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)) \<and>
    ri_demand_assignment G T delta u \<and> distinct (map ((!) rs) ?js) \<and> (\<forall>j\<in>set ?js. j < length rs)"
    by (rule ri_boundary_decode_matching[OF dz sz dr fi bound subjects sem refl refl])
  from decoded obtain b u where bi: "inj_on b ?E" and im: "b ` ?E = dom delta"
    and sel: "\<forall>r\<in>?E. delta (b r) = Some (ri_rho e r) \<and> u (b r) = v r"
    and match_semantics: "\<forall>z a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
    and assn: "ri_demand_assignment G T delta u" and dj: "distinct (map ((!) rs) ?js)"
    and idx: "\<forall>j\<in>set ?js. j < length rs" by (elim exE conjE)
  have subE: "?E \<subseteq> ri_resources k e"
  proof (rule subsetI)
    fix r assume r: "r \<in> ?E"
    have image_E: "?E = ((!) rs) ` set ?js" by (rule set_map)
    have im_r: "r \<in> ((!) rs) ` set ?js" by (fact r[unfolded image_E])
    obtain j where j: "j \<in> set ?js" and rj: "r = rs ! j" using im_r by (elim imageE) auto
    have j': "j < length rs" by (rule bspec[OF idx j])
    show "r \<in> ri_resources k e" unfolding rj sr[symmetric] by (rule nth_mem[OF j'])
  qed
  have E_ne: "?E \<noteq> {}"
  proof (rule notI)
    assume empty: "?E = {}"
    have empty_image: "b ` ?E = {}" unfolding empty by (rule image_empty)
    have empty_dom: "dom delta = {}" by (rule trans[OF im[symmetric] empty_image])
    show False using ne empty_dom by contradiction
  qed
  have setI: "set ?is = ri_resources k e - ?E" using sr by auto
  have ei: "ri_resources k e - set ?is = ?E" unfolding setI using subE by auto
  have incl: "set ?is \<subseteq> ri_resources k e"
    unfolding setI by (rule Diff_subset)
  have neq: "set ?is \<noteq> ri_resources k e"
  proof (rule notI)
    assume equal: "set ?is = ri_resources k e"
    have self_diff: "ri_resources k e - ri_resources k e = {}"
      by simp
    have empty_diff: "ri_resources k e - set ?is = {}"
      unfolding equal by (fact self_diff)
    have empty_E: "?E = {}"
      by (rule trans[OF ei[symmetric] empty_diff])
    show False using E_ne empty_E by contradiction
  qed
  have proper: "set ?is \<subset> ri_resources k e"
    by (rule psubsetI, rule incl, rule neq)
  have di: "distinct ?is" using dr by simp
  note fin = ri_act_outer_finite[OF ctx]
  note src = ri_sc_source[OF ri_sc_route_forget[OF route]]
  have ws: "ri_proc_wf G T S" by (rule ri_completion_wf_par_components[OF src, THEN conjunct2])
  have leaf: "ri_prim k H U (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)) R"
    by (rule ri_prim.VSync[OF en vp dim x recv])
  have vin: "ri_proc_wf H U (RIPVIn e x P)"
    by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_prim_typed[OF leaf, THEN conjunct1])
  obtain L where l: "ri_boundary_cuts G T (RIPPar (ri_demand_providers delta nu zs) S)
      (map ri_boundary_slot [0..<length zs]) L" and ls: "ri_sc G T L S"
    using ri_boundary_external_cuts[OF fin[THEN conjunct1] fin[THEN conjunct2] pay dz sz ws] by (elim exE conjE)
  obtain B where r: "ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (map (ri_vsync_slot C) ?js) B" and bs: "ri_sc G T B (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v ?is)))"
    using ri_boundary_leaf_cuts[OF ctx en vp vin idx dj] by (elim exE conjE)
  have fst_eq: "map fst ?ps = map ri_boundary_slot [0..<length zs]" by (simp add: map_map comp_def)
  have snd_eq: "map snd ?ps = map (ri_vsync_slot C) ?js" by (simp add: map_map comp_def)
  have l': "ri_boundary_cuts G T (RIPPar (ri_demand_providers delta nu zs) S) (map fst ?ps) L"
    unfolding fst_eq by (rule l)
  have r': "ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P))) (map snd ?ps) B"
    unfolding snd_eq by (rule r)
  note ps = ri_boundary_slot_pairs[OF pairs]
  have res: "ri_sc G T L B" by (rule ri_sc_cuts_residual[OF route ps(1) ps(2) l' r'])
  have pre: "ri_sc G T S (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v ?is)))"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym[OF ls], rule ri_sc.SCTrans[OF res bs])
  have wi: "ri_proc_wf H U (ri_provider_list e v ?is)"
  proof (rule ri_provider_list_wf[OF ri_act_hole_finite[OF ctx, THEN conjunct1] ri_act_hole_finite[OF ctx, THEN conjunct2] vp])
    show "set ?is \<subseteq> ri_resources k e" unfolding setI by auto
  qed
  have local_sc: "ri_sc H U (ri_provider_list e v ?is) (RIPPar (ri_provider_list e v ?is) RIPZero)"
    by (rule ri_sc.SCSym, rule ri_sc_par_unit[OF wi])
  have wr: "ri_proc_wf H U R" by (rule ri_proc_subst_target[OF recv])
  have post': "ri_sc G T (ri_act_plug C (RIPPar R RIPZero)) V"
    by (rule ri_sc.SCTrans, rule ri_act_plug_sc[OF ctx ri_sc_par_unit[OF wr]], rule post)
  have exact: "\<exists>A W. ri_lts k G T S (RIADemand delta) A \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) u) A W \<and> ri_sc G T W V"
  proof (rule ri_boundary_exposed_path[where b=b and rs=rs and v=v and e=e and x=x and P=P and R=R and Q="ri_provider_list e v ?is" and Q'="RIPZero"])
    show "ri_act_wf G T C H U" by (rule ctx)
    show "ri_demand_ok G T delta" by (rule ok)
    show "ri_demand_assignment G T delta u" by (rule assn)
    show "ri_provider_enum k e rs" by (rule en)
    show "ri_payload_resources H U k e v" by (rule vp)
    show "ri_input_dim H e D" by (rule dim)
    show "x \<notin> dom U" by (rule x)
    show "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) P R" by (rule recv)
    show "distinct ?is" by (rule di)
    show "set ?is \<subset> ri_resources k e" by (rule proper)
    show "ri_sc H U (ri_provider_list e v ?is) (RIPPar (ri_provider_list e v ?is) RIPZero)" by (rule local_sc)
    show "inj_on b (ri_resources k e - set ?is)" unfolding ei by (rule bi)
    show "b ` (ri_resources k e - set ?is) = dom delta" unfolding ei by (rule im)
    fix r assume r: "r \<in> ri_resources k e - set ?is"
    have r': "r \<in> ?E" by (fact r[unfolded ei])
    show "delta (b r) = Some (ri_rho e r)" by (rule bspec[OF sel r', THEN conjunct1])
  next
    fix r assume r: "r \<in> ri_resources k e - set ?is"
    have r': "r \<in> ?E" by (fact r[unfolded ei])
    show "u (b r) = v r" by (rule bspec[OF sel r', THEN conjunct2])
  next
    show "dom delta \<inter> insert x (dom U) = {}" by (rule fresh)
    show "ri_sc G T S (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v ?is)))" by (rule pre)
    show "ri_sc G T (ri_act_plug C (RIPPar R RIPZero)) V" by (rule post')
  qed
  from exact obtain A W where step: "ri_lts k G T S (RIADemand delta) A"
    and graph: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) u) A W" and endsc: "ri_sc G T W V"
    by (elim exE conjE)
  have repl: "\<exists>Z. ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A Z \<and> ri_sc G T Z W"
  proof (rule ri_boundary_demand_replace[OF ok pay graph])
    fix z a D assume at: "delta z = Some a" and dec: "G a = Some (RIValueKind D)"
    have sem_z: "\<forall>a D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
      by (rule spec[where x=z], fact match_semantics)
    have sem_a: "\<forall>D. delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
      by (rule spec[where x=a], rule sem_z)
    have sem_D: "delta z = Some a \<longrightarrow> G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
      by (rule spec[where x=D], rule sem_a)
    have sem_dec: "G a = Some (RIValueKind D) \<longrightarrow> ri_value_eq T D (nu z) (u z)"
      by (rule mp, rule sem_D, rule at)
    show "ri_value_eq T D (nu z) (u z)"
      by (rule mp, rule sem_dec, rule dec)
  qed
  from repl obtain Z where z: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) A Z"
    and zw: "ri_sc G T Z W" by (elim exE conjE)
  show ?thesis by (rule exI[where x=A], rule exI[where x=Z], rule conjI, rule step, rule conjI, rule z, rule ri_sc.SCTrans[OF zw endsc])
qed

end
