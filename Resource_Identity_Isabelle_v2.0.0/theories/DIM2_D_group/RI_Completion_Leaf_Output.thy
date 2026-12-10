theory RI_Completion_Leaf_Output
  imports RI_Completion_Selected_Value
    RI_Discharge_Beta_Value_Residual
begin

text \<open>The demand of an isolated leaf receiver has exactly one index.
This is a statement about its actual LTS residual, not about the syntax of
an arbitrarily chosen primitive representative.\<close>
lemma ri_rc_b_leaf_demand_exact:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_lts k G T (RIPVIn (RILeaf a) x P) (RIADemand delta) B"
    and dim: "ri_input_dim G (RILeaf a) D" and xf: "x \<notin> dom T"
    and pw: "ri_proc_wf G (T(x := Some D)) P"
  shows "\<exists>i. dom delta = {i} \<and> delta i = Some a"
proof -
  from ri_isolated_vin_residual[OF edge dim xf pw] obtain A where
    residual: "ri_vin_residual_at k G T (RIPVIn (RILeaf a) x P) delta A"
    by (elim exE conjE)
  from residual obtain f y F C z where
    eq: "RIPVIn (RILeaf a) x P = RIPVIn f y C"
    and inj: "inj_on z (ri_resources k f)"
    and de: "delta = ri_canonical_demand k f z"
    unfolding ri_vin_residual_at_def by (elim exE conjE)
  have fe: "f = RILeaf a" using eq by (simp add: ri_proc.eq_iff)
  have mem: "{[]} \<in> ri_resources k (RILeaf a)" unfolding ri_rc_a_leaf_resources by simp
  have dom_eq: "dom delta = {z {[]}}"
    unfolding de fe ri_canonical_demand_dom ri_rc_a_leaf_resources by simp
  have at: "ri_canonical_demand k (RILeaf a) z (z {[]}) = Some (ri_rho (RILeaf a) {[]})"
    by (rule ri_canonical_demand_at, fact inj[unfolded fe], fact mem)
  have rho: "ri_rho (RILeaf a) {[]} = a" by (rule ri_rc_a_leaf_rho, fact mem)
  have payload_at: "delta (z {[]}) = Some a" unfolding de fe by (fact at[unfolded rho])
  show ?thesis by (rule exI[where x="z {[]}"], rule conjI, fact dom_eq, fact payload_at)
qed

text \<open>In a mixed V-Sync selecting the isolated leaf observer, all
provider slots originate in the body. No slot can originate below the
observer prefix. In particular the external-index list is nonempty.\<close>
lemma ri_rc_b_leaf_external_nonempty:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_red_cert k G T (RIPPar F (RIPVIn (RILeaf a) x P)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e E y C W rs v)"
  shows "ri_causal_external_indices r rs \<noteq> []"
proof -
  from ri_red_cert_normalize_fixed_leaf[OF edge leaf] obtain c q where
    prim: "ri_prim_cert k J U L W0 (RIBPVSync e E y C W rs v)" by (elim exE conjE)
  have en: "ri_provider_enum k e rs" using ri_prim_cert_vsync_data[OF prim] by blast
  have sets: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by blast
  have nz: "rs \<noteq> []" using sets ri_resources_nonempty[where k=k and e=e] by auto
  have pos: "0 < length rs" using nz by simp
  have slot: "(RITagVOut,ri_boundary_slot 0) \<in> set (ri_primitive_slots (RIBPVSync e E y C W rs v))"
    using pos by (auto simp: ri_boundary_enum_set)
  have at: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot 0) \<in>
      ri_prefix_positions RITagVOut (RIPPar F (RIPVIn (RILeaf a) x P))"
    by (rule ri_record_prefix_slot_pair(3)[OF edge leaf slot])
  have sides: "(\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot 0) = RIBLeft # j) \<or>
      (\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot 0) = RIBRight # j)"
    by (rule ri_cpar_slot_side[OF edge leaf slot])
  have left_at: "\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot 0) = RIBLeft # j"
    using sides at by (auto simp: ri_prefix_positions_par ri_path_prefix_def)
  have idx: "0 \<in> set (ri_causal_external_indices r rs)"
    unfolding ri_causal_external_indices_exact using pos left_at by blast
  show ?thesis using idx by auto
qed

text \<open>Single selected output, exact receive graph, and terminal SC.
All witnesses come from one actual mixed certificate. The singleton
condition is derived, rather than imposed on the primitive. The payload
w is the original physical provider payload; v (rs ! j) is the primitive
payload, and their polynomial comparison is retained.\<close>
theorem ri_rc_b_leaf_selected_output:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_red_cert k G T (RIPPar F (RIPVIn (RILeaf a) x P)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e E y C W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and dim: "ri_input_dim G (RILeaf a) D" and xf: "x \<notin> dom T"
    and pw: "ri_proc_wf G (T(x := Some D)) P"
  shows "\<exists>j p w F0 A.
    ri_causal_external_indices r rs = [j] \<and>
    ri_record_prefix_origin r RITagVOut (ri_boundary_slot j) = RIBLeft # p \<and>
    ri_boundary_cut G T F p F0 \<and>
    ri_public_output_at F p a w \<and>
    ri_value_eq T D w (v (rs ! j)) \<and>
    ri_lts k G T F (RIAVOut a w) F0 \<and>
    ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := w)) P A \<and>
    ri_sc G T (RIPPar F0 A) V"
proof -
  let ?js = "ri_causal_external_indices r rs"
  have cross: "?js \<noteq> []" by (rule ri_rc_b_leaf_external_nonempty[OF edge leaf])
  from ri_rc_b_selected_value_packet[OF edge leaf recv cross] obtain z delta zs nu F0 B Y where
    inj: "inj_on z (ri_resources k e)"
    and de: "delta = ri_demand_restrict (ri_canonical_demand k e z) (z ` set (map ((!) rs) ?js))"
    and ze: "zs = map z (map ((!) rs) ?js)"
    and pay: "ri_demand_assignment G T delta nu"
    and dz: "distinct zs" and sz: "set zs = dom delta"
    and cut: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r ?js)) F0"
    and payload: "\<forall>n\<in>set ?js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n))) (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))"
    and input: "ri_lts k G T (RIPVIn (RILeaf a) x P) (RIADemand delta) B"
    and graph: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) B Y"
    and post_sc: "ri_sc G T (RIPPar F0 Y) V" by (elim exE conjE)
  from ri_rc_b_leaf_demand_exact[OF input dim xf pw] obtain q where
    dom_eq: "dom delta = {q}" and at: "delta q = Some a" by (elim exE conjE)
  have len_zs: "length zs = 1" using distinct_card[OF dz] sz dom_eq by simp
  have len_js: "length ?js = 1" using len_zs unfolding ze by simp
  obtain j where one: "?js = [j]" using len_js by (cases "?js") auto
  have jm: "j \<in> set ?js" unfolding one by simp
  have jlt: "j < length rs" by (rule ri_causal_external_indices_valid(2)[THEN bspec, OF jm])
  from ri_red_cert_normalize_fixed_leaf[OF edge leaf] obtain c route where
    prim: "ri_prim_cert k J U L W0 (RIBPVSync e E y C W rs v)" by (elim exE conjE)
  have en: "ri_provider_enum k e rs" using ri_prim_cert_vsync_data[OF prim] by blast
  have sets: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by blast
  have rm: "rs ! j \<in> ri_resources k e" by (fact nth_mem[OF jlt, unfolded sets])
  have qeq: "z (rs ! j) = q" using sz[unfolded ze one dom_eq] by simp
  have selected_at: "delta (z (rs ! j)) = Some (ri_rho e (rs ! j))"
    unfolding de one by (simp add: ri_demand_restrict_at ri_canonical_demand_at[OF inj rm])
  have subject: "ri_rho e (rs ! j) = a" using selected_at at unfolding qeq by simp
  from ri_causal_external_indices_valid(3)[THEN bspec, OF jm] obtain p where
    origin: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot j) = RIBLeft # p" by (elim exE)
  have paths: "ri_cpar_left_paths (ri_cpar_vsync_sources r ?js) = [p]"
    unfolding one ri_cpar_left_paths_def ri_cpar_vsync_sources_def ri_cpar_vsync_slots_def
    using origin[unfolded ri_record_provider_origin_exact[OF edge]] by simp
  from ri_boundary_cuts_cons_inv[OF cut[unfolded paths]] obtain F1 where
    first: "ri_boundary_cut G T F p F1" and tail: "ri_boundary_cuts G T F1 [] F0" by (elim exE conjE)
  have ce: "F1 = F0" by (rule ri_boundary_cuts_nil_inv[OF tail])
  have exact_cut: "ri_boundary_cut G T F p F0" by (fact first[unfolded ce])
  let ?w = "nu (z (rs ! j))"
  from payload[THEN bspec, OF jm] obtain K where
    look0: "ri_public_output_at F (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot j)))
      (ri_rho e (rs ! j)) ?w"
    and decl: "G (ri_rho e (rs ! j)) = Some (RIValueKind K)"
    and comparison: "ri_value_eq T K ?w (v (rs ! j))" by (elim conjE exE)
  have look: "ri_public_output_at F p a ?w" using look0 unfolding origin subject by simp
  have ga: "G a = Some (RIValueKind D)" using dim by (cases rule: ri_input_dim.cases) auto
  have ke: "K = D" using decl[unfolded subject] ga by simp
  have ve: "ri_value_eq T D ?w (v (rs ! j))" by (fact comparison[unfolded ke])
  have adm: "ri_value_adm T ?w D" by (fact ve[unfolded ri_value_eq_def, THEN conjunct1])
  have same: "ri_value_eq T D ?w ?w" by (rule ri_value_eq_self, fact adm)
  have visible: "ri_lts k G T F (RIAVOut a ?w) F0"
    by (rule ri_causal_value_cut_output[OF exact_cut look ga same])
  have ft: "finite (dom T)" using ri_proc_wf_finite[OF pw, THEN conjunct2] by (simp add: ri_scope_dom_update)
  from ri_proc_value_receive[OF pw ft xf adm] obtain A where
    receive: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ?w)) P A" by (elim exE conjE)
  have vals: "\<forall>j\<in>dom delta. nu j = ?w" unfolding dom_eq qeq by simp
  have ya: "ri_sc G T Y A"
    by (rule ri_rc_a_leaf_receive_exact[OF dim xf adm receive input pay vals graph])
  have fw: "ri_proc_wf G T F0" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_source, fact post_sc)
  have terminal_sc: "ri_sc G T (RIPPar F0 A) V"
    by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact fw, rule ri_sc.SCSym, fact ya, fact post_sc)
  show ?thesis
    by (rule exI[where x=j], rule exI[where x=p], rule exI[where x="?w"], rule exI[where x=F0], rule exI[where x=A],
        rule conjI, fact one, rule conjI, fact origin, rule conjI, fact exact_cut, rule conjI, fact look,
        rule conjI, fact ve, rule conjI, fact visible, rule conjI, fact receive, fact terminal_sc)
qed

end
