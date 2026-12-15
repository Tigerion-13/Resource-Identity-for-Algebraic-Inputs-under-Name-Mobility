theory RI_Causal_All_Cut
  imports RI_Causal_Indexed_External
    RI_Causal_Routed_Partition
begin

section \<open>Causal Indexed Residual\<close>

(* Source theory: RI_Causal_Indexed_Residual (v1.1.0). Original body follows. *)

text \<open>Prescribe the actual left-hand provider indices, not a list
  chosen by equality of subjects. No coverage or publicity premise is
  needed. This is a residual demand of F0 | P, not yet a demand of P
  alone: the causal localization theorem still has to be proved.\<close>
lemma ri_causal_left_only_paths:
  assumes at: "\<forall>n\<in>set js. \<exists>j. f n = RIBLeft # j"
  shows "ri_cpar_right_paths (map f js) = []"
    and "ri_cpar_left_paths (map f js) = map (tl \<circ> f) js"
proof -
  show "ri_cpar_right_paths (map f js) = []"
    using at unfolding ri_cpar_right_paths_def
    by (induction js) auto
  show "ri_cpar_left_paths (map f js) = map (tl \<circ> f) js"
    using at unfolding ri_cpar_left_paths_def
    by (induction js) (auto simp: comp_def)
qed

lemma ri_causal_test_map:
  "(ri_test_list h (map f xs) :: 'd::fs ri_proc) = ri_test_list (h \<circ> f) xs"
  by (induction xs) (simp_all only: list.map ri_test_list.simps comp_apply)

lemma ri_causal_test_agree:
  assumes eq: "\<And>n. n \<in> set xs \<Longrightarrow> f n = g n"
  shows "(ri_test_list f xs :: 'd::fs ri_proc) = ri_test_list g xs"
  using eq by (induction xs) (auto simp: ri_test_list.simps)

lemma ri_causal_record_fresh_coordinates:
  assumes red: "ri_red_cert k G T X V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
  shows "\<exists>z. inj_on z (ri_resources k e) \<and> z ` ri_resources k e \<inter> insert x (dom U) = {}"
proof -
  from ri_red_cert_normalize_fixed_leaf[OF red leaf] obtain c q where
    ctx: "ri_act_wf G T (ri_red_path r) H U" by (elim exE conjE)
  show ?thesis by (rule ri_canonical_demand_fresh_exists, rule ri_act_hole_finite[THEN conjunct2], fact ctx)
qed

definition ri_causal_external_indices where
  "ri_causal_external_indices r rs = filter
    (\<lambda>n. \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j)
    [0..<length rs]"

lemma ri_causal_external_indices_exact:
  "n \<in> set (ri_causal_external_indices r rs) \<longleftrightarrow>
    n < length rs \<and> (\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j)"
  unfolding ri_causal_external_indices_def by simp

lemma ri_causal_external_indices_valid:
  "distinct (ri_causal_external_indices r rs)"
  "\<forall>n\<in>set (ri_causal_external_indices r rs). n < length rs"
  "\<forall>n\<in>set (ri_causal_external_indices r rs). \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
  unfolding ri_causal_external_indices_def by auto

text \<open>The two assignments are deliberately distinct. eta is the
  primitive payload assignment; nu is the actual source assignment.
  They agree semantically, not necessarily syntactically. Keep the
  original terminal endpoint and the selected receiver route.\<close>
theorem ri_cpar_record_vsync_indexed_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
    and E :: "ri_role set set"
    and delta :: ri_demand
    and zs :: "ri_vvar list"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>n\<in>set js. n < length rs" and dis: "distinct js" and nonempty: "js \<noteq> []"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and left: "\<forall>n\<in>set js. \<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
    and inj: "inj_on z (ri_resources k e)" and fresh: "z ` ri_resources k e \<inter> insert x (dom U) = {}"
  defines "E \<equiv> set (map ((!) rs) js)"
    and "delta \<equiv> ri_demand_restrict (ri_canonical_demand k e z) (z ` set (map ((!) rs) js))"
    and "zs \<equiv> map z (map ((!) rs) js)"
  shows "\<exists>nu F0 B Y0 Y1 Z d b N q.
    ri_demand_ok G T delta \<and> ri_demand_assignment G T delta nu \<and>
    distinct zs \<and> set zs = dom delta \<and> dom delta \<noteq> {} \<and>
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_sc G T F (RIPPar (ri_demand_providers delta nu zs) F0) \<and>
    (\<forall>n\<in>set js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_sc_route G T (RIPPar F0 P) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) \<and>
    ri_sc_route G T Z (ri_act_plug (ri_red_path r) (RIPPar (RIPVIn e x A)
      (ri_provider_list e v (filter (\<lambda>a. a \<notin> E) rs)))) b N \<and>
    (ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address (ri_red_path r) @ [RIBLeft])
      \<in> ri_prefix_route RITagVIn (RIBCTrans d b) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_lts k G T (RIPPar F0 P) (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) (v \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) nu) B Y1 \<and>
    ri_sc G T Y1 Y0 \<and> ri_sc G T Y0 V"
proof -
  let ?C = "ri_red_path r"
  let ?origin = "\<lambda>n. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)"
  let ?is = "filter (\<lambda>a. a \<notin> E) rs"
  let ?Q = "ri_provider_list e v ?is :: 'd ri_proc"
  let ?eta = "v \<circ> inv_into (ri_resources k e) z"
  from ri_cpar_record_vsync_routed_partition[OF red leaf idx dis] obtain F0 P0 Z d b N q Packet b0 N0 where
    cutF: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0"
    and cutP: "ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0"
    and route0: "ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js))"
    and route1: "ri_sc_route G T Z (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?Q)) b N"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and ctx: "ri_act_wf G T ?C H U"
    and prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and rp: "(ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address ?C @ [RIBLeft]) \<in> ri_prefix_route RITagVIn (RIBCTrans d b)"
    unfolding E_def by (elim exE conjE)
  note pdata = ri_prim_cert_vsync_data[OF prim]
  note en = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note pay = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note dim = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note receiver_fresh = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note graph = pdata[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have dr: "distinct rs" and sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by auto
  have sub: "E \<subseteq> ri_resources k e" unfolding E_def using idx sr by (auto intro: nth_mem)
  have nth_inj: "inj_on ((!) rs) (set js)"
    by (rule inj_on_subset, rule ri_boundary_nth_inj, fact dr, use idx in auto)
  have z_inj: "inj_on z E" by (rule inj_on_subset, fact inj, fact sub)
  have drs: "distinct (map ((!) rs) js)" using dis nth_inj by (simp add: distinct_map)
  have iz: "inj_on z (set (map ((!) rs) js))" by (fact z_inj[unfolded E_def])
  have dz: "distinct zs"
    by (unfold zs_def, subst distinct_map, rule conjI, fact drs, fact iz)
  have E_ne: "E \<noteq> {}" unfolding E_def using nonempty by simp
  have origin_eq: "ri_cpar_vsync_sources r js = map ?origin js"
    unfolding ri_cpar_vsync_sources_def ri_cpar_vsync_slots_def
    by (simp add: map_map comp_def ri_record_provider_origin_exact[OF red])
  have no_right: "ri_cpar_right_paths (ri_cpar_vsync_sources r js) = []"
    unfolding origin_eq by (rule ri_causal_left_only_paths(1), fact left)
  have left_paths: "ri_cpar_left_paths (ri_cpar_vsync_sources r js) = map (tl \<circ> ?origin) js"
    unfolding origin_eq by (rule ri_causal_left_only_paths(2), fact left)
  have pp: "P = P0" by (rule ri_boundary_cuts_nil_inv, fact cutP[unfolded no_right])
  have route: "ri_sc_route G T (RIPPar F0 P) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js))"
    by (fact route0[folded pp])
  have point: "\<And>n. n \<in> set js \<Longrightarrow> \<exists>w K. ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) w \<and>
    G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K w (v (rs ! n))"
  proof -
    fix n assume n: "n \<in> set js"
    have lt: "n < length rs" by (rule bspec, fact idx, fact n)
    from bspec[OF left n] obtain j where at: "?origin n = RIBLeft # j" by (elim exE)
    have pos: "tl (?origin n) = j" unfolding at by simp
    show "\<exists>w K. ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) w \<and>
      G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K w (v (rs ! n))"
      unfolding pos by (rule ri_cpar_record_cross_payload, fact red, fact leaf, fact lt, fact recv, fact at)
  qed
  let ?n = "inv_into (set js) ((!) rs)"
  let ?good = "\<lambda>a w. ri_public_output_at F (tl (?origin (?n a))) (ri_rho e a) w \<and>
    (\<exists>K. G (ri_rho e a) = Some (RIValueKind K) \<and> ri_value_eq T K w (v a))"
  let ?w = "\<lambda>a. SOME w. ?good a w"
  let ?nu = "?w \<circ> inv_into (ri_resources k e) z"
  have witness: "\<And>n. n \<in> set js \<Longrightarrow> ?good (rs ! n) (?w (rs ! n))"
  proof -
    fix n assume n: "n \<in> set js"
    have eq: "?n (rs ! n) = n" by (rule inv_into_f_f, fact nth_inj, fact n)
    from point[OF n] obtain w K where a: "ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) w"
      and d: "G (ri_rho e (rs ! n)) = Some (RIValueKind K)" and vq: "ri_value_eq T K w (v (rs ! n))" by (elim exE conjE)
    have ex: "\<exists>w. ?good (rs ! n) w" unfolding eq
      by (rule exI[where x=w], rule conjI, fact a, rule exI[where x=K], rule conjI, fact d, fact vq)
    show "?good (rs ! n) (?w (rs ! n))" by (rule someI_ex, fact ex)
  qed
  have typed: "\<And>a. a \<in> E \<Longrightarrow> \<exists>K. G (ri_rho e a) = Some (RIValueKind K) \<and> ri_value_eq T K (?w a) (v a)"
  proof -
    fix a assume a: "a \<in> E"
    from a obtain n where n: "n \<in> set js" and aeq: "a = rs ! n" unfolding E_def by auto
    show "\<exists>K. G (ri_rho e a) = Some (RIValueKind K) \<and> ri_value_eq T K (?w a) (v a)"
      unfolding aeq by (rule witness[OF n, THEN conjunct2])
  qed
  have TU: "T = U" by (rule ri_act_same_values, fact ctx)
  have delta_eq: "delta = ri_demand_restrict (ri_canonical_demand k e z) (z ` E)"
    unfolding delta_def E_def by (rule refl)
  note selected_rule = ri_causal_selected_indices[where E=E and z=z and k=k and e=e and x=x and U=U and T=T and G=G and w="?w" and v=v and delta=delta and nu="?nu" and eta="?eta"]
  (* Discharge the meta-quantified typing premise as a proof goal.
     Do not compose it with OF: that can leave a membership identity premise. *)
  have dom_eq: "dom delta = z ` E"
    by (rule selected_rule(1), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have ok: "ri_demand_ok G T delta"
    by (rule selected_rule(2), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have assignment: "ri_demand_assignment G T delta ?nu"
    by (rule selected_rule(3), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have assignment0: "ri_demand_assignment G T delta ?eta"
    by (rule selected_rule(4), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have dfresh: "dom delta \<inter> insert x (dom U) = {}"
    by (rule selected_rule(5), fact sub, fact inj, fact fresh, fact TU,
      (rule typed; assumption), fact delta_eq, rule refl, rule refl)
  have delta_at: "\<And>a. a \<in> E \<Longrightarrow> delta (z a) = Some (ri_rho e a)"
  proof -
    fix a assume mem: "a \<in> E"
    show "delta (z a) = Some (ri_rho e a)"
      by (rule selected_rule(6), fact sub, fact inj, fact fresh, fact TU,
        (rule typed; assumption), fact delta_eq, rule refl, rule refl, fact mem)
  qed
  have eta_at: "\<And>a. a \<in> E \<Longrightarrow> ?eta (z a) = v a"
  proof -
    fix a assume mem: "a \<in> E"
    show "?eta (z a) = v a"
      by (rule selected_rule(7), fact sub, fact inj, fact fresh, fact TU,
        (rule typed; assumption), fact delta_eq, rule refl, rule refl, fact mem)
  qed
  have assignment_eq: "\<And>y a K. delta y = Some a \<Longrightarrow>
    G a = Some (RIValueKind K) \<Longrightarrow> ri_value_eq T K (?nu y) (?eta y)"
  proof -
    fix y a K assume dy: "delta y = Some a" and dec: "G a = Some (RIValueKind K)"
    show "ri_value_eq T K (?nu y) (?eta y)"
      by (rule selected_rule(8), fact sub, fact inj, fact fresh, fact TU,
        (rule typed; assumption), fact delta_eq, rule refl, rule refl, fact dy, fact dec)
  qed
  have zs_image: "set zs = z ` E"
    by (simp only: zs_def E_def set_map)
  have sz: "set zs = dom delta" by (rule trans, fact zs_image, rule sym, fact dom_eq)
  have dne: "dom delta \<noteq> {}"
  proof
    assume empty_dom: "dom delta = {}"
    from E_ne obtain a where mem: "a \<in> E" by blast
    have im: "z a \<in> z ` E" by (rule imageI, fact mem)
    have dm: "z a \<in> dom delta" using im by (simp only: dom_eq)
    show False by (rule emptyE, fact dm[unfolded empty_dom])
  qed
  have actual: "\<forall>n\<in>set js. ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) (?nu (z (rs ! n))) \<and>
    (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (?nu (z (rs ! n))) (v (rs ! n)))"
  proof (rule ballI)
    fix n assume n: "n \<in> set js"
    have mem: "rs ! n \<in> E" unfolding E_def using n by simp
    have res: "rs ! n \<in> ri_resources k e" by (rule subsetD, fact sub, fact mem)
    have inv_z: "inv_into (ri_resources k e) z (z (rs ! n)) = rs ! n"
      by (rule inv_into_f_f, fact inj, fact res)
    have inverse: "?n (rs ! n) = n" by (rule inv_into_f_f, fact nth_inj, fact n)
    have chosen: "?good (rs ! n) (?w (rs ! n))" by (fact witness[OF n])
    show "ri_public_output_at F (tl (?origin n)) (ri_rho e (rs ! n)) (?nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (?nu (z (rs ! n))) (v (rs ! n)))"
      using chosen by (simp only: comp_apply inv_z inverse)
  qed
  let ?entry = "\<lambda>n. (tl (?origin n), ri_rho e (rs ! n), ?nu (z (rs ! n)))"
  let ?entries = "map ?entry js"
  let ?make = "\<lambda>entry. (RIPVOut (fst (snd entry)) (snd (snd entry)) :: 'd ri_proc)"
  have paths: "map fst ?entries = ri_cpar_left_paths (ri_cpar_vsync_sources r js)"
    unfolding left_paths by (simp add: map_map comp_def)
  have cut: "ri_boundary_cuts G T F (map fst ?entries) F0" by (fact cutF[folded paths])
  have cd: "distinct (map fst ?entries)" by (rule ri_cpar_cuts_distinct[THEN conjunct1], fact cut)
  have labels: "\<forall>entry\<in>set ?entries. ri_public_output_at F (fst entry) (fst (snd entry)) (snd (snd entry))"
    using actual by auto
  have packet0: "ri_sc G T F (RIPPar (ri_test_list ?make ?entries) F0)"
    by (rule ri_cpar_public_packet_exposure, fact cut, fact cd, fact labels)
  have packet_eq: "(ri_test_list ?make ?entries :: 'd ri_proc) = ri_demand_providers delta ?nu zs"
    unfolding zs_def ri_demand_providers_def ri_causal_test_map
  proof (rule ri_causal_test_agree)
    fix n assume n: "n \<in> set js"
    have mem: "rs ! n \<in> E" unfolding E_def using n by simp
    have d: "delta (z (rs ! n)) = Some (ri_rho e (rs ! n))" by (rule delta_at, fact mem)
    show "(?make \<circ> ?entry) n = (((\<lambda>y. RIPVOut (the (delta y)) (?nu y)) \<circ> z) \<circ> (!) rs) n"
      by (simp add: comp_apply d)
  qed
  have packet: "ri_sc G T F (RIPPar (ri_demand_providers delta ?nu zs) F0)" by (fact packet0[unfolded packet_eq])
  have setI: "set ?is = ri_resources k e - E" unfolding sr[symmetric] by auto
  have complement: "ri_resources k e - set ?is = E" unfolding setI using sub by auto
  have proper: "set ?is \<subset> ri_resources k e" unfolding setI using sub E_ne by auto
  have di: "distinct ?is" using dr by simp
  note fin = ri_act_hole_finite[OF ctx]
  have qw: "ri_proc_wf H U ?Q"
    by (rule ri_provider_list_wf, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact pay, unfold setI, rule Diff_subset)
  have qsc: "ri_sc H U ?Q (RIPPar ?Q RIPZero)" by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact qw)
  have ww: "ri_proc_wf H U W" by (rule ri_proc_subst_target, fact graph)
  have post0: "ri_sc G T (ri_act_plug ?C (RIPPar W RIPZero)) V"
    by (rule ri_sc.SCTrans, rule ri_act_plug_sc, fact ctx, rule ri_sc_par_unit, fact ww, rule ri_sc_route_forget, fact post)
  have pre0: "ri_sc G T (RIPPar F0 P) (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?Q))"
    by (rule ri_sc.SCTrans, rule ri_sc_route_forget, fact route, rule ri_sc_route_forget, fact route1)
  have demand_ex: "\<exists>B Y0. ri_lts k G T (RIPPar F0 P) (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?eta) B Y0 \<and> ri_sc G T Y0 V"
  proof (rule ri_boundary_exposed_path[where b=z and rs=rs and v=v and e=e and x=x and P=A and R=W and Q="?Q" and Q'="RIPZero"])
    show "ri_act_wf G T ?C H U" by (fact ctx)
    show "ri_demand_ok G T delta" by (fact ok)
    show "ri_demand_assignment G T delta ?eta" by (fact assignment0)
    show "ri_provider_enum k e rs" by (fact en)
    show "ri_payload_resources H U k e v" by (fact pay)
    show "ri_input_dim H e D" by (fact dim)
    show "x \<notin> dom U" by (fact receiver_fresh)
    show "ri_proc_subst H (U(x := Some D)) H U id (RI_X(x := ri_aggregate k e v)) A W" by (fact graph)
    show "distinct ?is" by (fact di)
    show "set ?is \<subset> ri_resources k e" by (fact proper)
    show "ri_sc H U ?Q (RIPPar (ri_provider_list e v ?is) RIPZero)" by (fact qsc)
    show "inj_on z (ri_resources k e - set ?is)" unfolding complement by (fact z_inj)
    show "z ` (ri_resources k e - set ?is) = dom delta" unfolding complement dom_eq by (rule refl)
    fix a assume a: "a \<in> ri_resources k e - set ?is"
    show "delta (z a) = Some (ri_rho e a)" by (rule delta_at, fact a[unfolded complement])
  next
    fix a assume a: "a \<in> ri_resources k e - set ?is"
    show "?eta (z a) = v a" by (rule eta_at, fact a[unfolded complement])
  next
    show "dom delta \<inter> insert x (dom U) = {}" by (fact dfresh)
    show "ri_sc G T (RIPPar F0 P) (ri_act_plug ?C (RIPPar (RIPVIn e x A) ?Q))" by (fact pre0)
    show "ri_sc G T (ri_act_plug ?C (RIPPar W RIPZero)) V" by (fact post0)
  qed
  from demand_ex obtain B Y0 where lts: "ri_lts k G T (RIPPar F0 P) (RIADemand delta) B"
    and g0: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?eta) B Y0"
    and s0: "ri_sc G T Y0 V" by (elim exE conjE)
  have replace_ex: "\<exists>Y1. ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?nu) B Y1 \<and> ri_sc G T Y1 Y0"
  proof (rule ri_boundary_demand_replace[where u="?eta" and v="?nu"])
    show "ri_demand_ok G T delta" by (fact ok)
    show "ri_demand_assignment G T delta ?nu" by (fact assignment)
    show "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?eta) B Y0" by (fact g0)
    fix y a K assume dy: "delta y = Some a" and dec: "G a = Some (RIValueKind K)"
    show "ri_value_eq T K (?nu y) (?eta y)" by (rule assignment_eq, fact dy, fact dec)
  qed
  from replace_ex obtain Y1 where g1: "ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?nu) B Y1"
    and s1: "ri_sc G T Y1 Y0" by (elim exE conjE)
  have result_package: "
    ri_demand_ok G T delta \<and> ri_demand_assignment G T delta ?nu \<and>
    distinct zs \<and> set zs = dom delta \<and> dom delta \<noteq> {} \<and>
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_sc G T F (RIPPar (ri_demand_providers delta ?nu zs) F0) \<and>
    (\<forall>n\<in>set js. ri_public_output_at F
      (tl (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)))
      (ri_rho e (rs ! n)) (?nu (z (rs ! n))) \<and>
      (\<exists>K. G (ri_rho e (rs ! n)) = Some (RIValueKind K) \<and> ri_value_eq T K (?nu (z (rs ! n))) (v (rs ! n)))) \<and>
    ri_sc_route G T (RIPPar F0 P) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) \<and>
    ri_sc_route G T Z (ri_act_plug (ri_red_path r) (RIPPar (RIPVIn e x A)
      (ri_provider_list e v (filter (\<lambda>a. a \<notin> E) rs)))) b N \<and>
    (ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address (ri_red_path r) @ [RIBLeft])
      \<in> ri_prefix_route RITagVIn (RIBCTrans d b) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_lts k G T (RIPPar F0 P) (RIADemand delta) B \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) (v \<circ> inv_into (ri_resources k e) z)) B Y0 \<and>
    ri_proc_subst G (ri_demand_target G T delta) G T id (ri_demand_subst (dom delta) ?nu) B Y1 \<and>
    ri_sc G T Y1 Y0 \<and> ri_sc G T Y0 V"
    by (rule conjI, fact ok, rule conjI, fact assignment, rule conjI, fact dz, rule conjI, fact sz,
    rule conjI, fact dne, rule conjI, fact cutF, rule conjI, fact packet, rule conjI, fact actual,
    rule conjI, fact route, rule conjI, fact route1, rule conjI, fact rp, rule conjI, fact post,
    rule conjI, fact lts, rule conjI, fact g0, rule conjI, fact g1, rule conjI, fact s1, fact s0)
  show ?thesis
    by (rule exI[where x="?nu"], rule exI[where x=F0], rule exI[where x=B],
      rule exI[where x=Y0], rule exI[where x=Y1], rule exI[where x=Z],
      rule exI[where x=d], rule exI[where x=b], rule exI[where x=N],
      rule exI[where x=q], fact result_package)
qed


section \<open>Causal All Positions\<close>

(* Source theory: RI_Causal_All_Positions (v1.1.0). Original body follows. *)

text \<open>All active leaves, including guards, inputs and replication.
  The interior of a prefix is not traversed. This is an auxiliary
  occurrence projection, not a change to any primitive or SC rule.\<close>
definition ri_all_positions :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path set" where
  "ri_all_positions P = (\<Union>t. ri_prefix_positions t P)"

lemma ri_all_positions_member:
  "i \<in> ri_all_positions P \<longleftrightarrow> (\<exists>t. i \<in> ri_prefix_positions t P)"
  unfolding ri_all_positions_def by blast

lemma ri_all_positions_zero [simp]: "ri_all_positions (RIPZero :: 'd::fs ri_proc) = {}"
  unfolding ri_all_positions_def by simp

lemma ri_all_positions_vout [simp]:
  "ri_all_positions (RIPVOut a v :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_vout split: if_splits intro!: exI[where x=RITagVOut])

lemma ri_all_positions_nout [simp]:
  "ri_all_positions (RIPNOut a n :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_nout split: if_splits intro!: exI[where x=RITagNOut])

lemma ri_all_positions_vin [simp]:
  "ri_all_positions (RIPVIn e x P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_vin split: if_splits intro!: exI[where x=RITagVIn])

lemma ri_all_positions_nin [simp]:
  "ri_all_positions (RIPNIn a n K P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_nin split: if_splits intro!: exI[where x=RITagNIn])

lemma ri_all_positions_nguard [simp]:
  "ri_all_positions (RIPNGuard c P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_nguard split: if_splits intro!: exI[where x=RITagNGuard])

lemma ri_all_positions_vguard [simp]:
  "ri_all_positions (RIPVGuard c P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_vguard split: if_splits intro!: exI[where x=RITagVGuard])

lemma ri_all_positions_rep [simp]:
  "ri_all_positions (RIPRep P :: 'd::fs ri_proc) = {[]}"
  unfolding ri_all_positions_def by (auto simp: ri_prefix_positions_rep split: if_splits intro!: exI[where x=RITagRep])

lemma ri_all_positions_par:
  "ri_all_positions (RIPPar P Q) =
    ri_path_prefix [RIBLeft] (ri_all_positions P) \<union> ri_path_prefix [RIBRight] (ri_all_positions Q)"
  unfolding ri_all_positions_def ri_prefix_positions_par ri_path_prefix_def by auto

lemma ri_all_positions_new:
  "ri_all_positions (RIPNew a K P) = ri_path_prefix [RIBBody] (ri_all_positions P)"
  unfolding ri_all_positions_def ri_prefix_positions_new ri_path_prefix_def by auto

lemma ri_all_positions_root:
  assumes "[] \<in> ri_all_positions P"
  shows "ri_all_positions P = {[]}"
proof -
  from assms obtain t where at: "[] \<in> ri_prefix_positions t P"
    unfolding ri_all_positions_member by blast
  have p: "ri_prefix_position t P []" using at unfolding ri_prefix_positions_def by simp
  from p show ?thesis by (cases rule: ri_prefix_position.cases) simp_all
qed

lemma ri_all_positions_finite:
  assumes wf: "ri_proc_wf G T P"
  shows "finite (ri_all_positions P)"
  using wf by (induction rule: ri_proc_wf.induct)
    (simp_all add: ri_all_positions_par ri_all_positions_new ri_path_prefix_def)

lemma ri_all_positions_empty_sc:
  assumes wf: "ri_proc_wf G T P" and emp: "ri_all_positions P = {}"
  shows "ri_sc G T P RIPZero"
  using wf emp
proof (induction rule: ri_proc_wf.induct)
  case WFZero
  show ?case by (rule ri_sc.SCRef, rule ri_proc_wf.WFZero, fact WFZero.hyps(1), fact WFZero.hyps(2))
next
  case (WFPar G T P Q)
  have l: "ri_all_positions P = {}" and r: "ri_all_positions Q = {}"
    using WFPar.prems unfolding ri_all_positions_par ri_path_prefix_def by auto
  have lp: "ri_sc G T P RIPZero" by (rule WFPar.IH(1), fact l)
  have rq: "ri_sc G T Q RIPZero" by (rule WFPar.IH(2), fact r)
  have z: "ri_proc_wf G T RIPZero" by (rule ri_sc_target, fact lp)
  show ?case by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact lp, fact rq, rule ri_sc_par_unit, fact z)
next
  case WFRep
  show ?case using WFRep.prems by simp
next
  case (WFNew G T a K P)
  have emp: "ri_all_positions P = {}" using WFNew.prems unfolding ri_all_positions_new ri_path_prefix_def by auto
  have sc: "ri_sc (G(a := Some K)) T P RIPZero" by (rule WFNew.IH, fact emp)
  show ?case by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact WFNew.hyps(1), fact WFNew.hyps(2), fact WFNew.hyps(3), fact sc,
      rule ri_sc_new_unit, fact WFNew.hyps(1), fact WFNew.hyps(2), fact WFNew.hyps(3))
next
  case WFNIn
  show ?case using WFNIn.prems by simp
next
  case WFNOut
  show ?case using WFNOut.prems by simp
next
  case WFVIn
  show ?case using WFVIn.prems by simp
next
  case WFVOut
  show ?case using WFVOut.prems by simp
next
  case WFNGuard
  show ?case using WFNGuard.prems by simp
next
  case WFVGuard
  show ?case using WFVGuard.prems by simp
qed


section \<open>Causal All Cut\<close>

(* Source theory: RI_Causal_All_Cut (v1.1.0). Original body follows. *)

text \<open>Erasure of any single active leaf. The root test forbids
  erasure of a parallel or restriction subtree. Zero replacement does
  not alter any surviving address.\<close>
definition ri_all_cut where
  "ri_all_cut G T P i Q \<longleftrightarrow>
    (\<exists>C H U B. ri_act_wf G T C H U \<and> ri_proc_wf H U B \<and>
      [] \<in> ri_all_positions B \<and> P = ri_act_plug C B \<and>
      i = ri_active_address C \<and> Q = ri_act_plug C RIPZero)"

lemma ri_all_cut_exists:
  assumes wf: "ri_proc_wf G T P" and pos: "i \<in> ri_all_positions P"
  shows "\<exists>Q. ri_all_cut G T P i Q"
proof -
  from pos obtain t where at: "i \<in> ri_prefix_positions t P" unfolding ri_all_positions_member by blast
  have ex: "ri_prefix_exposed_at t G T P i" by (rule ri_prefix_exposed_total, fact wf, fact at)
  from ex obtain C H U B where c: "ri_act_wf G T C H U" and w: "ri_proc_wf H U B"
    and r: "[] \<in> ri_prefix_positions t B" and p: "P = ri_act_plug C B" and ix: "i = ri_active_address C"
    unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  have root: "[] \<in> ri_all_positions B" unfolding ri_all_positions_member by (rule exI[where x=t], fact r)
  show ?thesis unfolding ri_all_cut_def
    by (rule exI[where x="ri_act_plug C RIPZero"], rule exI[where x=C], rule exI[where x=H],
      rule exI[where x=U], rule exI[where x=B], rule conjI, fact c, rule conjI, fact w,
      rule conjI, fact root, rule conjI, fact p, rule conjI, fact ix, rule refl)
qed

lemma ri_all_cut_typed:
  assumes h: "ri_all_cut G T P i Q"
  shows "ri_proc_wf G T Q"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U B"
    and q: "Q = ri_act_plug C RIPZero" using h unfolding ri_all_cut_def by (elim exE conjE)
  note fin = ri_act_hole_finite[OF c]
  have z: "ri_proc_wf H U RIPZero" by (rule ri_proc_wf.WFZero, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  show ?thesis unfolding q by (rule ri_act_plug_wf[OF c z])
qed

lemma ri_all_cut_source:
  assumes h: "ri_all_cut G T P i Q"
  shows "ri_proc_wf G T P"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and o: "ri_proc_wf H U B"
    and p: "P = ri_act_plug C B" using h unfolding ri_all_cut_def by (elim exE conjE)
  show ?thesis unfolding p by (rule ri_act_plug_wf[OF c o])
qed


lemma ri_all_plug_insert_positions:
  assumes root: "[] \<in> ri_all_positions B"
  shows "ri_all_positions (ri_act_plug C B) =
    insert (ri_active_address C) (ri_all_positions (ri_act_plug C RIPZero))"
proof (induction C)
  case Nil
  show ?case using ri_all_positions_root[OF root] by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: ri_all_positions_par ri_all_positions_new ri_path_prefix_def Cons.IH image_insert insert_absorb)
qed

lemma ri_all_plug_cut_absent:
  "ri_active_address C \<notin> ri_all_positions (ri_act_plug C RIPZero)"
proof (induction C)
  case Nil
  show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (auto simp: ri_all_positions_par ri_all_positions_new ri_path_prefix_def Cons.IH)
qed


lemma ri_all_plug_cut_support:
  "supp (ri_act_plug C RIPZero) \<subseteq> supp (ri_act_plug C B)"
proof (induction C)
  case Nil
  show ?case by (simp add: ri_proc_supp_zero)
next
  case (Cons f C)
  show ?case using Cons.IH
    by (cases f) (auto simp: ri_proc_supp_par ri_proc_supp_new)
qed


lemma ri_all_cut_positions:
  assumes h: "ri_all_cut G T P i Q"
  shows "ri_all_positions Q = ri_all_positions P - {i}"
proof -
  from h obtain C H U B where root: "[] \<in> ri_all_positions B" and p: "P = ri_act_plug C B"
    and ix: "i = ri_active_address C" and q: "Q = ri_act_plug C RIPZero"
    unfolding ri_all_cut_def by (elim exE conjE)
  show ?thesis unfolding p q ix ri_all_plug_insert_positions[OF root]
    using ri_all_plug_cut_absent[where C=C] by auto
qed

lemma ri_all_cut_support:
  assumes h: "ri_all_cut G T P i Q"
  shows "supp Q \<subseteq> supp P"
proof -
  obtain C H U B where c: "ri_act_wf G T C H U" and p: "P = ri_act_plug C B"
    and q: "Q = ri_act_plug C RIPZero" using h unfolding ri_all_cut_def by (elim exE conjE)
  show ?thesis unfolding p q by (rule ri_all_plug_cut_support)
qed


lemma ri_all_cut_selected:
  assumes h: "ri_all_cut G T P i Q"
  shows "i \<in> ri_all_positions P"
proof -
  from h obtain C H U B where root: "[] \<in> ri_all_positions B" and p: "P = ri_act_plug C B"
    and ix: "i = ri_active_address C" unfolding ri_all_cut_def by (elim exE conjE)
  show ?thesis unfolding p ix ri_all_plug_insert_positions[OF root] by (rule insertI1)
qed

lemma ri_all_cut_root:
  assumes wf: "ri_proc_wf G T P" and root: "[] \<in> ri_all_positions P"
  shows "ri_all_cut G T P [] RIPZero"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have c: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  show ?thesis unfolding ri_all_cut_def
    by (rule exI[where x="[]"], rule exI[where x=G], rule exI[where x=T], rule exI[where x=P],
      rule conjI, fact c, rule conjI, fact wf, rule conjI, fact root, simp)
qed

lemma ri_all_cut_new_align:
  fixes C D :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes src_eq: "RIPNew n K (ri_act_plug C X) = RIPNew m L (ri_act_plug D Y)"
    and path_eq: "ri_active_address C = ri_active_address D"
    and ih: "\<And>E Y'. ri_act_plug C X = ri_act_plug E Y' \<Longrightarrow>
      ri_active_address C = ri_active_address E \<Longrightarrow> ri_act_plug C RIPZero = ri_act_plug E RIPZero"
  shows "RIPNew n K (ri_act_plug C RIPZero) = RIPNew m L (ri_act_plug D RIPZero)"
proof -
  have kind: "L = K" using src_eq by (simp add: ri_proc.eq_iff)
  show ?thesis
  proof (cases "n = m")
    case True
    have body: "ri_act_plug C X = ri_act_plug D Y"
      using src_eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    have cut: "ri_act_plug C RIPZero = ri_act_plug D RIPZero" by (rule ih[OF body path_eq])
    show ?thesis by (simp only: cut True kind)
  next
    case False
    let ?p = "(atom m \<rightleftharpoons> atom n)"
    let ?B = "ri_act_plug D Y"
    have fresh: "atom n \<sharp> RIPNew n K (ri_act_plug C X)"
      by (simp add: fresh_def ri_proc_supp_new)
    have fresh': "atom n \<sharp> RIPNew m L ?B" by (fact fresh[unfolded src_eq])
    have fb: "atom n \<sharp> ?B" using fresh' False by (auto simp: fresh_def ri_proc_supp_new)
    have alpha: "RIPNew m L ?B = RIPNew n L (?p \<bullet> ?B)" by (rule ri_proc_new_alpha[OF fb])
    have aligned: "RIPNew n K (ri_act_plug C X) = RIPNew n L (?p \<bullet> ?B)"
      by (rule trans[OF src_eq alpha])
    have body0: "ri_act_plug C X = ?p \<bullet> ?B"
      using aligned by (simp add: ri_proc.eq_iff Abs1_eq)
    have moved: "ri_act_plug (ri_act_transport ?p D) (?p \<bullet> Y) = ?p \<bullet> ?B"
      using ri_act_plug_perm[where p="?p" and A=D and P=Y]
      by (simp only: ri_proc.perm_simps)
    have body: "ri_act_plug C X = ri_act_plug (ri_act_transport ?p D) (?p \<bullet> Y)"
      by (rule trans[OF body0 moved[symmetric]])
    have path': "ri_active_address C = ri_active_address (ri_act_transport ?p D)"
      by (simp only: ri_active_address_transport path_eq)
    have cut: "ri_act_plug C RIPZero = ri_act_plug (ri_act_transport ?p D) RIPZero"
      by (rule ih[OF body path'])
    have move0: "ri_act_plug (ri_act_transport ?p D) RIPZero = ?p \<bullet> ri_act_plug D RIPZero"
      using ri_act_plug_perm[where p="?p" and A=D and P="RIPZero :: 'd ri_proc"]
      by (simp only: ri_proc.perm_simps)
    have cut0: "ri_act_plug C RIPZero = ?p \<bullet> ri_act_plug D RIPZero" by (rule trans[OF cut move0])
    have shrink: "supp (ri_act_plug D RIPZero) \<subseteq> supp ?B" by (rule ri_all_plug_cut_support)
    have fz: "atom n \<sharp> ri_act_plug D RIPZero" using fb shrink unfolding fresh_def by auto
    have alpha0: "RIPNew m L (ri_act_plug D RIPZero) = RIPNew n L (?p \<bullet> ri_act_plug D RIPZero)"
      by (rule ri_proc_new_alpha[OF fz])
    have lhs: "RIPNew n K (ri_act_plug C RIPZero) = RIPNew n L (?p \<bullet> ri_act_plug D RIPZero)"
      by (simp only: cut0 kind)
    show ?thesis by (rule trans[OF lhs alpha0[symmetric]])
  qed
qed

lemma ri_all_cut_context_unique:
  fixes C D :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes src_eq: "ri_act_plug C X = ri_act_plug D Y"
    and path_eq: "ri_active_address C = ri_active_address D"
  shows "ri_act_plug C RIPZero = ri_act_plug D RIPZero"
  using src_eq path_eq
proof (induction C arbitrary: D Y)
  case Nil
  note addr_eq = Nil.prems(2)
  show ?case
  proof (cases D)
    case Nil
    show ?thesis unfolding Nil by (rule refl)
  next
    case (Cons g E)
    show ?thesis using addr_eq unfolding Cons by (cases g) simp_all
  qed
next
  case (Cons f C)
  note ih = Cons.IH
  note src = Cons.prems(1)
  note addr_eq = Cons.prems(2)
  show ?case
  proof (cases D)
    case Nil
    show ?thesis using addr_eq unfolding Nil by (cases f) simp_all
  next
    case (Cons g E)
    note ds = Cons
    show ?thesis
    proof (cases f)
      case (RIAParL R)
      note lf = RIAParL
      show ?thesis
      proof (cases g)
        case (RIAParL S)
        have se: "RIPPar (ri_act_plug C X) R = RIPPar (ri_act_plug E Y) S"
          using src by (simp only: lf ds RIAParL ri_act_plug.simps)
        have body: "ri_act_plug C X = ri_act_plug E Y"
          using se by (simp add: ri_proc.eq_iff)
        have sib: "R = S" using se by (simp add: ri_proc.eq_iff)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIAParL)
        have cut: "ri_act_plug C RIPZero = ri_act_plug E RIPZero" by (rule ih[OF body addr])
        show ?thesis by (simp only: lf ds RIAParL ri_act_plug.simps cut sib)
      next
        case (RIAParR S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParR)
      next
        case (RIANew n K)
        show ?thesis using addr_eq by (simp add: lf ds RIANew)
      qed
    next
      case (RIAParR R)
      note lf = RIAParR
      show ?thesis
      proof (cases g)
        case (RIAParL S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParL)
      next
        case (RIAParR S)
        have se: "RIPPar R (ri_act_plug C X) = RIPPar S (ri_act_plug E Y)"
          using src by (simp only: lf ds RIAParR ri_act_plug.simps)
        have body: "ri_act_plug C X = ri_act_plug E Y" using se by (simp add: ri_proc.eq_iff)
        have sib: "R = S" using se by (simp add: ri_proc.eq_iff)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIAParR)
        have cut: "ri_act_plug C RIPZero = ri_act_plug E RIPZero" by (rule ih[OF body addr])
        show ?thesis by (simp only: lf ds RIAParR ri_act_plug.simps cut sib)
      next
        case (RIANew n K)
        show ?thesis using addr_eq by (simp add: lf ds RIANew)
      qed
    next
      case (RIANew n K)
      note lf = RIANew
      show ?thesis
      proof (cases g)
        case (RIAParL S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParL)
      next
        case (RIAParR S)
        show ?thesis using addr_eq by (simp add: lf ds RIAParR)
      next
        case (RIANew m L)
        have se: "RIPNew n K (ri_act_plug C X) = RIPNew m L (ri_act_plug E Y)"
          using src by (simp only: lf ds RIANew ri_act_plug.simps)
        have addr: "ri_active_address C = ri_active_address E" using addr_eq by (simp add: lf ds RIANew)
        have cut: "RIPNew n K (ri_act_plug C RIPZero) = RIPNew m L (ri_act_plug E RIPZero)"
        proof (rule ri_all_cut_new_align[OF se addr])
          fix F Y'
          assume e: "ri_act_plug C X = ri_act_plug F Y'"
            and p: "ri_active_address C = ri_active_address F"
          show "ri_act_plug C RIPZero = ri_act_plug F RIPZero" by (rule ih[OF e p])
        qed
        show ?thesis by (simp only: lf ds RIANew ri_act_plug.simps cut)
      qed
    qed
  qed
qed


lemma ri_all_cut_unique:
  assumes h: "ri_all_cut G T P i Q" and k: "ri_all_cut H U P i R"
  shows "Q = R"
proof -
  from h obtain C X where p: "P = ri_act_plug C X" and i: "i = ri_active_address C"
    and q: "Q = ri_act_plug C RIPZero" unfolding ri_all_cut_def by (elim exE conjE)
  from k obtain D Y where p': "P = ri_act_plug D Y" and i': "i = ri_active_address D"
    and r: "R = ri_act_plug D RIPZero" unfolding ri_all_cut_def by (elim exE conjE)
  have eq: "ri_act_plug C X = ri_act_plug D Y" by (rule trans[OF p[symmetric] p'])
  have addr: "ri_active_address C = ri_active_address D" by (rule trans[OF i[symmetric] i'])
  show ?thesis unfolding q r by (rule ri_all_cut_context_unique[OF eq addr])
qed

lemma ri_all_cut_retype:
  assumes cut: "ri_all_cut G T P i A" and wf: "ri_proc_wf H U P"
  shows "ri_all_cut H U P i A"
proof -
  have pos: "i \<in> ri_all_positions P" by (rule ri_all_cut_selected[OF cut])
  obtain B where b: "ri_all_cut H U P i B"
    using ri_all_cut_exists[OF wf pos] by (elim exE)
  have eq: "B = A" by (rule ri_all_cut_unique[OF b cut])
  show ?thesis by (fact b[unfolded eq])
qed

lemma ri_all_cut_fresh_name:
  assumes cut: "ri_all_cut G T P i A" and fresh: "n \<notin> ri_proc_names P"
  shows "n \<notin> ri_proc_names A"
  using ri_all_cut_support[OF cut] fresh unfolding ri_proc_names_def by auto


lemma ri_all_cut_frame:
  assumes cut: "ri_all_cut H U P i A" and ctx: "ri_act_wf G T [f] H U"
  shows "ri_all_cut G T (ri_act_plug [f] P) (ri_active_address [f] @ i) (ri_act_plug [f] A)"
proof -
  obtain C I V B where c: "ri_act_wf H U C I V" and out: "ri_proc_wf I V B"
    and root: "[] \<in> ri_all_positions B"
    and p: "P = ri_act_plug C B" and ix: "i = ri_active_address C"
    and q: "A = ri_act_plug C RIPZero" using cut unfolding ri_all_cut_def by (elim exE conjE)
  have cc: "ri_act_wf G T (f # C) I V"
    using ri_act_append[OF ctx c] by (simp only: append_Cons append_Nil)
  have pp: "ri_act_plug [f] P = ri_act_plug (f # C) B" unfolding p by (cases f) simp_all
  have qq: "ri_act_plug [f] A = ri_act_plug (f # C) RIPZero" unfolding q by (cases f) simp_all
  have ii: "ri_active_address [f] @ i = ri_active_address (f # C)" unfolding ix by (cases f) simp_all
  show ?thesis unfolding ri_all_cut_def
    by (rule exI[where x="f # C"], rule exI[where x=I], rule exI[where x=V],
        rule exI[where x=B], rule conjI, rule cc, rule conjI, rule out, rule conjI, fact root,
        rule conjI, rule pp, rule conjI, rule ii, rule qq)
qed

lemma ri_all_cut_left:
  assumes cut: "ri_all_cut G T P i A" and wf: "ri_proc_wf G T Q"
  shows "ri_all_cut G T (RIPPar P Q) (RIBLeft # i) (RIPPar A Q)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have h: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have c: "ri_act_wf G T [RIAParL Q] G T" by (rule ri_act_wf.ALeft[OF h wf])
  show ?thesis using ri_all_cut_frame[OF cut c] by simp
qed
lemma ri_all_cut_right:
  assumes cut: "ri_all_cut G T Q i B" and wf: "ri_proc_wf G T P"
  shows "ri_all_cut G T (RIPPar P Q) (RIBRight # i) (RIPPar P B)"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have h: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, rule fin[THEN conjunct1], rule fin[THEN conjunct2])
  have c: "ri_act_wf G T [RIAParR P] G T" by (rule ri_act_wf.ARight[OF wf h])
  show ?thesis using ri_all_cut_frame[OF cut c] by simp
qed
lemma ri_all_cut_new:
  assumes cut: "ri_all_cut (G(a := Some K)) T P i A"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fresh: "a \<notin> dom G"
  shows "ri_all_cut G T (RIPNew a K P) (RIBBody # i) (RIPNew a K A)"
proof -
  have h: "ri_act_wf (G(a := Some K)) T [] (G(a := Some K)) T"
    by (rule ri_act_wf.AHole, rule ri_ctx_update_finite[OF fg], rule ft)
  have c: "ri_act_wf G T [RIANew a K] (G(a := Some K)) T"
    by (rule ri_act_wf.ANew[OF fg ft fresh h])
  show ?thesis using ri_all_cut_frame[OF cut c] by simp
qed

end
