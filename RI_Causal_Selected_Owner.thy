theory RI_Causal_Selected_Owner
  imports RI_Causal_Routed_Partition RI_Owner_SC_Transport
begin

text \<open>Open the frame on the actual path, rather than using an
  unlocated existential owner.  Other frames, including their sibling
  processes, are unchanged.  Typed active paths have distinct binders.\<close>
fun ri_open_selected_frame :: "ri_name \<Rightarrow> ('p,'k) ri_act_frame list \<Rightarrow> ('p,'k) ri_act_frame list" where
  "ri_open_selected_frame a [] = []"
| "ri_open_selected_frame a (RIAParL P # C) = RIAParL P # ri_open_selected_frame a C"
| "ri_open_selected_frame a (RIAParR P # C) = RIAParR P # ri_open_selected_frame a C"
| "ri_open_selected_frame a (RIANew n K # C) = (if a = n then C else RIANew n K # ri_open_selected_frame a C)"

lemma ri_causal_plug_live:
  assumes live: "a \<in> ri_proc_names P" and absent: "a \<notin> ri_boundary_binders C"
  shows "a \<in> ri_proc_names (ri_act_plug C P)"
  using absent
proof (induction C)
  case Nil
  show ?case unfolding ri_act_plug.simps by (fact live)
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL S)
    have at: "a \<notin> ri_boundary_binders C" using Cons.prems unfolding RIAParL ri_boundary_binders.simps by assumption
    have mem: "a \<in> ri_proc_names (ri_act_plug C P)" by (rule Cons.IH, fact at)
    show ?thesis unfolding RIAParL ri_act_plug.simps ri_names_par by (rule UnI1, fact mem)
  next
    case (RIAParR S)
    have at: "a \<notin> ri_boundary_binders C" using Cons.prems unfolding RIAParR ri_boundary_binders.simps by assumption
    have mem: "a \<in> ri_proc_names (ri_act_plug C P)" by (rule Cons.IH, fact at)
    show ?thesis unfolding RIAParR ri_act_plug.simps ri_names_par by (rule UnI2, fact mem)
  next
    case (RIANew n K)
    have at: "a \<notin> ri_boundary_binders C" and ne: "a \<noteq> n"
      using Cons.prems unfolding RIANew ri_boundary_binders.simps by auto
    have mem: "a \<in> ri_proc_names (ri_act_plug C P)" by (rule Cons.IH, fact at)
    show ?thesis unfolding RIANew ri_act_plug.simps ri_names_new using mem ne by simp
  qed
qed

lemma ri_causal_open_selected_frame:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and sc: "ri_sc H U P Q"
    and bound: "a \<in> ri_boundary_binders C" and decl: "H a = Some K"
    and live: "a \<in> ri_proc_names P"
  shows "ri_owner_extract G T a K (ri_act_plug C P) (ri_act_plug (ri_open_selected_frame a C) P) \<and>
    ri_owner_extract G T a K (ri_act_plug C Q) (ri_act_plug (ri_open_selected_frame a C) Q) \<and>
    ri_sc (G(a := Some K)) T (ri_act_plug (ri_open_selected_frame a C) P) (ri_act_plug (ri_open_selected_frame a C) Q) \<and>
    a \<in> ri_proc_names (ri_act_plug (ri_open_selected_frame a C) P)"
  using ctx bound decl sc live
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case using AHole.prems(1) by simp
next
  case (ALeft G T C H U S)
  have bound: "a \<in> ri_boundary_binders C" by (fact ALeft.prems(1)[unfolded ri_boundary_binders.simps])
  note ih = ALeft.IH[OF bound ALeft.prems(2,3,4)]
  note l = ih[THEN conjunct1]
  note r = ih[THEN conjunct2, THEN conjunct1]
  note lower = ih[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note mem = ih[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have nf: "a \<notin> dom G" by (rule ri_owner_extract_fresh, fact l)
  have sw: "ri_proc_wf (G(a := Some K)) T S" by (rule ri_owner_weaken_one, fact ALeft.hyps(2), fact nf)
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps ri_names_par
    by (rule conjI, rule ri_owner_extract.OELeft, fact l, fact ALeft.hyps(2),
        rule conjI, rule ri_owner_extract.OELeft, fact r, fact ALeft.hyps(2),
        rule conjI, rule ri_sc_par_left, fact lower, fact sw,
        rule UnI1, fact mem)
next
  case (ARight G T S C H U)
  have bound: "a \<in> ri_boundary_binders C" by (fact ARight.prems(1)[unfolded ri_boundary_binders.simps])
  note ih = ARight.IH[OF bound ARight.prems(2,3,4)]
  note l = ih[THEN conjunct1]
  note r = ih[THEN conjunct2, THEN conjunct1]
  note lower = ih[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note mem = ih[THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have nf: "a \<notin> dom G" by (rule ri_owner_extract_fresh, fact l)
  have sw: "ri_proc_wf (G(a := Some K)) T S" by (rule ri_owner_weaken_one, fact ARight.hyps(1), fact nf)
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps ri_names_par
    by (rule conjI, rule ri_owner_extract.OERight, fact ARight.hyps(1), fact l,
        rule conjI, rule ri_owner_extract.OERight, fact ARight.hyps(1), fact r,
        rule conjI, rule ri_sc_par_right, fact sw, fact lower,
        rule UnI2, fact mem)
next
  case (ANew G T n L C H U)
  show ?case
  proof (cases "a = n")
    case True
    have no: "n \<notin> ri_boundary_binders C"
    proof -
      have dis: "dom (G(n := Some L)) \<inter> ri_boundary_binders C = {}"
        by (rule ri_prefix_context_binders_disjoint, fact ANew.hyps(4))
      show ?thesis using dis unfolding ri_scope_dom_update by auto
    qed
    have h: "H n = (G(n := Some L)) n" by (rule ri_boundary_context_decl, fact ANew.hyps(4), fact no)
    have kind: "K = L" using ANew.prems(2)[unfolded True] h by simp
    have lower: "ri_sc (G(n := Some L)) T (ri_act_plug C P) (ri_act_plug C Q)"
      by (rule ri_act_plug_sc, fact ANew.hyps(4), fact ANew.prems(3))
    have pw: "ri_proc_wf (G(n := Some L)) T (ri_act_plug C P)" by (rule ri_sc_source, fact lower)
    have qw: "ri_proc_wf (G(n := Some L)) T (ri_act_plug C Q)" by (rule ri_sc_target, fact lower)
    have mem: "n \<in> ri_proc_names (ri_act_plug C P)" by (rule ri_causal_plug_live, fact ANew.prems(4)[unfolded True], fact no)
    have opened_n: "ri_open_selected_frame n (RIANew n L # C) = C" by simp
    show ?thesis
      by (simp only: True kind opened_n ri_act_plug.simps,
          rule conjI, rule ri_owner_extract.OEHere, fact ANew.hyps(3), fact pw,
          rule conjI, rule ri_owner_extract.OEHere, fact ANew.hyps(3), fact qw,
          rule conjI, fact lower, fact mem)
  next
    case False
    have tail: "a \<in> ri_boundary_binders C" using ANew.prems(1) False by simp
    note ih = ANew.IH[OF tail ANew.prems(2,3,4)]
    note l = ih[THEN conjunct1]
    note r = ih[THEN conjunct2, THEN conjunct1]
    note lower = ih[THEN conjunct2, THEN conjunct2, THEN conjunct1]
    note mem = ih[THEN conjunct2, THEN conjunct2, THEN conjunct2]
    have na: "n \<noteq> a" using False by auto
    have nf: "n \<notin> dom (G(a := Some K))" using ANew.hyps(3) na unfolding ri_scope_dom_update by auto
    have eq: "(G(n := Some L))(a := Some K) = (G(a := Some K))(n := Some L)"
      by (rule ri_sc_update_comm, fact na)
    have lower': "ri_sc (G(a := Some K)) T (RIPNew n L (ri_act_plug (ri_open_selected_frame a C) P))
        (RIPNew n L (ri_act_plug (ri_open_selected_frame a C) Q))"
      by (rule ri_sc.SCNew, rule ri_ctx_update_finite, fact ANew.hyps(1), fact ANew.hyps(2), fact nf, fact lower[unfolded eq])
    have mem': "a \<in> ri_proc_names (RIPNew n L (ri_act_plug (ri_open_selected_frame a C) P))"
      unfolding ri_names_new using mem False by simp
    have opened_a: "ri_open_selected_frame a (RIANew n L # C) = RIANew n L # ri_open_selected_frame a C"
      using False by simp
    show ?thesis
      by (simp only: opened_a ri_act_plug.simps,
          rule conjI, rule ri_owner_extract.OENew, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact l,
          rule conjI, rule ri_owner_extract.OENew, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact r,
          rule conjI, fact lower', fact mem')
  qed
qed

text \<open>The opened frame list is a typed context for the SAME hole
  environment.  This allows the original hole certificate to be lifted
  again without selecting a different receiver or owner.\<close>
lemma ri_causal_open_selected_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and bound: "a \<in> ri_boundary_binders C"
    and decl: "H a = Some K"
  shows "ri_act_wf (G(a := Some K)) T (ri_open_selected_frame a C) H U"
  using ctx bound decl
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case using AHole.prems(1) by simp
next
  case (ALeft G T C H U S)
  have b: "a \<in> ri_boundary_binders C" by (fact ALeft.prems(1)[unfolded ri_boundary_binders.simps])
  have nf: "a \<notin> dom G"
  proof -
    have dis: "dom G \<inter> ri_boundary_binders C = {}" by (rule ri_prefix_context_binders_disjoint, fact ALeft.hyps(1))
    show ?thesis using dis b by auto
  qed
  have sw: "ri_proc_wf (G(a := Some K)) T S" by (rule ri_owner_weaken_one, fact ALeft.hyps(2), fact nf)
  show ?case unfolding ri_open_selected_frame.simps
    by (rule ri_act_wf.ALeft, rule ALeft.IH, fact b, fact ALeft.prems(2), fact sw)
next
  case (ARight G T S C H U)
  have b: "a \<in> ri_boundary_binders C" by (fact ARight.prems(1)[unfolded ri_boundary_binders.simps])
  have nf: "a \<notin> dom G"
  proof -
    have dis: "dom G \<inter> ri_boundary_binders C = {}" by (rule ri_prefix_context_binders_disjoint, fact ARight.hyps(2))
    show ?thesis using dis b by auto
  qed
  have sw: "ri_proc_wf (G(a := Some K)) T S" by (rule ri_owner_weaken_one, fact ARight.hyps(1), fact nf)
  show ?case unfolding ri_open_selected_frame.simps
    by (rule ri_act_wf.ARight, fact sw, rule ARight.IH, fact b, fact ARight.prems(2))
next
  case (ANew G T n L C H U)
  show ?case
  proof (cases "a = n")
    case True
    have dis: "dom (G(n := Some L)) \<inter> ri_boundary_binders C = {}"
      by (rule ri_prefix_context_binders_disjoint, fact ANew.hyps(4))
    have no: "n \<notin> ri_boundary_binders C" using dis unfolding ri_scope_dom_update by auto
    have h: "H n = (G(n := Some L)) n" by (rule ri_boundary_context_decl, fact ANew.hyps(4), fact no)
    have kind: "K = L" using ANew.prems(2)[unfolded True] h by simp
    have opened_n: "ri_open_selected_frame n (RIANew n L # C) = C" by simp
    show ?thesis by (simp only: True kind opened_n, fact ANew.hyps(4))
  next
    case False
    have tail: "a \<in> ri_boundary_binders C" using ANew.prems(1) False by simp
    have na: "n \<noteq> a" using False by auto
    have nf: "n \<notin> dom (G(a := Some K))" using ANew.hyps(3) na unfolding ri_scope_dom_update by auto
    have eq: "(G(n := Some L))(a := Some K) = (G(a := Some K))(n := Some L)" by (rule ri_sc_update_comm, fact na)
    note ih = ANew.IH[OF tail ANew.prems(2)]
    have opened_a: "ri_open_selected_frame a (RIANew n L # C) = RIANew n L # ri_open_selected_frame a C"
      using False by simp
    show ?thesis
      by (simp only: opened_a,
          rule ri_act_wf.ANew, rule ri_ctx_update_finite, fact ANew.hyps(1), fact ANew.hyps(2), fact nf, fact ih[unfolded eq])
  qed
qed

lemma ri_causal_open_selected_routed:
  assumes ctx: "ri_act_wf G T C H U" and h: "ri_sc_route H U P Q c M"
    and bound: "a \<in> ri_boundary_binders C" and decl: "H a = Some K"
    and live: "a \<in> ri_proc_names P"
    and pair: "(i,j) \<in> ri_prefix_route t c"
  shows "\<exists>d. ri_owner_extract G T a K (ri_act_plug C P) (ri_act_plug (ri_open_selected_frame a C) P) \<and>
    ri_owner_extract G T a K (ri_act_plug C Q) (ri_act_plug (ri_open_selected_frame a C) Q) \<and>
    a \<in> ri_proc_names (ri_act_plug (ri_open_selected_frame a C) P) \<and>
    ri_sc_route (G(a := Some K)) T (ri_act_plug (ri_open_selected_frame a C) P)
      (ri_act_plug (ri_open_selected_frame a C) Q) d (ri_context_route (ri_open_selected_frame a C) M) \<and>
    (\<forall>s. ri_prefix_route s d = ri_prefix_context_route s (ri_open_selected_frame a C) (ri_prefix_route s c)) \<and>
    (ri_active_address (ri_open_selected_frame a C) @ i,ri_active_address (ri_open_selected_frame a C) @ j)
      \<in> ri_prefix_route t d"
proof -
  let ?C = "ri_open_selected_frame a C"
  have sc: "ri_sc H U P Q" by (rule ri_sc_route_forget, fact h)
  note owner = ri_causal_open_selected_frame[OF ctx sc bound decl live]
  have c: "ri_act_wf (G(a := Some K)) T ?C H U" by (rule ri_causal_open_selected_wf, fact ctx, fact bound, fact decl)
  obtain d where d: "ri_sc_route (G(a := Some K)) T (ri_act_plug ?C P) (ri_act_plug ?C Q) d (ri_context_route ?C M)"
    and keep: "\<forall>s. ri_prefix_route s d = ri_prefix_context_route s ?C (ri_prefix_route s c)"
    using ri_act_plug_prefix_routes[OF c h] by (elim exE conjE)
  have eq: "ri_prefix_route t d = ri_prefix_context_route t ?C (ri_prefix_route t c)" by (rule spec, fact keep)
  have actual: "(ri_active_address ?C @ i,ri_active_address ?C @ j) \<in> ri_prefix_route t d"
    unfolding eq by (rule ri_causal_context_pair, fact pair)
  show ?thesis by (rule exI[where x=d], rule conjI, fact owner[THEN conjunct1],
      rule conjI, fact owner[THEN conjunct2, THEN conjunct1], rule conjI,
      fact owner[THEN conjunct2, THEN conjunct2, THEN conjunct2], rule conjI, fact d, rule conjI, fact keep, fact actual)
qed

text \<open>Consumer for the actual V-Sync record.  The same cut endpoint Z,
  the same outer cleanup b and its inner certificate b0 occur in the
  opened square. No freshness assumption about a private subject's
  spelling at the original pre-SC source is made. This is deliberately
  a leaf-cleanup square, not an owner transport across the pre-SC d.\<close>
theorem ri_cpar_record_vsync_cleanup_owner:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct js"
    and subj: "a \<in> ri_input_names e" and private_at: "a \<notin> dom G"
  shows "\<exists>F0 P0 Z d q b N Packet b0 N0 K opened.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r js) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) \<and>
    ri_sc_route G T Z (ri_act_plug (ri_red_path r)
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs)))) b N \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    (ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address (ri_red_path r) @ [RIBLeft])
      \<in> ri_prefix_route RITagVIn (RIBCTrans d b) \<and>
    ri_act_wf G T (ri_red_path r) H U \<and>
    ri_prim_cert k H U L R (RIBPVSync e D x A W rs v) \<and>
    H a = Some K \<and> a \<in> ri_boundary_binders (ri_red_path r) \<and>
    Z = ri_act_plug (ri_red_path r) (RIPPar Packet (RIPVIn e x A)) \<and>
    ri_sc_route H U (RIPPar Packet (RIPVIn e x A))
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs))) b0 N0 \<and>
    (\<forall>t. ri_prefix_route t b = ri_prefix_context_route t (ri_red_path r) (ri_prefix_route t b0)) \<and>
    ri_owner_extract G T a K Z
      (ri_act_plug (ri_open_selected_frame a (ri_red_path r)) (RIPPar Packet (RIPVIn e x A))) \<and>
    ri_owner_extract G T a K (ri_act_plug (ri_red_path r)
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs))))
      (ri_act_plug (ri_open_selected_frame a (ri_red_path r))
        (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs)))) \<and>
    a \<in> ri_proc_names (ri_act_plug (ri_open_selected_frame a (ri_red_path r)) (RIPPar Packet (RIPVIn e x A))) \<and>
    ri_sc_route (G(a := Some K)) T (ri_act_plug (ri_open_selected_frame a (ri_red_path r)) (RIPPar Packet (RIPVIn e x A)))
      (ri_act_plug (ri_open_selected_frame a (ri_red_path r))
        (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs))))
      opened (ri_context_route (ri_open_selected_frame a (ri_red_path r)) N0) \<and>
    (\<forall>t. ri_prefix_route t opened = ri_prefix_context_route t (ri_open_selected_frame a (ri_red_path r)) (ri_prefix_route t b0)) \<and>
    (ri_active_address (ri_open_selected_frame a (ri_red_path r)) @ [RIBRight],
      ri_active_address (ri_open_selected_frame a (ri_red_path r)) @ [RIBLeft]) \<in> ri_prefix_route RITagVIn opened"
proof -
  let ?C = "ri_red_path r"
  let ?E = "ri_open_selected_frame a ?C"
  let ?I = "RIPVIn e x A"
  let ?remain = "ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs) :: 'd ri_proc"
  let ?Y = "ri_act_plug ?C (RIPPar ?I ?remain)"
  let ?M = "ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)"
  from ri_cpar_record_vsync_routed_partition[OF red leaf idx dis]
  obtain F0 P0 Z d q b N Packet b0 N0 where
    f: "ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0"
    and p: "ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0"
    and cut: "ri_boundary_cuts G T (ri_act_plug ?C L) (ri_cpar_vsync_slots r js) Z"
    and sc: "ri_sc_route G T (RIPPar F0 P0) Z d ?M"
    and cleanup: "ri_sc_route G T Z ?Y b N"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and keep: "\<forall>t. t \<noteq> RITagVOut \<longrightarrow> ri_prefix_route t d = ri_red_prefix_pre t r"
    and keep_post: "\<forall>t. ri_prefix_route t q = ri_red_prefix_post t r"
    and ctx: "ri_act_wf G T ?C H U"
    and prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and pair: "(ri_record_prefix_origin r RITagVIn [RIBRight],ri_active_address ?C @ [RIBLeft])
      \<in> ri_prefix_route RITagVIn (RIBCTrans d b)"
    and comp: "ri_sc_route G T (RIPPar F0 P0) ?Y (RIBCTrans d b) (ri_route_comp ?M N)"
    and zeq: "Z = ri_act_plug ?C (RIPPar Packet ?I)"
    and local_sc: "ri_sc_route H U (RIPPar Packet ?I) (RIPPar ?I ?remain) b0 N0"
    and bp: "([RIBRight],[RIBLeft]) \<in> ri_prefix_route RITagVIn b0"
    and lift: "\<forall>t. ri_prefix_route t b = ri_prefix_context_route t ?C (ri_prefix_route t b0)"
    by (elim exE conjE)
  have dim: "ri_input_dim H e D" using ri_prim_cert_vsync_data[OF prim] by blast
  have dom: "a \<in> dom H" by (rule subsetD, rule ri_input_names_typed, fact dim, fact subj)
  from dom obtain K where decl: "H a = Some K" unfolding dom_def by auto
  have dom_eq: "dom H = dom G \<union> ri_boundary_binders ?C" by (rule ri_prefix_context_dom, fact ctx)
  have bound: "a \<in> ri_boundary_binders ?C" using dom[unfolded dom_eq] private_at by auto
  have occ: "a \<in> ri_proc_names ?I" unfolding ri_names_vin ri_input_names_support
    by (rule UnI1, fact subj)
  have live: "a \<in> ri_proc_names (RIPPar Packet ?I)" unfolding ri_names_par by (rule UnI2, fact occ)
  have op_ex: "\<exists>opened. ri_owner_extract G T a K (ri_act_plug ?C (RIPPar Packet ?I)) (ri_act_plug ?E (RIPPar Packet ?I)) \<and>
    ri_owner_extract G T a K ?Y (ri_act_plug ?E (RIPPar ?I ?remain)) \<and>
    a \<in> ri_proc_names (ri_act_plug ?E (RIPPar Packet ?I)) \<and>
    ri_sc_route (G(a := Some K)) T (ri_act_plug ?E (RIPPar Packet ?I)) (ri_act_plug ?E (RIPPar ?I ?remain)) opened (ri_context_route ?E N0) \<and>
    (\<forall>t. ri_prefix_route t opened = ri_prefix_context_route t ?E (ri_prefix_route t b0)) \<and>
    (ri_active_address ?E @ [RIBRight],ri_active_address ?E @ [RIBLeft]) \<in> ri_prefix_route RITagVIn opened"
    by (rule ri_causal_open_selected_routed, fact ctx, fact local_sc, fact bound, fact decl, fact live, fact bp)
  from op_ex obtain opened where
    left: "ri_owner_extract G T a K (ri_act_plug ?C (RIPPar Packet ?I)) (ri_act_plug ?E (RIPPar Packet ?I))"
    and right: "ri_owner_extract G T a K ?Y (ri_act_plug ?E (RIPPar ?I ?remain))"
    and alive: "a \<in> ri_proc_names (ri_act_plug ?E (RIPPar Packet ?I))"
    and lower: "ri_sc_route (G(a := Some K)) T (ri_act_plug ?E (RIPPar Packet ?I)) (ri_act_plug ?E (RIPPar ?I ?remain)) opened (ri_context_route ?E N0)"
    and all_keep: "\<forall>t. ri_prefix_route t opened = ri_prefix_context_route t ?E (ri_prefix_route t b0)"
    and rp: "(ri_active_address ?E @ [RIBRight],ri_active_address ?E @ [RIBLeft]) \<in> ri_prefix_route RITagVIn opened"
    by (elim exE conjE)
  have left_z: "ri_owner_extract G T a K Z (ri_act_plug ?E (RIPPar Packet ?I))" by (fact left[folded zeq])
  show ?thesis by (rule exI[where x=F0], rule exI[where x=P0], rule exI[where x=Z], rule exI[where x=d], rule exI[where x=q],
      rule exI[where x=b], rule exI[where x=N], rule exI[where x=Packet], rule exI[where x=b0], rule exI[where x=N0], rule exI[where x=K], rule exI[where x=opened],
      rule conjI, fact f, rule conjI, fact p, rule conjI, fact cut, rule conjI, fact sc, rule conjI, fact cleanup, rule conjI, fact post,
      rule conjI, fact pair, rule conjI, fact ctx, rule conjI, fact prim, rule conjI, fact decl, rule conjI, fact bound,
      rule conjI, fact zeq, rule conjI, fact local_sc, rule conjI, fact lift, rule conjI, fact left_z, rule conjI, fact right,
      rule conjI, fact alive, rule conjI, fact lower, rule conjI, fact all_keep, fact rp)
qed

end
