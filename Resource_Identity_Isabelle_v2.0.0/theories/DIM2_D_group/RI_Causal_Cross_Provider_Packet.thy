theory RI_Causal_Cross_Provider_Packet
  imports RI_Causal_Routed_Partition
    RI_Owner_SC_Transport
begin

section \<open>Causal Selected Owner\<close>

(* Source theory: RI_Causal_Selected_Owner (v1.1.0). Original body follows. *)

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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Causal Role Owners\<close>

(* Source theory: RI_Causal_Role_Owners (v1.1.0). Original body follows. *)

text \<open>Communication uses are indexed by an active address and by a
  leaf role within the input expression. A value output has the single
  role []. The public-use relation crosses only restrictions that do not
  bind its subject. Private sharing is a relation between TWO uses, not
  an equality of displayed binder names. Both definitions are on the
  existing alpha quotient. No physical binder IDs are added.\<close>

inductive ri_role_public :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> ri_role \<Rightarrow> ri_name \<Rightarrow> bool" where
  RPOut: "ri_role_public (RIPVOut a v) [] [] a"
| RPIn: "r \<in> ri_roles e \<Longrightarrow> ri_role_public (RIPVIn e x P) [] r (ri_incidence e r)"
| RPLeft: "ri_role_public P i r a \<Longrightarrow> ri_role_public (RIPPar P Q) (RIBLeft # i) r a"
| RPRight: "ri_role_public Q i r a \<Longrightarrow> ri_role_public (RIPPar P Q) (RIBRight # i) r a"
| RPNew: "ri_role_public P i r a \<Longrightarrow> a \<noteq> n \<Longrightarrow> ri_role_public (RIPNew n K P) (RIBBody # i) r a"

lemma ri_role_public_names:
  assumes h: "ri_role_public P i r a"
  shows "a \<in> ri_proc_names P"
  using h
proof (induction rule: ri_role_public.induct)
  case RPOut
  show ?case by (simp only: ri_names_vout singletonI)
next
  case (RPIn r e x P)
  have mem: "ri_incidence e r \<in> ri_input_names e"
    unfolding ri_input_names_def by (rule imageI, fact RPIn.hyps)
  show ?case unfolding ri_names_vin ri_input_names_support by (rule UnI1, fact mem)
next
  case RPLeft
  show ?case unfolding ri_names_par by (rule UnI1, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_names_par by (rule UnI2, fact RPRight.IH)
next
  case RPNew
  show ?case unfolding ri_names_new using RPNew.IH RPNew.hyps(2) by simp
qed

lemma ri_role_public_absent:
  assumes h: "a \<notin> ri_proc_names P"
  shows "\<not> ri_role_public P i r a"
proof
  assume q: "ri_role_public P i r a"
  have mem: "a \<in> ri_proc_names P" by (rule ri_role_public_names, fact q)
  from h mem show False by (rule notE)
qed

lemma ri_role_public_perm:
  assumes h: "ri_role_public P i r a"
  shows "ri_role_public (p \<bullet> P) i r (p \<bullet> a)"
  using h
proof (induction rule: ri_role_public.induct)
  case RPOut
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_role_public.RPOut)
next
  case (RPIn r e x P)
  have mem: "r \<in> ri_roles (p \<bullet> e)" unfolding ri_roles_perm_input by (fact RPIn.hyps)
  have eq: "ri_incidence (p \<bullet> e) r = p \<bullet> ri_incidence e r"
    by (rule ri_incidence_perm_input, fact RPIn.hyps)
  have moved: "ri_role_public (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P)) [] r (ri_incidence (p \<bullet> e) r)"
    by (rule ri_role_public.RPIn, fact mem)
  show ?case unfolding ri_proc.perm_simps permute_pure by (fact moved[unfolded eq])
next
  case RPLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_role_public.RPLeft, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_role_public.RPRight, fact RPRight.IH)
next
  case (RPNew P i r a n K)
  have ne: "p \<bullet> a \<noteq> p \<bullet> n" using RPNew.hyps(2) by (simp add: ri_boundary_perm_eq)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_role_public.RPNew, fact RPNew.IH, fact ne)
qed

lemma ri_role_public_perm_iff:
  "ri_role_public (p \<bullet> P) i r (p \<bullet> a) \<longleftrightarrow> ri_role_public P i r a"
proof (rule iffI)
  assume h: "ri_role_public (p \<bullet> P) i r (p \<bullet> a)"
  have inverse_public: "ri_role_public ((-p) \<bullet> (p \<bullet> P)) i r ((-p) \<bullet> (p \<bullet> a))"
    by (rule ri_role_public_perm[where p="-p"], rule h)
  show "ri_role_public P i r a"
    by (rule inverse_public[unfolded permute_minus_cancel])
next
  assume h: "ri_role_public P i r a"
  show "ri_role_public (p \<bullet> P) i r (p \<bullet> a)"
    by (rule ri_role_public_perm[where p=p], rule h)
qed

lemma ri_role_public_new_raw:
  assumes h: "ri_role_public S i r a"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q j. S = RIPNew b L Q \<and> i = RIBBody # j \<and> ri_role_public Q j r a \<and> a \<noteq> b)"
  using h
proof (induction rule: ri_role_public.induct)
  case RPOut show ?case by (simp add: ri_proc.eq_iff)
next
  case RPIn show ?case by (simp add: ri_proc.eq_iff)
next
  case RPLeft show ?case by (simp add: ri_proc.eq_iff)
next
  case RPRight show ?case by (simp add: ri_proc.eq_iff)
next
  case (RPNew P i r a n K)
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and>
      ri_role_public P i r a \<and> a \<noteq> n"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, fact RPNew.hyps(1), fact RPNew.hyps(2))
  show ?case
    using chosen by blast
qed

lemma ri_role_public_new:
  "ri_role_public (RIPNew n K P) (RIBBody # i) r a \<longleftrightarrow> ri_role_public P i r a \<and> a \<noteq> n"
proof
  assume h: "ri_role_public (RIPNew n K P) (RIBBody # i) r a"
  have free_mem: "a \<in> ri_proc_names (RIPNew n K P)" by (rule ri_role_public_names, fact h)
  have an: "a \<noteq> n" using free_mem unfolding ri_names_new by simp
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q" by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q j. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # j \<and> ri_role_public Q j r a \<and> a \<noteq> b"
    by (rule mp, rule ri_role_public_new_raw, fact h, fact shape)
  from raw obtain b L Q j where eq: "RIPNew n K P = RIPNew b L Q" and ij: "RIBBody # i = RIBBody # j"
    and q: "ri_role_public Q j r a" and ab: "a \<noteq> b" by (elim exE conjE)
  have ji: "j = i" using ij by simp
  have qq: "ri_role_public Q i r a" by (fact q[unfolded ji])
  have pp: "ri_role_public P i r a"
  proof (cases "n = b")
    case True
    have body: "P = Q" using eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    show ?thesis unfolding body by (fact qq)
  next
    case False
    have fr: "atom n \<sharp> RIPNew n K P" by (simp add: fresh_def ri_proc_supp_new)
    have fr': "atom n \<sharp> RIPNew b L Q" by (fact fr[unfolded eq])
    have fq: "atom n \<sharp> Q" using fr' False by (auto simp: fresh_def ri_proc_supp_new)
    let ?p = "(atom b \<rightleftharpoons> atom n)"
    have alpha: "RIPNew b L Q = RIPNew n L (?p \<bullet> Q)" by (rule ri_proc_new_alpha, fact fq)
    have same: "RIPNew n K P = RIPNew n L (?p \<bullet> Q)" by (rule trans, fact eq, fact alpha)
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have name: "?p \<bullet> a = a" by (rule ri_public_name_swap_fixed, fact ab, fact an)
    have moved: "ri_role_public (?p \<bullet> Q) i r (?p \<bullet> a)" by (rule ri_role_public_perm, fact qq)
    show ?thesis by (fact moved[unfolded body name])
  qed
  show "ri_role_public P i r a \<and> a \<noteq> n" by (rule conjI, fact pp, fact an)
next
  assume h: "ri_role_public P i r a \<and> a \<noteq> n"
  show "ri_role_public (RIPNew n K P) (RIBBody # i) r a"
    by (rule ri_role_public.RPNew, fact h[THEN conjunct1], fact h[THEN conjunct2])
qed

lemma ri_role_public_left [simp]:
  "ri_role_public (RIPPar P Q) (RIBLeft # i) r a \<longleftrightarrow> ri_role_public P i r a"
  by (auto elim: ri_role_public.cases intro: ri_role_public.RPLeft simp: ri_proc.eq_iff)
lemma ri_role_public_right [simp]:
  "ri_role_public (RIPPar P Q) (RIBRight # i) r a \<longleftrightarrow> ri_role_public Q i r a"
  by (auto elim: ri_role_public.cases intro: ri_role_public.RPRight simp: ri_proc.eq_iff)
lemma ri_role_public_out [simp]:
  "ri_role_public (RIPVOut b v :: 'd::fs ri_proc) i r a \<longleftrightarrow> i = [] \<and> r = [] \<and> a = b"
  by (auto elim: ri_role_public.cases intro: ri_role_public.RPOut simp: ri_proc.eq_iff)
lemma ri_role_public_in [simp]:
  "ri_role_public (RIPVIn e x P) i r a \<longleftrightarrow> i = [] \<and> r \<in> ri_roles e \<and> a = ri_incidence e r"
  by (auto elim: ri_role_public.cases intro: ri_role_public.RPIn simp: ri_proc.eq_iff)

text \<open>Two roles have the same private owner iff they are free uses
  of one name in the body of a single active restriction, possibly
  enclosed in further active constructors. Neither role is identified
  with another role of the same name.\<close>
inductive ri_role_shared :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> ri_role \<Rightarrow> ri_boundary_path \<Rightarrow> ri_role \<Rightarrow> bool" where
  RSHere: "ri_role_public P i r n \<Longrightarrow> ri_role_public P j s n \<Longrightarrow>
    ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s"
| RSLeft: "ri_role_shared P i r j s \<Longrightarrow> ri_role_shared (RIPPar P Q) (RIBLeft # i) r (RIBLeft # j) s"
| RSRight: "ri_role_shared Q i r j s \<Longrightarrow> ri_role_shared (RIPPar P Q) (RIBRight # i) r (RIBRight # j) s"
| RSNew: "ri_role_shared P i r j s \<Longrightarrow> ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s"

lemma ri_role_shared_perm:
  assumes h: "ri_role_shared P i r j s"
  shows "ri_role_shared (p \<bullet> P) i r j s"
  using h
proof (induction rule: ri_role_shared.induct)
  case RSHere
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_role_shared.RSHere, rule ri_role_public_perm, fact RSHere.hyps(1), rule ri_role_public_perm, fact RSHere.hyps(2))
next
  case RSLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_role_shared.RSLeft, fact RSLeft.IH)
next
  case RSRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_role_shared.RSRight, fact RSRight.IH)
next
  case RSNew
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_role_shared.RSNew, fact RSNew.IH)
qed

lemma ri_role_shared_new_raw:
  assumes h: "ri_role_shared S i r j s"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q u v. S = RIPNew b L Q \<and> i = RIBBody # u \<and> j = RIBBody # v \<and>
      (ri_role_shared Q u r v s \<or> (ri_role_public Q u r b \<and> ri_role_public Q v s b)))"
  using h
proof (induction rule: ri_role_shared.induct)
  case (RSHere P i r n j s K)
  have owner_choice: "ri_role_shared P i r j s \<or>
      (ri_role_public P i r n \<and> ri_role_public P j s n)"
  proof (rule disjI2, rule conjI)
    show "ri_role_public P i r n" by (rule RSHere.hyps(1))
    show "ri_role_public P j s n" by (rule RSHere.hyps(2))
  qed
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and> RIBBody # j = RIBBody # j \<and>
      (ri_role_shared P i r j s \<or>
       (ri_role_public P i r n \<and> ri_role_public P j s n))"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, rule refl, rule owner_choice)
  show ?case
    using chosen by blast
next
  case RSLeft show ?case by (simp add: ri_proc.eq_iff)
next
  case RSRight show ?case by (simp add: ri_proc.eq_iff)
next
  case (RSNew P i r j s n K)
  have owner_choice: "ri_role_shared P i r j s \<or>
      (ri_role_public P i r n \<and> ri_role_public P j s n)"
    by (rule disjI1, rule RSNew.hyps(1))
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and> RIBBody # j = RIBBody # j \<and>
      (ri_role_shared P i r j s \<or>
       (ri_role_public P i r n \<and> ri_role_public P j s n))"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, rule refl, rule owner_choice)
  show ?case
    using chosen by blast
qed

lemma ri_role_shared_new:
  "ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s \<longleftrightarrow>
    ri_role_shared P i r j s \<or> (ri_role_public P i r n \<and> ri_role_public P j s n)"
proof
  assume h: "ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s"
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q"
    by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q u v. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # u \<and> RIBBody # j = RIBBody # v \<and>
    (ri_role_shared Q u r v s \<or> (ri_role_public Q u r b \<and> ri_role_public Q v s b))"
    by (rule mp, rule ri_role_shared_new_raw, fact h, fact shape)
  from raw obtain b L Q u v where eq: "RIPNew n K P = RIPNew b L Q"
    and iu: "RIBBody # i = RIBBody # u" and jv: "RIBBody # j = RIBBody # v"
    and alt: "ri_role_shared Q u r v s \<or> (ri_role_public Q u r b \<and> ri_role_public Q v s b)"
    by (elim exE conjE)
  have ui: "u = i" using iu by simp
  have vj: "v = j" using jv by simp
  note at = alt[unfolded ui vj]
  show "ri_role_shared P i r j s \<or> (ri_role_public P i r n \<and> ri_role_public P j s n)"
  proof (cases "n = b")
    case True
    have body: "P = Q" using eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    show ?thesis unfolding body True by (fact at)
  next
    case False
    have fr: "atom n \<sharp> RIPNew n K P" by (simp add: fresh_def ri_proc_supp_new)
    have fr': "atom n \<sharp> RIPNew b L Q" by (fact fr[unfolded eq])
    have fq: "atom n \<sharp> Q" using fr' False by (auto simp: fresh_def ri_proc_supp_new)
    let ?p = "(atom b \<rightleftharpoons> atom n)"
    have alpha: "RIPNew b L Q = RIPNew n L (?p \<bullet> Q)" by (rule ri_proc_new_alpha, fact fq)
    have same: "RIPNew n K P = RIPNew n L (?p \<bullet> Q)" by (rule trans, fact eq, fact alpha)
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have name: "?p \<bullet> b = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    from at show ?thesis
    proof (rule disjE)
      assume q: "ri_role_shared Q i r j s"
      have moved: "ri_role_shared (?p \<bullet> Q) i r j s" by (rule ri_role_shared_perm, fact q)
      show ?thesis by (rule disjI1, fact moved[unfolded body])
    next
      assume q: "ri_role_public Q i r b \<and> ri_role_public Q j s b"
      have l: "ri_role_public (?p \<bullet> Q) i r (?p \<bullet> b)" by (rule ri_role_public_perm, fact q[THEN conjunct1])
      have rr: "ri_role_public (?p \<bullet> Q) j s (?p \<bullet> b)" by (rule ri_role_public_perm, fact q[THEN conjunct2])
      show ?thesis by (rule disjI2, rule conjI, fact l[unfolded body name], fact rr[unfolded body name])
    qed
  qed
next
  assume h: "ri_role_shared P i r j s \<or> (ri_role_public P i r n \<and> ri_role_public P j s n)"
  from h show "ri_role_shared (RIPNew n K P) (RIBBody # i) r (RIBBody # j) s"
  proof (rule disjE)
    assume q: "ri_role_shared P i r j s"
    show ?thesis by (rule ri_role_shared.RSNew, fact q)
  next
    assume q: "ri_role_public P i r n \<and> ri_role_public P j s n"
    show ?thesis by (rule ri_role_shared.RSHere, fact q[THEN conjunct1], fact q[THEN conjunct2])
  qed
qed

lemma ri_role_shared_left [simp]:
  "ri_role_shared (RIPPar P Q) (RIBLeft # i) r (RIBLeft # j) s \<longleftrightarrow> ri_role_shared P i r j s"
  by (auto elim: ri_role_shared.cases intro: ri_role_shared.RSLeft simp: ri_proc.eq_iff)
lemma ri_role_shared_right [simp]:
  "ri_role_shared (RIPPar P Q) (RIBRight # i) r (RIBRight # j) s \<longleftrightarrow> ri_role_shared Q i r j s"
  by (auto elim: ri_role_shared.cases intro: ri_role_shared.RSRight simp: ri_proc.eq_iff)
lemma ri_role_shared_lr [simp]:
  "\<not> ri_role_shared (RIPPar P Q) (RIBLeft # i) r (RIBRight # j) s"
  by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
lemma ri_role_shared_rl [simp]:
  "\<not> ri_role_shared (RIPPar P Q) (RIBRight # i) r (RIBLeft # j) s"
  by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
lemma ri_role_shared_out [simp]:
  "\<not> ri_role_shared (RIPVOut a v :: 'd::fs ri_proc) i r j s"
  by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
lemma ri_role_shared_in [simp]:
  "\<not> ri_role_shared (RIPVIn e x P) i r j s"
  by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)


text \<open>Regression: a single restriction enclosing both uses really
  shares an owner, whereas two restrictions in distinct branches do
  not, even if their displayed names and kinds coincide.\<close>
lemma ri_role_shared_one_owner:
  fixes K :: "'d::fs ri_kind" and P :: "'d ri_proc"
  shows "ri_role_shared (RIPNew a K (RIPPar (RIPVOut a v) (RIPVIn (RILeaf a) x P)))
    [RIBBody,RIBLeft] [] [RIBBody,RIBRight] []"
  by (simp add: ri_role_shared_new)

lemma ri_role_shared_distinct_owners:
  fixes K :: "'d::fs ri_kind" and P :: "'d ri_proc"
  shows "\<not> ri_role_shared (RIPPar (RIPNew a K (RIPVOut a v)) (RIPNew a K (RIPVIn (RILeaf a) x P)))
    [RIBLeft,RIBBody] [] [RIBRight,RIBBody] []"
  by (rule ri_role_shared_lr)


section \<open>Causal Role Route\<close>

(* Source theory: RI_Causal_Role_Route (v1.1.0). Original body follows. *)

lemma ri_causal_role_route_prefix_mem [simp]:
  "(i,j) \<in> ri_route_prefix xs ys M \<longleftrightarrow>
    (\<exists>u v. (u,v) \<in> M \<and> i = xs @ u \<and> j = ys @ v)"
  unfolding ri_route_prefix_def by auto

lemma ri_causal_role_route_id_mem [simp]:
  "(i,j) \<in> ri_route_id A \<longleftrightarrow> i = j \<and> i \<in> A"
  unfolding ri_route_id_def by auto

text \<open>For each actual route pair every communication role keeps its
  public subject. The statement applies to all seven tags; the other
  five have no communication roles. In particular SCExtr cannot move
  a use of the extruded private name from the left branch to the right.\<close>
lemma ri_sc_role_public:
  assumes sc: "ri_sc_route G T P Q c M" and pair: "(i,j) \<in> ri_prefix_route t c"
  shows "ri_role_public P i u a \<longleftrightarrow> ri_role_public Q j u a"
  using sc pair
proof (induction arbitrary: i j t u a rule: ri_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems by (simp add: ri_prefix_route.simps)
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems obtain b where l: "(i,b) \<in> ri_prefix_route t c1" and rr: "(b,j) \<in> ri_prefix_route t c2"
    by (auto simp only: ri_prefix_route.simps(3) ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_role_public P i u a \<longleftrightarrow> ri_role_public Q b u a"
    by (rule SCTrans.IH(1), fact l)
  have e2: "ri_role_public Q b u a \<longleftrightarrow> ri_role_public R j u a"
    by (rule SCTrans.IH(2), fact rr)
  show ?case by (rule trans, fact e1, fact e2)
next
  case SCParUnit
  show ?case using SCParUnit.prems by auto
next
  case SCParComm
  show ?case using SCParComm.prems by auto
next
  case SCParAssoc
  show ?case using SCParAssoc.prems by auto
next
  case SCNewUnit
  show ?case using SCNewUnit.prems by simp
next
  case SCNewComm
  show ?case using SCNewComm.prems by (auto simp: ri_role_public_new)
next
  case SCExtr
  note no = ri_role_public_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems by (auto simp: ri_role_public_new no)
next
  case SCAlgOut
  show ?case using SCAlgOut.prems by auto
next
  case SCAlgNGuard
  show ?case using SCAlgNGuard.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCAlgVGuard
  show ?case using SCAlgVGuard.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case using SCRep.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCNew
  show ?case using SCNew.prems SCNew.IH by (auto simp: ri_role_public_new)
next
  case SCNIn
  show ?case using SCNIn.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCVIn
  show ?case using SCVIn.prems by auto
next
  case SCNGuard
  show ?case using SCNGuard.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
next
  case SCVGuard
  show ?case using SCVGuard.prems by (auto elim: ri_role_public.cases simp: ri_proc.eq_iff)
qed

text \<open>The SAME certificate preserves the private-owner sharing
  relation on two role uses, even if they have different tags or belong
  to different input roles at one address. This is a bilateral invariant;
  it is stronger than preserving the number of live owners. NewComm
  exchanges the two disjuncts for binding at the adjacent frames. Extr
  uses the original freshness premise to exclude cross-branch binding.
  No congruence or owner extraction is selected independently.\<close>
theorem ri_sc_role_shared:
  assumes sc: "ri_sc_route G T P Q c M"
    and first: "(i,j) \<in> ri_prefix_route t c"
    and second: "(l,m) \<in> ri_prefix_route z c"
  shows "ri_role_shared P i u l v \<longleftrightarrow> ri_role_shared Q j u m v"
  using sc first second
proof (induction arbitrary: i j l m t z u v rule: ri_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems by simp
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems(1) obtain b where l1: "(i,b) \<in> ri_prefix_route t c1" and r1: "(b,j) \<in> ri_prefix_route t c2"
    by (auto simp only: ri_prefix_route.simps(3) ri_route_comp_def mem_Collect_eq prod.inject)
  from SCTrans.prems(2) obtain h where l2: "(l,h) \<in> ri_prefix_route z c1" and r2: "(h,m) \<in> ri_prefix_route z c2"
    by (auto simp only: ri_prefix_route.simps(3) ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_role_shared P i u l v \<longleftrightarrow> ri_role_shared Q b u h v"
    by (rule SCTrans.IH(1), fact l1, fact l2)
  have e2: "ri_role_shared Q b u h v \<longleftrightarrow> ri_role_shared R j u m v"
    by (rule SCTrans.IH(2), fact r1, fact r2)
  show ?case by (rule trans, fact e1, fact e2)
next
  case SCParUnit
  show ?case using SCParUnit.prems by auto
next
  case SCParComm
  show ?case using SCParComm.prems by auto
next
  case SCParAssoc
  show ?case using SCParAssoc.prems by auto
next
  case SCNewUnit
  show ?case using SCNewUnit.prems by simp
next
  case SCNewComm
  show ?case using SCNewComm.prems
    by (auto simp: ri_role_shared_new ri_role_public_new)
next
  case SCExtr
  note no = ri_role_public_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems
    by (auto simp: ri_role_shared_new ri_role_public_new no)
next
  case SCAlgOut
  show ?case by simp
next
  case SCAlgNGuard
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCAlgVGuard
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCNew
  note pub = ri_sc_role_public[OF SCNew.hyps(4)]
  show ?case using SCNew.prems SCNew.IH pub
    by (auto simp: ri_role_shared_new)
next
  case SCNIn
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCVIn
  show ?case by simp
next
  case SCNGuard
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
next
  case SCVGuard
  show ?case by (auto elim: ri_role_shared.cases simp: ri_proc.eq_iff)
qed

text \<open>In particular two uses in opposite operands of a parallel
  source cannot become uses of one private restriction by SC alone.\<close>
lemma ri_causal_cross_owner_exclusion:
  assumes sc: "ri_sc_route G T (RIPPar F P) Q c M"
    and left_at: "(RIBLeft # i,j) \<in> ri_prefix_route t c"
    and right_at: "(RIBRight # l,m) \<in> ri_prefix_route z c"
  shows "\<not> ri_role_shared Q j u m v"
proof -
  have eq: "ri_role_shared (RIPPar F P) (RIBLeft # i) u (RIBRight # l) v \<longleftrightarrow>
      ri_role_shared Q j u m v"
    by (rule ri_sc_role_shared, fact sc, fact left_at, fact right_at)
  show ?thesis using eq by simp
qed


section \<open>Causal Private Boundary\<close>

(* Source theory: RI_Causal_Private_Boundary (v1.1.0). Original body follows. *)

lemma ri_role_public_plug:
  assumes at: "ri_role_public P i u a" and absent: "a \<notin> ri_boundary_binders C"
  shows "ri_role_public (ri_act_plug C P) (ri_active_address C @ i) u a"
  using absent
proof (induction C)
  case Nil
  show ?case by (simp only: ri_act_plug.simps ri_active_address.simps append_Nil, fact at)
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL S)
    have no: "a \<notin> ri_boundary_binders C" by (fact Cons.prems[unfolded RIAParL ri_boundary_binders.simps])
    have q: "ri_role_public (ri_act_plug C P) (ri_active_address C @ i) u a" by (rule Cons.IH, fact no)
    show ?thesis by (simp only: RIAParL ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_public.RPLeft, fact q)
  next
    case (RIAParR S)
    have no: "a \<notin> ri_boundary_binders C" by (fact Cons.prems[unfolded RIAParR ri_boundary_binders.simps])
    have q: "ri_role_public (ri_act_plug C P) (ri_active_address C @ i) u a" by (rule Cons.IH, fact no)
    show ?thesis by (simp only: RIAParR ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_public.RPRight, fact q)
  next
    case (RIANew n K)
    have no: "a \<notin> ri_boundary_binders C" and ne: "a \<noteq> n"
      using Cons.prems unfolding RIANew ri_boundary_binders.simps by auto
    have q: "ri_role_public (ri_act_plug C P) (ri_active_address C @ i) u a" by (rule Cons.IH, fact no)
    show ?thesis by (simp only: RIANew ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_public.RPNew, fact q, fact ne)
  qed
qed

lemma ri_role_shared_plug:
  assumes at: "ri_role_shared P i u j v"
  shows "ri_role_shared (ri_act_plug C P) (ri_active_address C @ i) u (ri_active_address C @ j) v"
proof (induction C)
  case Nil
  show ?case by (simp only: ri_act_plug.simps ri_active_address.simps append_Nil, fact at)
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL S)
    show ?thesis by (simp only: RIAParL ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_shared.RSLeft, fact Cons.IH)
  next
    case (RIAParR S)
    show ?thesis by (simp only: RIAParR ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_shared.RSRight, fact Cons.IH)
  next
    case (RIANew n K)
    show ?thesis by (simp only: RIANew ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_shared.RSNew, fact Cons.IH)
  qed
qed

text \<open>Two public uses of the same name in a hole have the same
  private owner in the whole process if the active context binds that
  name. The innermost such frame is used. No premise of a common owner
  is imposed on the source components of the reduction.\<close>
lemma ri_role_bind_pair:
  assumes left_at: "ri_role_public P i u a" and right_at: "ri_role_public P j v a"
    and bound: "a \<in> ri_boundary_binders C"
  shows "ri_role_shared (ri_act_plug C P) (ri_active_address C @ i) u (ri_active_address C @ j) v"
  using bound
proof (induction C)
  case Nil
  show ?case using Nil.prems by simp
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL S)
    have b: "a \<in> ri_boundary_binders C" by (fact Cons.prems[unfolded RIAParL ri_boundary_binders.simps])
    have q: "ri_role_shared (ri_act_plug C P) (ri_active_address C @ i) u (ri_active_address C @ j) v"
      by (rule Cons.IH, fact b)
    show ?thesis by (simp only: RIAParL ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_shared.RSLeft, fact q)
  next
    case (RIAParR S)
    have b: "a \<in> ri_boundary_binders C" by (fact Cons.prems[unfolded RIAParR ri_boundary_binders.simps])
    have q: "ri_role_shared (ri_act_plug C P) (ri_active_address C @ i) u (ri_active_address C @ j) v"
      by (rule Cons.IH, fact b)
    show ?thesis by (simp only: RIAParR ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_shared.RSRight, fact q)
  next
    case (RIANew n K)
    show ?thesis
    proof (cases "a \<in> ri_boundary_binders C")
      case True
      have q: "ri_role_shared (ri_act_plug C P) (ri_active_address C @ i) u (ri_active_address C @ j) v"
        by (rule Cons.IH, fact True)
      show ?thesis by (simp only: RIANew ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_shared.RSNew, fact q)
    next
      case False
      have eq: "a = n" using Cons.prems False unfolding RIANew ri_boundary_binders.simps by simp
      have l: "ri_role_public (ri_act_plug C P) (ri_active_address C @ i) u n"
        by (rule ri_role_public_plug, fact left_at[unfolded eq], fact False[unfolded eq])
      have rr: "ri_role_public (ri_act_plug C P) (ri_active_address C @ j) v n"
        by (rule ri_role_public_plug, fact right_at[unfolded eq], fact False[unfolded eq])
      show ?thesis by (simp only: RIANew ri_act_plug.simps ri_active_address.simps append_Cons, rule ri_role_shared.RSHere, fact l, fact rr)
    qed
  qed
qed

lemma ri_role_provider_at:
  fixes rs :: "ri_role set list" and v :: "ri_role set \<Rightarrow> ri_value_expression"
  assumes at: "n < length rs"
  shows "ri_role_public (ri_provider_list e v rs :: 'd::fs ri_proc) (ri_provider_address n) [] (ri_rho e (rs ! n))"
  using at
proof (induction rs arbitrary: n)
  case Nil
  show ?case using Nil.prems by simp
next
  case (Cons z zs)
  show ?case
  proof (cases n)
    case 0
    show ?thesis by (simp only: 0 ri_provider_address.simps ri_provider_list.simps nth_Cons_0, rule ri_role_public.RPLeft, rule ri_role_public.RPOut)
  next
    case (Suc m)
    have lt: "m < length zs" using Cons.prems unfolding Suc by simp
    have q: "ri_role_public (ri_provider_list e v zs :: 'd ri_proc) (ri_provider_address m) [] (ri_rho e (zs ! m))"
      by (rule Cons.IH, fact lt)
    show ?thesis by (simp only: Suc ri_provider_address.simps ri_provider_list.simps nth_Cons_Suc, rule ri_role_public.RPRight, fact q)
  qed
qed

text \<open>Source provenance for an actual V-Sync: a role of the input
  and its actual resource provider have the same public subject, or
  share the same live private restriction, already in the original
  process. The resource index is fixed by the actual enumeration.\<close>
theorem ri_record_vsync_role_owner:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T X Y r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and role: "u \<in> ri_roles e" and idx: "n < length rs"
    and resource: "rs ! n = ri_mu k e u"
  shows "if ri_incidence e u \<in> ri_boundary_binders (ri_red_path r) then
      ri_role_shared X (ri_record_prefix_origin r RITagVIn [RIBRight]) u
        (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)) []
    else ri_role_public X (ri_record_prefix_origin r RITagVIn [RIBRight]) u (ri_incidence e u) \<and>
      ri_role_public X (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)) [] (ri_incidence e u)"
proof -
  let ?C = "ri_red_path r"
  let ?a = "ri_incidence e u"
  let ?i = "ri_record_prefix_origin r RITagVIn [RIBRight]"
  let ?j = "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)"
  let ?li = "ri_active_address ?C @ [RIBRight]"
  let ?lj = "ri_active_address ?C @ ri_boundary_slot n"
  let ?Packet = "ri_provider_list e v rs :: 'd ri_proc"
  let ?I = "RIPVIn e x A"
  from ri_red_cert_joint_normalize_fixed_leaf[OF red leaf] obtain c d where
    prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)"
    and pre: "ri_sc_route G T X (ri_act_plug ?C L) c (ri_red_pre_route r)"
    and pa: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r"
    by (elim exE conjE)
  have src: "L = RIPPar ?Packet ?I" by (rule ri_prim_cert_vsync_data[THEN conjunct1], fact prim)
  have i_slot: "(RITagVIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by simp
  have j_slot: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
  proof -
    have mem: "n \<in> set [0..<length rs]" using idx by simp
    have im: "(RITagVOut,ri_boundary_slot n) \<in> (\<lambda>z. (RITagVOut,ri_boundary_slot z)) ` set [0..<length rs]"
      by (rule imageI, fact mem)
    show ?thesis by (simp only: ri_primitive_slots.simps set_append set_map, rule UnI1, fact im)
  qed
  have ip: "(?i,?li) \<in> ri_red_prefix_pre RITagVIn r"
    by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact i_slot)
  have jp: "(?j,?lj) \<in> ri_red_prefix_pre RITagVOut r"
    by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact j_slot)
  have pi: "(?i,?li) \<in> ri_prefix_route RITagVIn c" by (fact ip[folded pa[THEN spec, where x=RITagVIn]])
  have pj: "(?j,?lj) \<in> ri_prefix_route RITagVOut c" by (fact jp[folded pa[THEN spec, where x=RITagVOut]])
  have receiver: "ri_role_public (RIPPar ?Packet ?I) [RIBRight] u ?a"
    by (rule ri_role_public.RPRight, rule ri_role_public.RPIn, fact role)
  have name: "ri_rho e (rs ! n) = ?a" unfolding resource by (rule ri_rho_mu, fact role)
  have provider0: "ri_role_public ?Packet (ri_provider_address n) [] (ri_rho e (rs ! n))"
    by (rule ri_role_provider_at, fact idx)
  have provider: "ri_role_public (RIPPar ?Packet ?I) (ri_boundary_slot n) [] ?a"
    unfolding ri_boundary_slot_def by (rule ri_role_public.RPLeft, fact provider0[unfolded name])
  show ?thesis
  proof (cases "?a \<in> ri_boundary_binders ?C")
    case True
    have local_at: "ri_role_shared (ri_act_plug ?C (RIPPar ?Packet ?I)) ?li u ?lj []"
      by (rule ri_role_bind_pair, fact receiver, fact provider, fact True)
    have shared: "ri_role_shared X ?i u ?j [] \<longleftrightarrow> ri_role_shared (ri_act_plug ?C L) ?li u ?lj []"
      by (rule ri_sc_role_shared, fact pre, fact pi, fact pj)
    have source_at: "ri_role_shared X ?i u ?j []" by (rule shared[THEN iffD2], fact local_at[folded src])
    show ?thesis by (simp only: True if_True, fact source_at)
  next
    case False
    have lv: "ri_role_public (ri_act_plug ?C (RIPPar ?Packet ?I)) ?li u ?a"
      by (rule ri_role_public_plug, fact receiver, fact False)
    have rv: "ri_role_public (ri_act_plug ?C (RIPPar ?Packet ?I)) ?lj [] ?a"
      by (rule ri_role_public_plug, fact provider, fact False)
    have le: "ri_role_public X ?i u ?a \<longleftrightarrow> ri_role_public (ri_act_plug ?C L) ?li u ?a"
      by (rule ri_sc_role_public, fact pre, fact pi)
    have re: "ri_role_public X ?j [] ?a \<longleftrightarrow> ri_role_public (ri_act_plug ?C L) ?lj [] ?a"
      by (rule ri_sc_role_public, fact pre, fact pj)
    have l: "ri_role_public X ?i u ?a" by (rule le[THEN iffD2], fact lv[folded src])
    have rr: "ri_role_public X ?j [] ?a" by (rule re[THEN iffD2], fact rv[folded src])
    show ?thesis by (simp only: False if_False, rule conjI, fact l, fact rr)
  qed
qed

text \<open>The difficult mixed V-Sync restriction is not a hypothesis
  about exposed packets. It follows from the actual source boundary:
  a receiver and one of its providers on opposite sides must use a
  PUBLIC subject at that boundary. In particular private owners cannot
  be invented by the pre-SC. Applies to either resource discipline.\<close>
theorem ri_cpar_vsync_cross_role_public:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and role: "u \<in> ri_roles e" and idx: "n < length rs"
    and resource: "rs ! n = ri_mu k e u"
    and opposite: "(\<exists>i j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j) \<or>
      (\<exists>i j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j)"
  shows "ri_incidence e u \<notin> ri_boundary_binders (ri_red_path r)"
    and "ri_incidence e u \<in> dom G"
    and "ri_role_public (RIPPar F P) (ri_record_prefix_origin r RITagVIn [RIBRight]) u (ri_incidence e u) \<and>
      ri_role_public (RIPPar F P) (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)) [] (ri_incidence e u)"
proof -
  let ?a = "ri_incidence e u"
  let ?i = "ri_record_prefix_origin r RITagVIn [RIBRight]"
  let ?j = "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)"
  note data = ri_record_vsync_role_owner[OF red leaf role idx resource]
  have no: "\<not> ri_role_shared (RIPPar F P) ?i u ?j []" using opposite by auto
  show absent: "?a \<notin> ri_boundary_binders (ri_red_path r)"
  proof
    assume at: "?a \<in> ri_boundary_binders (ri_red_path r)"
    have bad: "ri_role_shared (RIPPar F P) ?i u ?j []" using data by (simp only: at if_True)
    from no bad show False by (rule notE)
  qed
  have pub: "ri_role_public (RIPPar F P) ?i u ?a \<and> ri_role_public (RIPPar F P) ?j [] ?a"
    using data by (simp only: absent if_False)
  have wf: "ri_proc_wf G T (RIPPar F P)" by (rule ri_red_typed[THEN conjunct1], rule ri_red_cert_forget, fact red)
  have names: "?a \<in> ri_proc_names (RIPPar F P)" by (rule ri_role_public_names, fact pub[THEN conjunct1])
  have sub: "ri_proc_names (RIPPar F P) \<subseteq> dom G" by (rule ri_proc_wf_names, fact wf)
  show "?a \<in> dom G" by (rule subsetD, fact sub, fact names)
  show "ri_role_public (RIPPar F P) ?i u ?a \<and> ri_role_public (RIPPar F P) ?j [] ?a" by (fact pub)
qed


section \<open>Causal Cross Provider Packet\<close>

(* Source theory: RI_Causal_Cross_Provider_Packet (v1.1.0). Original body follows. *)

text \<open>Bridge from the role-indexed ownership invariant to the
  previously verified positional public-output extraction. The value
  is existential here; it is the value at the actual source address.\<close>
lemma ri_role_public_value_output:
  assumes use_at: "ri_role_public P i u a" and pos: "i \<in> ri_prefix_positions RITagVOut P"
  shows "\<exists>v. ri_public_output_at P i a v"
  using use_at pos
proof (induction rule: ri_role_public.induct)
  case (RPOut a v)
  show ?case by (rule exI[where x=v], rule ri_public_output_at.POOut)
next
  case RPIn
  show ?case using RPIn.prems by simp
next
  case (RPLeft P i r a Q)
  have at: "i \<in> ri_prefix_positions RITagVOut P"
    using RPLeft.prems unfolding ri_prefix_positions_par ri_path_prefix_def by auto
  from RPLeft.IH[OF at] obtain v where q: "ri_public_output_at P i a v" by (elim exE)
  show ?case by (rule exI[where x=v], rule ri_public_output_at.POLeft, fact q)
next
  case (RPRight Q i r a P)
  have at: "i \<in> ri_prefix_positions RITagVOut Q"
    using RPRight.prems unfolding ri_prefix_positions_par ri_path_prefix_def by auto
  from RPRight.IH[OF at] obtain v where q: "ri_public_output_at Q i a v" by (elim exE)
  show ?case by (rule exI[where x=v], rule ri_public_output_at.PORight, fact q)
next
  case (RPNew P i r a n K)
  have at: "i \<in> ri_prefix_positions RITagVOut P"
    using RPNew.prems unfolding ri_prefix_positions_new ri_path_prefix_def by auto
  from RPNew.IH[OF at] obtain v where q: "ri_public_output_at P i a v" by (elim exE)
  show ?case by (rule exI[where x=v], rule ri_public_output_at.PONew, fact q, fact RPNew.hyps(2))
qed

lemma ri_record_vsync_provider_role_exists:
  assumes red: "ri_red_cert k G T X Y r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "n < length rs"
  shows "\<exists>u. u \<in> ri_roles e \<and> rs ! n = ri_mu k e u"
proof -
  from ri_red_cert_joint_normalize_fixed_leaf[OF red leaf] obtain c d where
    prim: "ri_prim_cert k H U L R (RIBPVSync e D x A W rs v)" by (elim exE conjE)
  have en: "ri_provider_enum k e rs" by (rule ri_prim_cert_vsync_data[THEN conjunct2, THEN conjunct2, THEN conjunct1], fact prim)
  have eq: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by (rule conjunct2)
  have member: "rs ! n \<in> set rs" by (rule nth_mem, fact idx)
  have im: "rs ! n \<in> ri_mu k e ` ri_roles e" by (fact member[unfolded eq, folded ri_mu_image])
  from im obtain u where at: "u \<in> ri_roles e" and eq_u: "rs ! n = ri_mu k e u" by (elim imageE)
  show ?thesis by (rule exI[where x=u], rule conjI, fact at, fact eq_u)
qed

text \<open>For a receiver in the right operand every actual provider
  whose origin is in the left operand is public there. There is no
  separate public-packet premise and no comparison of provider labels
  to choose the occurrence.\<close>
lemma ri_cpar_vsync_cross_provider_left:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "n < length rs"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and prov: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j"
  shows "\<exists>w. ri_public_output_at F j (ri_rho e (rs ! n)) w"
proof -
  from ri_record_vsync_provider_role_exists[OF red leaf idx] obtain u where
    role_at: "u \<in> ri_roles e" and resource: "rs ! n = ri_mu k e u" by (elim exE conjE)
  have opposite: "(\<exists>i j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j) \<or>
      (\<exists>i j. ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i \<and>
      ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j)"
    by (rule disjI2, rule exI[where x=i], rule exI[where x=j], rule conjI, fact recv, fact prov)
  have pair: "ri_role_public (RIPPar F P) (ri_record_prefix_origin r RITagVIn [RIBRight]) u (ri_incidence e u) \<and>
      ri_role_public (RIPPar F P) (ri_record_prefix_origin r RITagVOut (ri_boundary_slot n)) [] (ri_incidence e u)"
    by (rule ri_cpar_vsync_cross_role_public(3), fact red, fact leaf, fact role_at, fact idx, fact resource, fact opposite)
  have name: "ri_rho e (rs ! n) = ri_incidence e u" unfolding resource by (rule ri_rho_mu, fact role_at)
  have use_at: "ri_role_public F j [] (ri_rho e (rs ! n))"
    using pair[THEN conjunct2] by (simp only: prov ri_role_public_left name)
  have sel: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
    using idx by auto
  have at: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) \<in> ri_prefix_positions RITagVOut (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact sel)
  have local_at: "j \<in> ri_prefix_positions RITagVOut F"
    using at unfolding prov ri_prefix_positions_par ri_path_prefix_def by auto
  show ?thesis by (rule ri_role_public_value_output, fact use_at, fact local_at)
qed

text \<open>Discharge precisely the public-at premise of
  ri_cpar_record_vsync_public_left_packet from RI6c25. Arbitrary subsets
  of the fixed provider enumeration are allowed.\<close>
theorem ri_cpar_vsync_left_public_automatic:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) Y r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>n\<in>set js. n < length rs"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
  shows "\<forall>j\<in>set (ri_cpar_left_paths (ri_cpar_vsync_sources r js)). \<exists>a w. ri_public_output_at F j a w"
proof (intro ballI)
  fix j assume mem: "j \<in> set (ri_cpar_left_paths (ri_cpar_vsync_sources r js))"
  from mem obtain p where p: "p \<in> set (ri_cpar_vsync_sources r js)" and hd: "hd p = RIBLeft" and tl: "j = tl p"
    unfolding ri_cpar_left_paths_def by auto
  from p obtain n where n: "n \<in> set js" and peq: "p = ri_route_at (converse (ri_red_pre_route r)) (ri_vsync_slot (ri_red_path r) n)"
    unfolding ri_cpar_vsync_sources_def ri_cpar_vsync_slots_def by auto
  have lt: "n < length rs" by (rule bspec, fact idx, fact n)
  have origin: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = p"
    by (rule trans, rule ri_record_provider_origin_exact, fact red, rule peq[symmetric])
  have sel: "(RITagVOut,ri_boundary_slot n) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" using lt by auto
  have at: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) \<in> ri_prefix_positions RITagVOut (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact sel)
  have nz: "p \<noteq> []" using at unfolding origin ri_prefix_positions_par ri_path_prefix_def by auto
  have eq: "p = RIBLeft # j"
  proof (cases p)
    case Nil
    have bad: "p = []" by (fact Nil)
    from nz bad show ?thesis by (rule notE)
  next
    case (Cons a ps)
    have h: "a = RIBLeft" using hd unfolding Cons by simp
    have t: "j = ps" using tl unfolding Cons by simp
    show ?thesis unfolding Cons h t by (rule refl)
  qed
  have prov: "ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBLeft # j" by (rule trans, fact origin, fact eq)
  from ri_cpar_vsync_cross_provider_left[OF red leaf lt recv prov] obtain w where out_at: "ri_public_output_at F j (ri_rho e (rs ! n)) w" by (elim exE)
  show "\<exists>a w. ri_public_output_at F j a w" by (rule exI[where x="ri_rho e (rs ! n)"], rule exI[where x=w], fact out_at)
qed


theorem ri_cpar_record_vsync_left_packet_from_receiver:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,R,RIBPVSync e D x A W rs v)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct js"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
  shows "\<exists>F0 P0 Z d q es.
    ri_boundary_cuts G T F (ri_cpar_left_paths (ri_cpar_vsync_sources r js)) F0 \<and>
    ri_boundary_cuts G T P (ri_cpar_right_paths (ri_cpar_vsync_sources r js)) P0 \<and>
    ri_boundary_cuts G T (ri_act_plug (ri_red_path r) L) (ri_cpar_vsync_slots r js) Z \<and>
    ri_sc_route G T (RIPPar F0 P0) Z d (ri_red_pre_route r - set (ri_cpar_vsync_pairs r js)) \<and>
    ri_sc G T Z (ri_act_plug (ri_red_path r)
      (RIPPar (RIPVIn e x A) (ri_provider_list e v (filter (\<lambda>a. a \<notin> set (map ((!) rs) js)) rs)))) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    map fst es = ri_cpar_left_paths (ri_cpar_vsync_sources r js) \<and>
    (\<forall>entry\<in>set es. ri_public_output_at F (fst entry) (fst (snd entry)) (snd (snd entry))) \<and>
    ri_sc G T F (RIPPar (ri_test_list (\<lambda>entry. RIPVOut (fst (snd entry)) (snd (snd entry))) es) F0)"
proof -
  have public_at: "\<forall>j\<in>set (ri_cpar_left_paths (ri_cpar_vsync_sources r js)). \<exists>a w. ri_public_output_at F j a w"
    by (rule ri_cpar_vsync_left_public_automatic, fact red, fact leaf, fact idx, fact recv)
  show ?thesis by (rule ri_cpar_record_vsync_public_left_packet, fact red, fact leaf, fact idx, fact dis, fact public_at)
qed

end
