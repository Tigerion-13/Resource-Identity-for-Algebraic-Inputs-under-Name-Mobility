theory RI_Causal_Tau_Cases
  imports RI_Causal_Actual_VSync
begin

section \<open>Causal Internal Primitive\<close>

(* Source theory: RI_Causal_Internal_Primitive (v1.1.0). Original body follows. *)

text \<open>All primitives preserve the inclusion of free names in the
  complete redex. In particular a name received by N-Com is already
  present in its actual name-output, even if the continuation uses it
  several times. This is not an injectivity assumption on substitution.\<close>
lemma ri_causal_prim_names_subset:
  assumes h: "ri_prim k G T P Q"
  shows "ri_proc_names Q \<subseteq> ri_proc_names P"
  using h
proof (induction rule: ri_prim.induct)
  case (NCom G a m K n T P Q k)
  have sub: "ri_proc_names Q \<subseteq> (id(n := m)) ` ri_proc_names P"
    by (rule ri_causal_subst_names_subset, fact NCom.hyps(4))
  show ?case
  proof (rule subsetI)
    fix b assume b: "b \<in> ri_proc_names Q"
    have im: "b \<in> (id(n := m)) ` ri_proc_names P" by (rule subsetD, fact sub, fact b)
    from im obtain u where u: "u \<in> ri_proc_names P" and eq: "b = (id(n := m)) u" by (elim imageE)
    show "b \<in> ri_proc_names (RIPPar (RIPNOut a m) (RIPNIn a n K P))"
    proof (cases "u = n")
      case True
      have bm: "b = m" using eq True by simp
      show ?thesis unfolding bm ri_names_par ri_names_nout by simp
    next
      case False
      have bu: "b = u" using eq False by simp
      show ?thesis unfolding bu ri_names_par ri_names_nin using u False by simp
    qed
  qed
next
  case Spawn
  show ?case by (simp add: ri_names_par ri_names_rep)
next
  case NGTrue
  show ?case by (simp add: ri_names_ng)
next
  case NGFalse
  show ?case by (simp add: ri_names_zero)
next
  case VGTrue
  show ?case by (simp add: ri_names_vg)
next
  case VGFalse
  show ?case by (simp add: ri_names_zero)
next
  case (VSync k e rs G T u D x P Q)
  have sub: "ri_proc_names Q \<subseteq> ri_proc_names P"
    using ri_causal_subst_names_subset[OF VSync.hyps(5)] by simp
  show ?case unfolding ri_names_par ri_names_vin using sub by blast
qed

lemma ri_causal_primitive_slots_cover:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes prim: "ri_prim_cert k G T L W p"
  shows "\<forall>i\<in>ri_all_positions L. \<exists>t. (t,i) \<in> set (ri_primitive_slots p)"
  using prim
proof (induction rule: ri_prim_cert.induct)
  case NCom
  show ?case by (simp add: ri_all_positions_par ri_path_prefix_def)
next
  case Spawn
  show ?case by simp
next
  case NGTrue
  show ?case by simp
next
  case NGFalse
  show ?case by simp
next
  case VGTrue
  show ?case by simp
next
  case VGFalse
  show ?case by simp
next
  case (VSync k e rs G T v D x P Q)
  have pos: "ri_all_positions (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)) =
    insert [RIBRight] (ri_boundary_slot ` {n. n < length rs})"
  proof -
    note h = ri_all_vsync_leaf_positions[where C="[] :: ('d ri_proc, 'd ri_kind) ri_act_frame list" and e=e and v=v and rs=rs and x=x and A=P]
    show ?thesis using h by (simp add: ri_path_prefix_def ri_vsync_slot_def)
  qed
  show ?case unfolding pos
  proof (rule ballI)
    fix i assume at: "i \<in> insert [RIBRight] (ri_boundary_slot ` {n. n < length rs})"
    show "\<exists>t. (t,i) \<in> set (ri_primitive_slots (RIBPVSync e D x P Q rs v))"
    proof (cases "i = [RIBRight]")
      case True
      show ?thesis unfolding True by (rule exI[where x=RITagVIn], simp)
    next
      case False
      have im: "i \<in> ri_boundary_slot ` {n. n < length rs}" using at False by simp
      from im obtain n where n: "n < length rs" and eq: "i = ri_boundary_slot n" by auto
      have idx: "n \<in> set [0..<length rs]" using n by simp
      have mem: "(RITagVOut,ri_boundary_slot n) \<in> set (map (\<lambda>j. (RITagVOut,ri_boundary_slot j)) [0..<length rs])"
        by (simp only: set_map, rule imageI, fact idx)
      show ?thesis unfolding eq by (rule exI[where x=RITagVOut], use mem in simp)
    qed
  qed
qed

text \<open>Localize and recombine an actual primitive when ALL its slots
  originate in the right component. This includes both communication
  rules, replication and guards. It retains the original terminal.\<close>
theorem ri_cpar_actual_internal_right:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,W,p)"
    and origins: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
  shows "\<exists>C0 Y. ri_act_wf G T C0 H U \<and> ri_sc G T P (ri_act_plug C0 L) \<and>
    Y = ri_act_plug C0 W \<and> ri_red k G T P Y \<and> ri_sc G T (RIPPar F Y) V"
proof -
  let ?C = "ri_red_path r"
  from ri_red_cert_joint_normalize_fixed_leaf[OF red leaf] obtain c d where
    ctx: "ri_act_wf G T ?C H U" and prim: "ri_prim_cert k H U L W p"
    and pre: "ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V d (ri_red_post_route r)"
    and routes: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r" by (elim exE conjE)
  from ri_all_sc_route_lift[OF pre] obtain M where all_route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c M" by (elim exE)
  have primitive: "ri_prim k H U L W" by (rule ri_prim_cert_forget, fact prim)
  note wf = ri_prim_typed[OF primitive]
  have lw: "ri_proc_wf H U L" by (fact wf[THEN conjunct1])
  have ww: "ri_proc_wf H U W" by (fact wf[THEN conjunct2])
  have ns: "ri_proc_names W \<subseteq> ri_proc_names L" by (rule ri_causal_prim_names_subset, fact primitive)
  have loc: "\<forall>j\<in>ri_path_prefix (ri_active_address ?C) (ri_all_positions L). \<exists>i. (RIBRight # i,j) \<in> M"
  proof (rule ballI)
    fix j assume j: "j \<in> ri_path_prefix (ri_active_address ?C) (ri_all_positions L)"
    from j obtain i where i: "i \<in> ri_all_positions L" and eq: "j = ri_active_address ?C @ i"
      unfolding ri_path_prefix_def by (elim imageE)
    from ri_causal_primitive_slots_cover[OF prim, THEN bspec, OF i] obtain t where ti: "(t,i) \<in> set (ri_primitive_slots p)" by (elim exE)
    from origins ti obtain a where a: "ri_record_prefix_origin r t i = RIBRight # a" by auto
    have pair: "(ri_record_prefix_origin r t i,ri_active_address ?C @ i) \<in> ri_red_prefix_pre t r"
      by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact ti)
    have rt: "ri_prefix_route t c = ri_red_prefix_pre t r" by (rule routes[THEN spec])
    have pt: "(RIBRight # a,j) \<in> ri_prefix_route t c" unfolding eq rt by (fact pair[unfolded a])
    have whole: "(RIBRight # a,j) \<in> M" by (rule subsetD, rule ri_all_sc_route_contains[OF all_route], fact pt)
    show "\<exists>i. (RIBRight # i,j) \<in> M" by (rule exI[where x=a], fact whole)
  qed
  from ri_all_spectator_localize[OF all_route ctx lw loc] obtain C0 ps where
    c0: "ri_act_wf G T C0 H U" and addr: "ri_active_address C0 = ri_active_address ?C"
    and dis: "distinct ps" and sp: "set ps = ri_all_positions F"
    and local_sc: "ri_sc G T P (ri_act_plug C0 L)"
    and hole_cuts: "\<forall>B. ri_proc_wf H U B \<longrightarrow> ri_all_cuts G T (ri_act_plug ?C B)
      (map (ri_route_at M \<circ> Cons RIBLeft) ps) (ri_act_plug C0 B)" by (elim exE conjE)
  let ?Y = "ri_act_plug C0 W"
  have local_edge: "ri_red k G T (ri_act_plug C0 L) ?Y"
    by (rule ri_act_plug_red, fact c0, rule ri_red.Prim, fact primitive)
  have child: "ri_red k G T P ?Y"
    by (rule ri_red.RedCong, fact local_sc, fact local_edge, rule ri_sc.SCRef, rule ri_red_subject, fact local_edge)
  have wc: "ri_all_cuts G T (ri_act_plug ?C W) (map (ri_route_at M \<circ> Cons RIBLeft) ps) ?Y"
    by (rule mp, rule hole_cuts[THEN spec], fact ww)
  have recombined: "ri_sc G T (RIPPar F ?Y) (ri_act_plug ?C W)"
    by (rule ri_all_spectator_terminal_recombine, fact all_route, fact ctx, fact lw, fact loc, fact dis, fact sp, fact ww, fact ns, fact wc)
  have terminal: "ri_sc G T (RIPPar F ?Y) V"
    by (rule ri_sc.SCTrans, fact recombined, rule ri_sc_route_forget, fact post)
  show ?thesis by (rule exI[where x=C0], rule exI[where x="?Y"], rule conjI, fact c0,
    rule conjI, fact local_sc, rule conjI, rule refl, rule conjI, fact child, fact terminal)
qed


section \<open>Causal Internal Matching\<close>

(* Source theory: RI_Causal_Internal_Matching (v1.1.0). Original body follows. *)

text \<open>Common-parallel Tau for an actual right-local primitive.
  Only the strict child Tau field is used.\<close>
lemma ri_cpar_internal_right_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and edge: "ri_red k (ri_chart_env G H c) T P Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar F Y) V"
    and field: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Q'. ri_red_star k (ri_chart_env G H c) T Q Q' \<and>
    R G H T (ri_config_class G H T c Y) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?Y = "ri_config_class G H T c Y"
  have attack: "ri_sem_tau k G H T (ri_config_class G H T c P) ?Y"
    by (rule ri_sem_tau_rep[THEN iffD2], fact cp, rule exI[where x=Y], rule conjI, fact edge, rule refl)
  have ex: "\<exists>B. ri_sem_tau_star k G H T (ri_config_class G H T c Q) B \<and> R G H T ?Y B"
    using field attack unfolding ri_nwss_tau_at_def by blast
  from ex obtain B where run: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) B" and rel: "R G H T ?Y B"
    by (elim exE conjE)
  from ri_sem_tau_star_rep[OF cq, THEN iffD1, OF run] obtain Q' where raw: "ri_red_star k ?G T Q Q'" and eq: "B = ri_config_class G H T c Q'"
    by (elim exE conjE)
  have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_red_rep, fact cp, fact edge)
  have cq': "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact cq, fact raw)
  have related: "R G H T ?Y (ri_config_class G H T c Q')" by (fact rel[unfolded eq])
  have lift: "ri_red_star k ?G T (RIPPar F Q) (RIPPar F Q')" by (rule ri_cpar_red_star_right, rule ri_config_rep_proc, fact cf, fact raw)
  have defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F Q'))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact cf, fact cq, fact lift)
  have te: "ri_config_class G H T c (RIPPar F Y) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, fact cy, fact terminal)
  have r0: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar F Y)) (ri_config_class G H T c (RIPPar F Q'))"
    by (rule ri_cpar_imageI, fact cf, fact cy, fact cq', fact related)
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact raw, rule conjI, fact related,
    rule conjI, fact defender, fact r0[unfolded te])
qed

lemma ri_cpar_internal_left_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and edge: "ri_red k (ri_chart_env G H c) T F F'"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar F' P) V"
    and related: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F' Q)) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F' Q))"
proof -
  have cf': "ri_config_rep G H T c F'" by (rule ri_cpar_red_rep, fact cf, fact edge)
  have lift: "ri_red k (ri_chart_env G H c) T (RIPPar F Q) (RIPPar F' Q)"
    by (rule ri_red.ActLeft, fact edge, rule ri_config_rep_proc, fact cq)
  have step: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F' Q))"
    by (rule ri_sem_tau_rep[THEN iffD2], rule ri_cpar_rep, fact cf, fact cq, rule exI[where x="RIPPar F' Q"], rule conjI, fact lift, rule refl)
  have te: "ri_config_class G H T c (RIPPar F' P) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf', fact cp, fact terminal)
  have r0: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar F' P)) (ri_config_class G H T c (RIPPar F' Q))"
    by (rule ri_cpar_imageI, fact cf', fact cp, fact cq, fact related)
  show ?thesis by (rule conjI, rule ri_sem_tau_star_one, fact step, fact r0[unfolded te])
qed

text \<open>Swap only the outer source parallel, preserving the actual
  primitive record. Route provenance swaps sides via the pre-SC.\<close>
lemma ri_cpar_swap_record:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (H,U,L,W,p)"
  shows "\<exists>r'. ri_red_cert k G T (RIPPar P F) V r' \<and> ri_red_leaf r' = ri_red_leaf r \<and>
    (\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBLeft # j))"
proof -
  have raw: "ri_red k G T (RIPPar F P) V" by (rule ri_red_cert_forget, fact red)
  have wf: "ri_proc_wf G T (RIPPar F P)" by (rule ri_red_source, fact raw)
  note parts = ri_completion_wf_par_components[OF wf]
  have com: "ri_sc G T (RIPPar P F) (RIPPar F P)"
    by (rule ri_sc_par_comm_wf, fact parts[THEN conjunct2], fact parts[THEN conjunct1])
  let ?c = "RIBCParComm G T P F"
  let ?m = "ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P)) \<union>
      ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions F))"
  let ?d = "RIBCRef G T V"
  let ?n = "ri_route_id (ri_output_positions V)"
  let ?r = "RIBRCong ?c ?m r ?d ?n"
  have pre: "ri_sc_route G T (RIPPar P F) (RIPPar F P) ?c ?m"
    by (rule ri_sc_route.SCParComm, rule ri_sc_source, fact com, fact wf)
  have post: "ri_sc_route G T V V ?d ?n" by (rule ri_sc_route.SCRef, rule ri_red_subject, fact raw)
  have swapped: "ri_red_cert k G T (RIPPar P F) V ?r" by (rule ri_red_cert.RecCong, fact pre, fact red, fact post)
  have leaf_eq: "ri_red_leaf ?r = ri_red_leaf r" by simp
  have side: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin ?r t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin ?r t i = RIBLeft # j)"
  proof (intro allI impI)
    fix t i j assume ti: "(t,i) \<in> set (ri_primitive_slots p)"
    have leaf': "ri_red_leaf ?r = (H,U,L,W,p)" by (simp only: leaf_eq, fact leaf)
    have mem: "ri_record_prefix_origin r t i \<in> ri_prefix_positions t (RIPPar F P)"
      by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact ti)
    have pair: "(ri_record_prefix_origin r t i,ri_active_address (ri_red_path r) @ i) \<in> ri_red_prefix_pre t r"
      by (rule ri_record_prefix_slot_pair(1), fact red, fact leaf, fact ti)
    have unique: "\<exists>!j. (j,ri_active_address (ri_red_path ?r) @ i) \<in> ri_red_prefix_pre t ?r"
      by (rule ri_record_prefix_slot_pair(2), fact swapped, fact leaf', fact ti)
    have actual: "(ri_record_prefix_origin ?r t i,ri_active_address (ri_red_path ?r) @ i) \<in> ri_red_prefix_pre t ?r"
      by (rule ri_record_prefix_slot_pair(1), fact swapped, fact leaf', fact ti)
    show "(ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin ?r t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin ?r t i = RIBLeft # j)"
    proof (rule conjI; rule impI)
      assume eq: "ri_record_prefix_origin r t i = RIBLeft # j"
      have j: "j \<in> ri_prefix_positions t F" using mem unfolding eq ri_prefix_positions_par ri_path_prefix_def by auto
      have id: "(j,j) \<in> ri_route_id (ri_prefix_positions t F)" unfolding ri_route_id_def using j by blast
      have pr: "(RIBRight # j,RIBLeft # j) \<in> ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_prefix_positions t F))"
        unfolding ri_route_prefix_def by (rule image_eqI[where x="(j,j)"], simp, fact id)
      have route: "(RIBRight # j,RIBLeft # j) \<in> ri_prefix_route t ?c" by (simp only: ri_prefix_route.simps, rule UnI2, fact pr)
      have cp: "(RIBRight # j,ri_active_address (ri_red_path r) @ i) \<in> ri_route_comp (ri_prefix_route t ?c) (ri_red_prefix_pre t r)"
        unfolding ri_route_comp_def using route pair[unfolded eq] by blast
      have pp: "(RIBRight # j,ri_active_address (ri_red_path ?r) @ i) \<in> ri_red_prefix_pre t ?r" by (simp only: ri_red_prefix_pre.simps ri_red_path.simps, fact cp)
      show "ri_record_prefix_origin ?r t i = RIBRight # j" using unique actual pp by blast
    next
      assume eq: "ri_record_prefix_origin r t i = RIBRight # j"
      have j: "j \<in> ri_prefix_positions t P" using mem unfolding eq ri_prefix_positions_par ri_path_prefix_def by auto
      have id: "(j,j) \<in> ri_route_id (ri_prefix_positions t P)" unfolding ri_route_id_def using j by blast
      have pr: "(RIBLeft # j,RIBRight # j) \<in> ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_prefix_positions t P))"
        unfolding ri_route_prefix_def by (rule image_eqI[where x="(j,j)"], simp, fact id)
      have route: "(RIBLeft # j,RIBRight # j) \<in> ri_prefix_route t ?c" by (simp only: ri_prefix_route.simps, rule UnI1, fact pr)
      have cp: "(RIBLeft # j,ri_active_address (ri_red_path r) @ i) \<in> ri_route_comp (ri_prefix_route t ?c) (ri_red_prefix_pre t r)"
        unfolding ri_route_comp_def using route pair[unfolded eq] by blast
      have pp: "(RIBLeft # j,ri_active_address (ri_red_path ?r) @ i) \<in> ri_red_prefix_pre t ?r" by (simp only: ri_red_prefix_pre.simps ri_red_path.simps, fact cp)
      show "ri_record_prefix_origin ?r t i = RIBLeft # j" using unique actual pp by blast
    qed
  qed
  show ?thesis by (rule exI[where x="?r"], rule conjI, fact swapped, rule conjI, fact leaf_eq, fact side)
qed

text \<open>Actual record matching for both monochromatic primitive cases.
  The left (spectator-only) case needs merely the child relation itself.
  The right (active-child) case needs just the child Tau field.\<close>
theorem ri_cpar_record_internal_right_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and origins: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
    and field: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_actual_internal_right[OF red leaf origins] obtain C0 Y where
    edge: "ri_red k (ri_chart_env G H c) T P Y" and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar F Y) V"
    by (elim exE conjE)
  from ri_cpar_internal_right_match[OF cf cp cq edge terminal field] obtain Q' where
    path: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F Q'))"
    and rel: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F Q'))" by (elim exE conjE)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPPar F Q')"], rule conjI, fact path, fact rel)
qed

theorem ri_cpar_record_internal_left_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and origins: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
    and related: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  let ?G = "ri_chart_env G H c"
  from ri_cpar_swap_record[OF red leaf] obtain r' where
    swapped: "ri_red_cert k ?G T (RIPPar P F) V r'" and le: "ri_red_leaf r' = ri_red_leaf r"
    and side: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin r' t i = RIBLeft # j)"
    by (elim exE conjE)
  have leaf': "ri_red_leaf r' = (J,U,L,W,p)" by (rule trans, fact le, fact leaf)
  have origins': "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r' t i = RIBRight # j"
    using origins side by fastforce
  from ri_cpar_actual_internal_right[OF swapped leaf' origins'] obtain C0 F' where
    edge: "ri_red k ?G T F F'" and terminal0: "ri_sc ?G T (RIPPar P F') V" by (elim exE conjE)
  have com: "ri_sc ?G T (RIPPar F' P) (RIPPar P F')"
    by (rule ri_sc_par_comm_wf, rule ri_red_subject, fact edge, rule ri_config_rep_proc, fact cp)
  have terminal: "ri_sc ?G T (RIPPar F' P) V" by (rule ri_sc.SCTrans, fact com, fact terminal0)
  have matched: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F' Q)) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F' Q))"
    by (rule ri_cpar_internal_left_match, fact cf, fact cp, fact cq, fact edge, fact terminal, fact related)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPPar F' Q)"], fact matched)
qed


section \<open>Causal Tau Cases\<close>

(* Source theory: RI_Causal_Tau_Cases (v1.1.0). Original body follows. *)

text \<open>Receiver on the active child: no selection assumption remains.
  The empty external list is the monochromatic right-local case; a
  nonempty list is the genuine mixed V-Sync case of the preceding theory.
  This is NOT yet the case where the receiver is in the spectator and a
  provider is in the active child.\<close>
theorem ri_cpar_record_vsync_right_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof (cases "ri_causal_external_indices r rs = []")
  case True
  have right: "\<forall>n<length rs. n \<notin> set (ri_causal_external_indices r rs) \<longrightarrow>
      (\<exists>j. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # j)"
    by (rule ri_causal_external_indices_cover, fact red, fact leaf)
  have every: "\<forall>(t,j)\<in>set (ri_primitive_slots (RIBPVSync e D x A W rs v)). \<exists>a. ri_record_prefix_origin r t j = RIBRight # a"
  proof (rule ballI)
    fix slot assume at: "slot \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))"
    obtain t j where eq: "slot = (t,j)" by (cases slot) blast
    have in_slot: "(t,j) \<in> set (ri_primitive_slots (RIBPVSync e D x A W rs v))" by (fact at[unfolded eq])
    have cases_at: "(t = RITagVIn \<and> j = [RIBRight]) \<or> (\<exists>n<length rs. t = RITagVOut \<and> j = ri_boundary_slot n)"
      using in_slot by (auto simp: ri_boundary_enum_set)
    have goal: "\<exists>a. ri_record_prefix_origin r t j = RIBRight # a"
    using cases_at
    proof (rule disjE)
      assume at_in: "t = RITagVIn \<and> j = [RIBRight]"
      show ?thesis using at_in recv by blast
    next
      assume at_out: "\<exists>n<length rs. t = RITagVOut \<and> j = ri_boundary_slot n"
      from at_out obtain n where n: "n < length rs" and t: "t = RITagVOut" and j: "j = ri_boundary_slot n" by (elim exE conjE)
      have absent: "n \<notin> set (ri_causal_external_indices r rs)" unfolding True by simp
      have row: "\<exists>a. ri_record_prefix_origin r RITagVOut (ri_boundary_slot n) = RIBRight # a"
        using right n absent by blast
      show ?thesis unfolding t j by (fact row)
    qed
    show "case slot of (t,j) \<Rightarrow> (\<exists>a. ri_record_prefix_origin r t j = RIBRight # a)"
      unfolding eq using goal by simp
  qed
  show ?thesis by (rule ri_cpar_record_internal_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact every, fact tau)
next
  case False
  from ri_cpar_actual_vsync_right[OF cf cp cq red leaf recv False vin] obtain z delta zs nu F0 B Y d Q' where
    path: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar F0 Q'))"
    and rel: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar F0 Q'))"
    by (elim exE conjE)
  show ?thesis by (rule exI[where x="ri_config_class G H T c (RIPPar F0 Q')"], rule conjI, fact path, fact rel)
qed

text \<open>Current exact Tau coverage, expressed as a disjunction of
  actual provenance cases. The three arms do not assume matching for
  the parallel image. They use only the child relation and its two fields.
  Mixed N-Com and spectator-receiver mixed V-Sync are NOT in this theorem.\<close>
theorem ri_cpar_record_tau_covered:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W0,p)"
    and rel: "R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and tau: "ri_nwss_tau_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and vin: "ri_nwss_vin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and covered: "(\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j) \<or>
      (\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j) \<or>
      (\<exists>e D x A W rs v i. p = RIBPVSync e D x A W rs v \<and> ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
  using covered
proof (elim disjE)
  assume left: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBLeft # j"
  show ?thesis by (rule ri_cpar_record_internal_left_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact left, fact rel)
next
  assume right: "\<forall>(t,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
  show ?thesis by (rule ri_cpar_record_internal_right_match, fact cf, fact cp, fact cq, fact red, fact leaf, fact right, fact tau)
next
  assume cross: "\<exists>e D x A W rs v i. p = RIBPVSync e D x A W rs v \<and> ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i"
  from cross obtain e D x A W rs v i where p: "p = RIBPVSync e D x A W rs v"
    and recv: "ri_record_prefix_origin r RITagVIn [RIBRight] = RIBRight # i" by (elim exE conjE)
  have leaf': "ri_red_leaf r = (J,U,L,W0,RIBPVSync e D x A W rs v)" by (fact leaf[unfolded p])
  show ?thesis by (rule ri_cpar_record_vsync_right_match, fact cf, fact cp, fact cq, fact red, fact leaf', fact recv, fact tau, fact vin)
qed

end
