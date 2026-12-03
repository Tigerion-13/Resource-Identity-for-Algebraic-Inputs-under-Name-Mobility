theory RI_Causal_Internal_Primitive
  imports RI_Causal_Actual_VSync
begin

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
  fixes G :: "'d::fs ri_nctx"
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

end
