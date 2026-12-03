theory RI_Causal_Leaf_Route
  imports RI_Causal_Joint_VSync
begin

text \<open>Lift a particular pair, not just the existence of an occurrence,
  through the unchanged actual primitive context.\<close>
lemma ri_causal_prefix_pairI:
  assumes h: "(i,j) \<in> M"
  shows "(xs @ i,ys @ j) \<in> ri_route_prefix xs ys M"
proof -
  have q: "(\<lambda>(u,v). (xs @ u,ys @ v)) (i,j) \<in> (\<lambda>(u,v). (xs @ u,ys @ v)) ` M"
    by (rule imageI, fact h)
  show ?thesis using q unfolding ri_route_prefix_def by simp
qed

lemma ri_causal_route_pair_comp:
  assumes l: "(i,j) \<in> M" and r: "(j,k) \<in> N"
  shows "(i,k) \<in> ri_route_comp M N"
  using l r unfolding ri_route_comp_def by blast

lemma ri_causal_context_pair:
  assumes h: "(i,j) \<in> M"
  shows "(ri_active_address C @ i,ri_active_address C @ j) \<in> ri_prefix_context_route t C M"
proof (induction C)
  case Nil
  show ?case by (simp only: ri_active_address.simps ri_prefix_context_route.simps append_Nil, fact h)
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL S)
    have raw: "([RIBLeft] @ (ri_active_address C @ i),
        [RIBLeft] @ (ri_active_address C @ j))
      \<in> ri_route_prefix [RIBLeft] [RIBLeft] (ri_prefix_context_route t C M)"
      by (rule ri_causal_prefix_pairI, fact Cons.IH)
    have lifted: "(RIBLeft # (ri_active_address C @ i),
        RIBLeft # (ri_active_address C @ j))
      \<in> ri_route_prefix [RIBLeft] [RIBLeft] (ri_prefix_context_route t C M)"
      using raw by (simp only: append_Cons append_Nil)
    show ?thesis
      by (simp only: RIAParL ri_active_address.simps ri_prefix_context_route.simps append_Cons, rule UnI1, fact lifted)
  next
    case (RIAParR S)
    have raw: "([RIBRight] @ (ri_active_address C @ i),
        [RIBRight] @ (ri_active_address C @ j))
      \<in> ri_route_prefix [RIBRight] [RIBRight] (ri_prefix_context_route t C M)"
      by (rule ri_causal_prefix_pairI, fact Cons.IH)
    have lifted: "(RIBRight # (ri_active_address C @ i),
        RIBRight # (ri_active_address C @ j))
      \<in> ri_route_prefix [RIBRight] [RIBRight] (ri_prefix_context_route t C M)"
      using raw by (simp only: append_Cons append_Nil)
    show ?thesis
      by (simp only: RIAParR ri_active_address.simps ri_prefix_context_route.simps append_Cons, rule UnI2, fact lifted)
  next
    case (RIANew a K)
    have raw: "([RIBBody] @ (ri_active_address C @ i),
        [RIBBody] @ (ri_active_address C @ j))
      \<in> ri_route_prefix [RIBBody] [RIBBody] (ri_prefix_context_route t C M)"
      by (rule ri_causal_prefix_pairI, fact Cons.IH)
    have lifted: "(RIBBody # (ri_active_address C @ i),
        RIBBody # (ri_active_address C @ j))
      \<in> ri_route_prefix [RIBBody] [RIBBody] (ri_prefix_context_route t C M)"
      using raw by (simp only: append_Cons append_Nil)
    show ?thesis
      by (simp only: RIANew ri_active_address.simps ri_prefix_context_route.simps append_Cons, fact lifted)
  qed
qed

text \<open>The SC used to filter the packet need not have a prescribed
  value-output route here.  Its parallel lifting is explicit and the
  receiver branch is REF, followed by the actual COMM generator.\<close>
lemma ri_causal_packet_cleanup_pair:
  assumes sc: "ri_sc H U Z B" and wf: "ri_proc_wf H U I"
    and at: "[] \<in> ri_prefix_positions t I"
  shows "\<exists>c M. ri_sc_route H U (RIPPar Z I) (RIPPar I B) c M \<and>
    ([RIBRight],[RIBLeft]) \<in> ri_prefix_route t c"
proof -
  obtain d N where d: "ri_sc_route H U Z B d N"
    using ri_sc_route_exists[OF sc] by (elim exE)
  let ?l = "RIBCPar d (RIBCRef H U I)"
  let ?r = "RIBCParComm H U B I"
  let ?M = "ri_route_prefix [RIBLeft] [RIBLeft] N \<union>
    ri_route_prefix [RIBRight] [RIBRight] (ri_route_id (ri_output_positions I))"
  let ?N = "ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions B)) \<union>
    ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions I))"
  have left_sc: "ri_sc_route H U (RIPPar Z I) (RIPPar B I) ?l ?M"
    by (rule ri_sc_route.SCPar, fact d, rule ri_sc_route.SCRef, fact wf)
  have bw: "ri_proc_wf H U B" by (rule ri_sc_target, fact sc)
  have comm: "ri_sc H U (RIPPar B I) (RIPPar I B)" by (rule ri_sc_par_comm_wf, fact bw, fact wf)
  have right_sc: "ri_sc_route H U (RIPPar B I) (RIPPar I B) ?r ?N"
    by (rule ri_sc_route.SCParComm, rule ri_sc_source, fact comm, rule ri_sc_target, fact comm)
  have refl_pair: "([],[]) \<in> ri_route_id (ri_prefix_positions t I)"
    using at unfolding ri_route_id_def by blast
  have lpair: "([RIBRight],[RIBRight]) \<in> ri_prefix_route t ?l"
    unfolding ri_prefix_route.simps by (rule UnI2, rule ri_causal_prefix_pairI[OF refl_pair, where xs="[RIBRight]" and ys="[RIBRight]", simplified])
  have rpair: "([RIBRight],[RIBLeft]) \<in> ri_prefix_route t ?r"
    unfolding ri_prefix_route.simps by (rule UnI2, rule ri_causal_prefix_pairI[OF refl_pair, where xs="[RIBRight]" and ys="[RIBLeft]", simplified])
  have rr: "ri_sc_route H U (RIPPar Z I) (RIPPar I B) (RIBCTrans ?l ?r) (ri_route_comp ?M ?N)"
    by (rule ri_sc_route.SCTrans, fact left_sc, fact right_sc)
  have pair_comp: "([RIBRight],[RIBLeft]) \<in>
      ri_route_comp (ri_prefix_route t ?l) (ri_prefix_route t ?r)"
    by (rule ri_causal_route_pair_comp[where j="[RIBRight]"], fact lpair, fact rpair)
  have pair: "([RIBRight],[RIBLeft]) \<in> ri_prefix_route t (RIBCTrans ?l ?r)"
    by (simp only: ri_prefix_route.simps(3), fact pair_comp)
  show ?thesis by (rule exI[where x="RIBCTrans ?l ?r"], rule exI[where x="ri_route_comp ?M ?N"], rule conjI, fact rr, fact pair)
qed

lemma ri_causal_leaf_cuts_routed_detail:
  fixes G :: "'d::fs ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and en: "ri_provider_enum k e rs"
    and pay: "ri_payload_resources H U k e v"
    and w: "ri_proc_wf H U (RIPVIn e x P)"
    and idx: "\<forall>i\<in>set js. i < length rs" and dis: "distinct (map ((!) rs) js)"
  shows "\<exists>B c M. ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (map (ri_vsync_slot C) js) B \<and>
    ri_sc_route G T B (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v (filter (\<lambda>r. r \<notin> set (map ((!) rs) js)) rs)))) c M \<and>
    (ri_active_address C @ [RIBRight],ri_active_address C @ [RIBLeft]) \<in> ri_prefix_route RITagVIn c \<and>
    (\<exists>Packet b N. B = ri_act_plug C (RIPPar Packet (RIPVIn e x P)) \<and>
      ri_sc_route H U (RIPPar Packet (RIPVIn e x P))
        (RIPPar (RIPVIn e x P) (ri_provider_list e v (filter (\<lambda>r. r \<notin> set (map ((!) rs) js)) rs))) b N \<and>
      ([RIBRight],[RIBLeft]) \<in> ri_prefix_route RITagVIn b \<and>
      (\<forall>t. ri_prefix_route t c = ri_prefix_context_route t C (ri_prefix_route t b)))"
proof -
  let ?F = "(\<lambda>r. RIPVOut (ri_rho e r) (v r)) :: ri_role set \<Rightarrow> 'd ri_proc"
  let ?J = "set (map ((!) rs) js)"
  let ?Z = "ri_test_list (ri_boundary_mask ?F ?J) rs"
  let ?I = "filter (\<lambda>r. r \<notin> ?J) rs"
  have dr: "distinct rs" and sr: "set rs = ri_resources k e" using en unfolding ri_provider_enum_def by auto
  note fin = ri_act_hole_finite[OF ctx]
  have fg: "finite (dom H)" by (rule fin[THEN conjunct1])
  have ft: "finite (dom U)" by (rule fin[THEN conjunct2])
  have wf: "\<forall>r\<in>set rs. ri_proc_wf H U (?F r)"
    by (rule ballI, rule ri_provider_output_wf[OF fg ft pay], unfold sr, assumption)
  have no: "?J \<inter> {} = {}" by simp
  have raw: "ri_boundary_cuts H U (ri_test_list (ri_boundary_mask ?F {}) rs) (map ri_provider_address js)
      (ri_test_list (ri_boundary_mask ?F ({} \<union> ?J)) rs)"
    by (rule ri_boundary_mask_cuts[OF fg ft wf dr idx dis no])
  have inner: "ri_boundary_cuts H U (ri_provider_list e v rs) (map ri_provider_address js) ?Z"
    using raw by (simp only: ri_boundary_mask_empty Un_empty_left ri_provider_list_as_test)
  have leaf: "ri_boundary_cuts H U (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)) (map ri_boundary_slot js) (RIPPar ?Z (RIPVIn e x P))"
    unfolding ri_boundary_slot_map by (rule ri_boundary_cuts_left, rule inner, rule w)
  have whole: "ri_boundary_cuts G T (ri_act_plug C (RIPPar (ri_provider_list e v rs) (RIPVIn e x P)))
      (map (ri_vsync_slot C) js) (ri_act_plug C (RIPPar ?Z (RIPVIn e x P)))"
    unfolding ri_boundary_vsync_slot_map by (rule ri_boundary_cuts_plug, rule ctx, rule leaf)
  have filtered: "ri_sc H U ?Z (ri_provider_list e v ?I)"
    unfolding ri_provider_list_as_test by (rule ri_boundary_mask_filter[OF fg ft wf])
  have at: "[] \<in> ri_prefix_positions RITagVIn (RIPVIn e x P)" by simp
  have ex: "\<exists>c M. ri_sc_route H U (RIPPar ?Z (RIPVIn e x P)) (RIPPar (RIPVIn e x P) (ri_provider_list e v ?I)) c M \<and>
    ([RIBRight],[RIBLeft]) \<in> ri_prefix_route RITagVIn c"
    by (rule ri_causal_packet_cleanup_pair, fact filtered, fact w, fact at)
  from ex obtain c M where sc: "ri_sc_route H U (RIPPar ?Z (RIPVIn e x P)) (RIPPar (RIPVIn e x P) (ri_provider_list e v ?I)) c M"
    and pair: "([RIBRight],[RIBLeft]) \<in> ri_prefix_route RITagVIn c" by (elim exE conjE)
  obtain d where lifted: "ri_sc_route G T (ri_act_plug C (RIPPar ?Z (RIPVIn e x P)))
    (ri_act_plug C (RIPPar (RIPVIn e x P) (ri_provider_list e v ?I))) d (ri_context_route C M)"
    and keep: "\<forall>t. ri_prefix_route t d = ri_prefix_context_route t C (ri_prefix_route t c)"
    using ri_act_plug_prefix_routes[OF ctx sc] by (elim exE conjE)
  have eq: "ri_prefix_route RITagVIn d = ri_prefix_context_route RITagVIn C (ri_prefix_route RITagVIn c)"
    by (rule spec, fact keep)
  have actual: "(ri_active_address C @ [RIBRight],ri_active_address C @ [RIBLeft]) \<in> ri_prefix_route RITagVIn d"
    unfolding eq by (rule ri_causal_context_pair, fact pair)
  show ?thesis by (rule exI[where x="ri_act_plug C (RIPPar ?Z (RIPVIn e x P))"], rule exI[where x=d],
      rule exI[where x="ri_context_route C M"], rule conjI, fact whole, rule conjI, fact lifted, rule conjI, fact actual,
      rule exI[where x="?Z"], rule exI[where x=c], rule exI[where x=M],
      rule conjI, rule refl, rule conjI, fact sc, rule conjI, fact pair, fact keep)
qed

end
