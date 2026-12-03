theory RI_Causal_Private_Boundary
  imports RI_Causal_Role_Route
begin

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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
