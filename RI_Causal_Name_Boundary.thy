theory RI_Causal_Name_Boundary
  imports RI_Causal_Name_Ports
begin

lemma ri_leaf_public_plug_iff:
  "ri_leaf_public (ri_act_plug C B) (ri_active_address C @ i) a \<longleftrightarrow>
    ri_leaf_public B i a \<and> a \<notin> ri_boundary_binders C"
proof (induction C)
  case Nil show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH ri_leaf_public_new conj_assoc conj_left_commute conj_commute)
qed

lemma ri_nport_public_plug_iff:
  "ri_nport_public (ri_act_plug C B) (ri_active_address C @ i) u a \<longleftrightarrow>
    ri_nport_public B i u a \<and> a \<notin> ri_boundary_binders C"
proof (induction C)
  case Nil show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH ri_nport_public_new conj_assoc conj_left_commute conj_commute)
qed

lemma ri_leaf_bind_pair:
  assumes l: "ri_leaf_public B i a" and r: "ri_leaf_public B j a"
    and at: "a \<in> ri_boundary_binders C"
  shows "ri_leaf_shared (ri_act_plug C B) (ri_active_address C @ i) (ri_active_address C @ j)"
  using at
proof (induction C)
  case Nil show ?case using Nil.prems by simp
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL P)
    show ?thesis unfolding RIAParL ri_act_plug.simps ri_active_address.simps append_Cons
      by (rule ri_leaf_shared.RSLeft, rule Cons.IH, fact Cons.prems[unfolded RIAParL ri_boundary_binders.simps])
  next
    case (RIAParR P)
    show ?thesis unfolding RIAParR ri_act_plug.simps ri_active_address.simps append_Cons
      by (rule ri_leaf_shared.RSRight, rule Cons.IH, fact Cons.prems[unfolded RIAParR ri_boundary_binders.simps])
  next
    case (RIANew n K)
    show ?thesis
    proof (cases "a \<in> ri_boundary_binders C")
      case True
      show ?thesis unfolding RIANew ri_act_plug.simps ri_active_address.simps append_Cons
        by (rule ri_leaf_shared.RSNew, rule Cons.IH, fact True)
    next
      case False
      have eq: "a = n" using Cons.prems False unfolding RIANew ri_boundary_binders.simps by simp
      have lp: "ri_leaf_public (ri_act_plug C B) (ri_active_address C @ i) n"
        by (rule ri_leaf_public_plug_iff[THEN iffD2], rule conjI, fact l[unfolded eq], fact False[unfolded eq])
      have rp: "ri_leaf_public (ri_act_plug C B) (ri_active_address C @ j) n"
        by (rule ri_leaf_public_plug_iff[THEN iffD2], rule conjI, fact r[unfolded eq], fact False[unfolded eq])
      show ?thesis unfolding RIANew ri_act_plug.simps ri_active_address.simps append_Cons
        by (rule ri_leaf_shared.RSHere, fact lp, fact rp)
    qed
  qed
qed

lemma ri_leaf_shared_second_self:
  assumes sh: "ri_leaf_shared P i j"
  shows "ri_leaf_shared P j j"
  using sh by (induction rule: ri_leaf_shared.induct) (auto intro: ri_leaf_shared.intros)

lemma ri_causal_binders_append:
  "ri_boundary_binders (C @ D) = ri_boundary_binders C \<union> ri_boundary_binders D"
proof (induction C)
  case Nil show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH Un_assoc)
qed

lemma ri_nout_public_no_self:
  fixes C :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes a: "a \<notin> ri_boundary_binders C" and m: "m \<notin> ri_boundary_binders C"
  shows "\<not> ri_leaf_shared (ri_act_plug C (RIPNOut a m)) (ri_active_address C) (ri_active_address C)"
  using a m
proof (induction C)
  case Nil show ?case by (simp add: ri_leaf_shared_root)
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL P)
    show ?thesis using Cons.IH Cons.prems unfolding RIAParL by simp
  next
    case (RIAParR P)
    show ?thesis using Cons.IH Cons.prems unfolding RIAParR by simp
  next
    case (RIANew n K)
    have tail: "a \<notin> ri_boundary_binders C" "m \<notin> ri_boundary_binders C"
      using Cons.prems unfolding RIANew by simp_all
    have ne: "n \<noteq> a" "n \<noteq> m" using Cons.prems unfolding RIANew by auto
    have inner: "\<not> ri_leaf_shared (ri_act_plug C (RIPNOut a m)) (ri_active_address C) (ri_active_address C)"
      by (rule Cons.IH, fact tail(1), fact tail(2))
    have pub: "\<not> ri_leaf_public (ri_act_plug C (RIPNOut a m)) (ri_active_address C) n"
      proof
      assume h: "ri_leaf_public (ri_act_plug C (RIPNOut a m)) (ri_active_address C) n"
      have addr_eq: "ri_active_address C @ [] = ri_active_address C"
        by simp
      have at: "ri_leaf_public (ri_act_plug C (RIPNOut a m)) (ri_active_address C @ []) n"
        unfolding addr_eq by (rule h)
      have root: "ri_leaf_public (RIPNOut a m :: 'd ri_proc) [] n"
        by (rule conjunct1, rule ri_leaf_public_plug_iff[THEN iffD1], fact at)
      have mem: "n \<in> ri_proc_names (RIPNOut a m :: 'd ri_proc)"
        by (rule ri_leaf_public_names, fact root)
      show False using mem ne unfolding ri_names_nout by simp
    qed
    show ?thesis unfolding RIANew ri_act_plug.simps ri_active_address.simps ri_leaf_shared_new
      using inner pub by simp
  qed
qed

lemma ri_prim_cert_ncom_data:
  assumes prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
  shows "L = RIPPar (RIPNOut a m) (RIPNIn a n K A) \<and> W = B \<and>
    J a = Some RINameKind \<and> J m = Some K \<and> n \<notin> dom J \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
  using prim by (cases rule: ri_prim_cert.cases) auto

text \<open>For an actual crossing N-Com the channel is public. The payload
is classified by the actual context, not by the spelling of a source binder.
Keep both actual route pairs and the original noninjective graph.\<close>
theorem ri_cpar_ncom_boundary:
  fixes G :: "'d::fs ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
  shows "\<exists>c q M. ri_act_wf G T (ri_red_path r) J U \<and>
    ri_prim_cert k J U L W (RIBPNCom a m n K A B) \<and>
    L = RIPPar (RIPNOut a m) (RIPNIn a n K A) \<and> W = B \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B \<and>
    n \<notin> dom J \<and> G a = Some RINameKind \<and>
    a \<notin> ri_boundary_binders (ri_red_path r) \<and>
    ri_all_sc_route G T (RIPPar F P) (ri_act_plug (ri_red_path r) L) c M \<and>
    (RIBLeft # i,ri_active_address (ri_red_path r) @ [RIBLeft]) \<in> M \<and>
    (RIBRight # j,ri_active_address (ri_red_path r) @ [RIBRight]) \<in> M \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_nport_public F i False a \<and>
    (if m \<in> ri_boundary_binders (ri_red_path r) then m \<notin> dom G \<and> J m = Some K
     else G m = Some K \<and> ri_nport_public F i True m \<and>
       \<not> ri_leaf_shared (ri_act_plug (ri_red_path r) L)
         (ri_active_address (ri_red_path r) @ [RIBLeft]) (ri_active_address (ri_red_path r) @ [RIBLeft]))"
proof -
  let ?C = "ri_red_path r"
  let ?L = "RIPPar (RIPNOut a m) (RIPNIn a n K A)"
  from ri_red_cert_joint_normalize_fixed_leaf[OF red leaf] obtain c q where
    ctx: "ri_act_wf G T ?C J U" and prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
    and pre: "ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and routes: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r" by (elim exE conjE)
  from ri_all_sc_route_lift[OF pre] obtain M where route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c M" by (elim exE)
  note data = ri_prim_cert_ncom_data[OF prim]
  have le: "L = ?L" by (fact data[THEN conjunct1])
  have we: "W = B" using data by blast
  have ja: "J a = Some RINameKind" and jm: "J m = Some K" and nf: "n \<notin> dom J"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B" using data by blast+
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have op: "(RIBLeft # i,ri_active_address ?C @ [RIBLeft]) \<in> ri_red_prefix_pre RITagNOut r"
    by (fact ri_record_prefix_slot_pair(1)[OF red leaf os, unfolded sender])
  have ip: "(RIBRight # j,ri_active_address ?C @ [RIBRight]) \<in> ri_red_prefix_pre RITagNIn r"
    by (fact ri_record_prefix_slot_pair(1)[OF red leaf ins, unfolded receiver])
  have ro: "ri_prefix_route RITagNOut c = ri_red_prefix_pre RITagNOut r" by (rule routes[THEN spec])
  have ri: "ri_prefix_route RITagNIn c = ri_red_prefix_pre RITagNIn r" by (rule routes[THEN spec])
  have l: "(RIBLeft # i,ri_active_address ?C @ [RIBLeft]) \<in> M"
    by (rule subsetD, rule ri_all_sc_route_contains[OF route], fact op[folded ro])
  have rr: "(RIBRight # j,ri_active_address ?C @ [RIBRight]) \<in> M"
    by (rule subsetD, rule ri_all_sc_route_contains[OF route], fact ip[folded ri])
  have pubL: "ri_leaf_public L [RIBLeft] a" unfolding le
    by (simp add: ri_leaf_public_root ri_names_nout)
  have pubR: "ri_leaf_public L [RIBRight] a" unfolding le
    by (simp add: ri_leaf_public_root ri_names_nin)
  have absent: "a \<notin> ri_boundary_binders ?C"
  proof
    assume at: "a \<in> ri_boundary_binders ?C"
    have shared: "ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBRight])"
      by (rule ri_leaf_bind_pair, fact pubL, fact pubR, fact at)
    have no: "\<not> ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBRight])"
      by (rule ri_causal_leaf_cross_owner_exclusion, fact route, fact l, fact rr)
    show False by (rule notE[OF no shared])
  qed
  have ga: "G a = Some RINameKind"
    by (rule trans, rule sym, rule ri_boundary_context_decl[where a=a], fact ctx, fact absent, fact ja)
  have src: "ri_nport_public (RIPPar F P) (RIBLeft # i) False a"
  proof (rule ri_sc_nport_public[OF route l, THEN iffD2])
    show "ri_nport_public (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) False a"
      unfolding ri_nport_public_plug_iff le using absent by simp
  qed
  have out: "ri_nport_public F i False a" using src by simp
  have obj: "if m \<in> ri_boundary_binders ?C then m \<notin> dom G \<and> J m = Some K
    else G m = Some K \<and> ri_nport_public F i True m \<and>
      \<not> ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBLeft])"
  proof (cases "m \<in> ri_boundary_binders ?C")
    case True
    have dis: "dom G \<inter> ri_boundary_binders ?C = {}" by (rule ri_prefix_context_binders_disjoint, fact ctx)
    have private_at: "m \<notin> dom G" using True dis by blast
    show ?thesis using True private_at jm by simp
  next
    case False
    have gm: "G m = Some K" by (rule trans, rule sym, rule ri_boundary_context_decl[where a=m], fact ctx, fact False, fact jm)
    have srcm: "ri_nport_public (RIPPar F P) (RIBLeft # i) True m"
    proof (rule ri_sc_nport_public[OF route l, THEN iffD2])
      show "ri_nport_public (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) True m"
        unfolding ri_nport_public_plug_iff le using False by simp
    qed
    have om: "ri_nport_public F i True m" using srcm by simp
    have ab: "a \<notin> ri_boundary_binders (?C @ [RIAParL (RIPNIn a n K A)])"
      using absent by (simp add: ri_causal_binders_append)
    have mb: "m \<notin> ri_boundary_binders (?C @ [RIAParL (RIPNIn a n K A)])"
      using False by (simp add: ri_causal_binders_append)
    have raw_no: "\<not> ri_leaf_shared
      (ri_act_plug (?C @ [RIAParL (RIPNIn a n K A)]) (RIPNOut a m))
      (ri_active_address (?C @ [RIAParL (RIPNIn a n K A)]))
      (ri_active_address (?C @ [RIAParL (RIPNIn a n K A)]))"
      by (rule ri_nout_public_no_self, fact ab, fact mb)
    have no: "\<not> ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBLeft])"
      unfolding le using raw_no by (simp add: ri_act_plug_append ri_boundary_address_append)
    show ?thesis using False gm om no by simp
  qed
  show ?thesis by (rule exI[where x=c], rule exI[where x=q], rule exI[where x=M],
    rule conjI, fact ctx, rule conjI, fact prim, rule conjI, fact le, rule conjI, fact we,
    rule conjI, fact graph, rule conjI, fact nf, rule conjI, fact ga, rule conjI, fact absent,
    rule conjI, fact route, rule conjI, fact l, rule conjI, fact rr, rule conjI, fact post,
    rule conjI, fact out, fact obj)
qed

end
