theory RI_Pack_Tau
  imports RI_Pack_Order
begin

section \<open>Reduction Name Strengthening\<close>

(* Source theory: RI_Reduction_Name_Strengthening (v1.1.0). Original body follows. *)

text \<open>Reduction does not manufacture new free names. More strongly,
  it can be restricted to a smaller declared name world that contains
  the actual source support. The original graph and terminal are kept;
  this is essential when erasing the public Pack trigger declarations.\<close>
lemma ri_red_names_subset:
  assumes r: "ri_red k G T P Q"
  shows "ri_proc_names Q \<subseteq> ri_proc_names P"
  using r
proof (induction rule: ri_red.induct)
  case Prim show ?case by (rule ri_causal_prim_names_subset, fact Prim.hyps)
next
  case ActLeft show ?case using ActLeft.IH unfolding ri_names_par by blast
next
  case ActRight show ?case using ActRight.IH unfolding ri_names_par by blast
next
  case ActNew show ?case using ActNew.IH unfolding ri_names_new by blast
next
  case RedCong show ?case using RedCong.IH ri_sc_names[OF RedCong.hyps(1)] ri_sc_names[OF RedCong.hyps(3)] by metis
qed

lemma ri_red_star_names_subset:
  assumes r: "ri_red_star k G T P Q"
  shows "ri_proc_names Q \<subseteq> ri_proc_names P"
  using r
proof (induction rule: rtranclp_induct)
  case base show ?case by (rule subset_refl)
next
  case step show ?case by (rule subset_trans, rule ri_red_names_subset, fact step.hyps(2), fact step.IH)
qed

lemma ri_name_receive_restrict_actual:
  assumes graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P Q"
    and ext: "ri_ctx_extends J G" and fresh: "n \<notin> dom J" and decl: "J m = Some K"
    and sub: "ri_proc_names P \<subseteq> dom (J(n := Some K))"
  shows "ri_proc_subst (J(n := Some K)) T J T (id(n := m)) RI_X P Q"
proof -
  have source: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_proc_subst_source, fact graph)
  have up: "ri_ctx_extends (J(n := Some K)) (G(n := Some K))" by (rule ri_ctx_extends_update_same, fact ext)
  have wf: "ri_proc_wf (J(n := Some K)) T P" by (rule ri_proc_wf_restrict_names, fact source, fact up, fact sub)
  note fin = ri_proc_wf_finite[OF ri_proc_subst_target[OF graph]]
  have fj: "finite (dom J)" by (rule ri_ctx_extends_finite_small, fact ext, fact fin[THEN conjunct1])
  have et: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have pair_at: "ri_subst_pair (J(n := Some K)) T J T (id(n := m)) RI_X" unfolding ri_subst_pair_def
    by (rule conjI, rule ri_name_receive_map, fact fj, fact fresh, fact decl, rule ri_typed_vsubst_id, fact fin[THEN conjunct2])
  have ag: "ri_maps_agree (J(n := Some K)) T (id(n := m)) RI_X (id(n := m)) RI_X" unfolding ri_maps_agree_def by simp
  show ?thesis by (rule ri_proc_subst_context_restriction, fact graph, fact wf, fact pair_at, fact up, fact et, fact ext, fact et, fact ag)
qed

lemma ri_value_receive_restrict_names:
  assumes graph: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := v)) P Q"
    and ext: "ri_ctx_extends J G" and fresh: "x \<notin> dom T" and adm: "ri_value_adm T v D"
    and sub: "ri_proc_names P \<subseteq> dom J"
  shows "ri_proc_subst J (T(x := Some D)) J T id (RI_X(x := v)) P Q"
proof -
  have source: "ri_proc_wf G (T(x := Some D)) P" by (rule ri_proc_subst_source, fact graph)
  have wf: "ri_proc_wf J (T(x := Some D)) P" by (rule ri_proc_wf_restrict_names, fact source, fact ext, fact sub)
  note fin = ri_proc_wf_finite[OF ri_proc_subst_target[OF graph]]
  have fj: "finite (dom J)" by (rule ri_ctx_extends_finite_small, fact ext, fact fin[THEN conjunct1])
  have et: "ri_ctx_extends T T" and eu: "ri_ctx_extends (T(x := Some D)) (T(x := Some D))" unfolding ri_ctx_extends_def by simp_all
  have pair_at: "ri_subst_pair J (T(x := Some D)) J T id (RI_X(x := v))" unfolding ri_subst_pair_def
    by (rule conjI, rule ri_typed_map_id, fact fj, rule ri_value_receive_map, fact fin[THEN conjunct2], fact fresh, fact adm)
  have ag: "ri_maps_agree J (T(x := Some D)) id (RI_X(x := v)) id (RI_X(x := v))" unfolding ri_maps_agree_def by simp
  show ?thesis by (rule ri_proc_subst_context_restriction, fact graph, fact wf, fact pair_at, fact ext, fact eu, fact ext, fact et, fact ag)
qed

lemma ri_payload_restrict_names:
  assumes pay: "ri_payload_resources G T k e u" and ext: "ri_ctx_extends J G"
    and sub: "ri_input_names e \<subseteq> dom J"
  shows "ri_payload_resources J T k e u"
proof (unfold ri_payload_resources_def, rule ballI)
  fix r assume rm: "r \<in> ri_resources k e"
  obtain D where dec: "G (ri_rho e r) = Some (RIValueKind D)" and adm: "ri_value_adm T (u r) D"
    using pay rm unfolding ri_payload_resources_def by blast
  have im: "ri_rho e r \<in> ri_rho e ` ri_resources k e" by (rule imageI, fact rm)
  have at: "ri_rho e r \<in> dom J" by (rule subsetD, fact sub, fact im[unfolded ri_rho_image])
  have decl: "J (ri_rho e r) = Some (RIValueKind D)" by (rule ri_ctx_restrict_decl, fact ext, fact at, fact dec)
  show "\<exists>E. J (ri_rho e r) = Some (RIValueKind E) \<and> ri_value_adm T (u r) E"
    by (rule exI[where x=D], rule conjI, fact decl, fact adm)
qed

lemma ri_prim_strengthen_names:
  assumes r: "ri_prim k G T P Q" and ext: "ri_ctx_extends J G" and sub: "ri_proc_names P \<subseteq> dom J"
  shows "ri_prim k J T P Q"
  using r ext sub
proof (induction arbitrary: J rule: ri_prim.induct)
  case (NCom G a m K n T P Q k)
  have names: "{a,m} \<union> ({a} \<union> (ri_proc_names P - {n})) \<subseteq> dom J"
    by (fact NCom.prems(2)[unfolded ri_names_par ri_names_nout ri_names_nin])
  have am: "a \<in> dom J" and mm: "m \<in> dom J" using names by blast+
  have a: "J a = Some RINameKind" by (rule ri_ctx_restrict_decl, fact NCom.prems(1), fact am, fact NCom.hyps(1))
  have m: "J m = Some K" by (rule ri_ctx_restrict_decl, fact NCom.prems(1), fact mm, fact NCom.hyps(2))
  have nf: "n \<notin> dom J" by (rule ri_ctx_extends_absent_small, fact NCom.prems(1), fact NCom.hyps(3))
  have ps: "ri_proc_names P \<subseteq> dom (J(n := Some K))" using names unfolding ri_scope_dom_update by blast
  have graph: "ri_proc_subst (J(n := Some K)) T J T (id(n := m)) RI_X P Q"
    by (rule ri_name_receive_restrict_actual, fact NCom.hyps(4), fact NCom.prems(1), fact nf, fact m, fact ps)
  show ?case by (rule ri_prim.NCom, fact a, fact m, fact nf, fact graph)
next
  case (Spawn G T P k)
  have sub: "ri_proc_names P \<subseteq> dom J" by (fact Spawn.prems(2)[unfolded ri_names_rep])
  show ?case by (rule ri_prim.Spawn, rule ri_proc_wf_restrict_names, fact Spawn.hyps, fact Spawn.prems(1), fact sub)
next
  case (NGTrue G c T P k)
  have ns: "ri_ncond_names c \<subseteq> dom J" and ps: "ri_proc_names P \<subseteq> dom J" using NGTrue.prems(2) unfolding ri_names_ng by blast+
  have guard: "ri_ncond_wf J c" by (rule ri_ncond_restrict, fact NGTrue.prems(1), fact ns, fact NGTrue.hyps(1))
  have wf: "ri_proc_wf J T P" by (rule ri_proc_wf_restrict_names, fact NGTrue.hyps(2), fact NGTrue.prems(1), fact ps)
  have verdict: "ri_nverdict J c = RITrue" unfolding ri_nverdict_def by (fact NGTrue.hyps(3)[unfolded ri_nverdict_def])
  show ?case by (rule ri_prim.NGTrue, fact guard, fact wf, fact verdict)
next
  case (NGFalse G c T P k)
  have ns: "ri_ncond_names c \<subseteq> dom J" and ps: "ri_proc_names P \<subseteq> dom J" using NGFalse.prems(2) unfolding ri_names_ng by blast+
  have guard: "ri_ncond_wf J c" by (rule ri_ncond_restrict, fact NGFalse.prems(1), fact ns, fact NGFalse.hyps(1))
  have wf: "ri_proc_wf J T P" by (rule ri_proc_wf_restrict_names, fact NGFalse.hyps(2), fact NGFalse.prems(1), fact ps)
  have verdict: "ri_nverdict J c = RIFalse" unfolding ri_nverdict_def by (fact NGFalse.hyps(3)[unfolded ri_nverdict_def])
  show ?case by (rule ri_prim.NGFalse, fact guard, fact wf, fact verdict)
next
  case (VGTrue T c G P k)
  have ps: "ri_proc_names P \<subseteq> dom J" by (fact VGTrue.prems(2)[unfolded ri_names_vg])
  show ?case by (rule ri_prim.VGTrue, fact VGTrue.hyps(1), rule ri_proc_wf_restrict_names, fact VGTrue.hyps(2), fact VGTrue.prems(1), fact ps, fact VGTrue.hyps(3))
next
  case (VGFalse T c G P k)
  have ps: "ri_proc_names P \<subseteq> dom J" by (fact VGFalse.prems(2)[unfolded ri_names_vg])
  show ?case by (rule ri_prim.VGFalse, fact VGFalse.hyps(1), rule ri_proc_wf_restrict_names, fact VGFalse.hyps(2), fact VGFalse.prems(1), fact ps, fact VGFalse.hyps(3))
next
  case (VSync k e rs G T u D x P Q)
  have ns: "(atom -` supp e) \<subseteq> dom J" and ps: "ri_proc_names P \<subseteq> dom J"
    using VSync.prems(2) unfolding ri_names_par ri_names_vin by blast+
  have es: "ri_input_names e \<subseteq> dom J" by (fact ns[unfolded ri_input_names_support])
  have ag: "ri_ctx_on G J (supp e)" by (rule ri_ctx_restrict_on_names, fact VSync.prems(1), fact ns)
  have dim: "ri_input_dim J e D" by (rule ri_input_dim_local, fact VSync.hyps(3), fact ag)
  have pay: "ri_payload_resources J T k e u" by (rule ri_payload_restrict_names, fact VSync.hyps(2), fact VSync.prems(1), fact es)
  have adm: "ri_value_adm T (ri_aggregate k e u) D" by (rule ri_aggregate_adm, fact dim, fact pay)
  have graph: "ri_proc_subst J (T(x := Some D)) J T id (RI_X(x := ri_aggregate k e u)) P Q"
    by (rule ri_value_receive_restrict_names, fact VSync.hyps(5), fact VSync.prems(1), fact VSync.hyps(4), fact adm, fact ps)
  show ?case by (rule ri_prim.VSync, fact VSync.hyps(1), fact pay, fact dim, fact VSync.hyps(4), fact graph)
qed

lemma ri_red_strengthen_names:
  assumes r: "ri_red k G T P Q" and ext: "ri_ctx_extends J G" and sub: "ri_proc_names P \<subseteq> dom J"
  shows "ri_red k J T P Q"
  using r ext sub
proof (induction arbitrary: J rule: ri_red.induct)
  case Prim show ?case by (rule ri_red.Prim, rule ri_prim_strengthen_names, fact Prim.hyps, fact Prim.prems(1), fact Prim.prems(2))
next
  case (ActLeft k G T P Q R)
  have ps: "ri_proc_names P \<subseteq> dom J" and rs: "ri_proc_names R \<subseteq> dom J" using ActLeft.prems(2) unfolding ri_names_par by blast+
  show ?case by (rule ri_red.ActLeft, rule ActLeft.IH, fact ActLeft.prems(1), fact ps,
      rule ri_proc_wf_restrict_names, fact ActLeft.hyps(2), fact ActLeft.prems(1), fact rs)
next
  case (ActRight G T R k P Q)
  have ps: "ri_proc_names P \<subseteq> dom J" and rs: "ri_proc_names R \<subseteq> dom J" using ActRight.prems(2) unfolding ri_names_par by blast+
  show ?case by (rule ri_red.ActRight, rule ri_proc_wf_restrict_names, fact ActRight.hyps(1), fact ActRight.prems(1), fact rs,
      rule ActRight.IH, fact ActRight.prems(1), fact ps)
next
  case (ActNew G T a k K P Q)
  have ps: "ri_proc_names P \<subseteq> dom (J(a := Some K))" using ActNew.prems(2) unfolding ri_names_new ri_scope_dom_update by blast
  have ext: "ri_ctx_extends (J(a := Some K)) (G(a := Some K))" by (rule ri_ctx_extends_update_same, fact ActNew.prems(1))
  have fj: "finite (dom J)" by (rule ri_ctx_extends_finite_small, fact ActNew.prems(1), fact ActNew.hyps(1))
  have af: "a \<notin> dom J" by (rule ri_ctx_extends_absent_small, fact ActNew.prems(1), fact ActNew.hyps(3))
  show ?case by (rule ri_red.ActNew, fact fj, fact ActNew.hyps(2), fact af, rule ActNew.IH, fact ext, fact ps)
next
  case (RedCong G T P P' k Q' Q)
  have pre: "ri_sc J T P P'" by (rule ri_sc_strengthen_names, fact RedCong.hyps(1), fact RedCong.prems(1), fact RedCong.prems(2))
  have ps: "ri_proc_names P' \<subseteq> dom J" using RedCong.prems(2) ri_sc_names[OF RedCong.hyps(1)] by metis
  have qs: "ri_proc_names Q' \<subseteq> dom J" by (rule subset_trans, rule ri_red_names_subset, fact RedCong.hyps(2), fact ps)
  have post: "ri_sc J T Q' Q" by (rule ri_sc_strengthen_names, fact RedCong.hyps(3), fact RedCong.prems(1), fact qs)
  show ?case by (rule ri_red.RedCong, fact pre, rule RedCong.IH, fact RedCong.prems(1), fact ps, fact post)
qed

lemma ri_red_star_strengthen_names:
  assumes r: "ri_red_star k G T P Q" and ext: "ri_ctx_extends J G" and sub: "ri_proc_names P \<subseteq> dom J"
  shows "ri_red_star k J T P Q"
  using r
proof (induction rule: rtranclp_induct)
  case base show ?case by (rule rtranclp.rtrancl_refl)
next
  case (step A B)
  have names: "ri_proc_names A \<subseteq> dom J" by (rule subset_trans, rule ri_red_star_names_subset, fact step.hyps(1), fact sub)
  have edge: "ri_red k J T A B" by (rule ri_red_strengthen_names, fact step.hyps(2), fact ext, fact names)
  show ?case by (rule rtranclp.rtrancl_into_rtrancl, fact step.IH, fact edge)
qed


section \<open>Pack Inert Trigger\<close>

(* Source theory: RI_Pack_Inert_Trigger (v1.1.0). Original body follows. *)

text \<open>Only subjects of trigger outputs are fresh, not their payloads.
  Inertness must therefore distinguish ordered ports. We use the actual
  reduction certificate, exclude every left-origin primitive slot, and
  localize the original primitive in the body without cancelling outputs.\<close>
lemma ri_pack_outputs_tags:
  "ri_active_tags (ri_pack_outputs c t hs :: 'd::fs ri_proc) \<subseteq> {RITagNOut}"
  by (induction hs) auto

lemma ri_nport_par_cases:
  assumes pub: "ri_nport_public (RIPPar P Q) i r a"
  shows "(\<exists>j. i = RIBLeft # j \<and> ri_nport_public P j r a) \<or>
    (\<exists>j. i = RIBRight # j \<and> ri_nport_public Q j r a)"
  using pub by (cases rule: ri_nport_public.cases) (auto simp: ri_proc.eq_iff)

lemma ri_pack_outputs_subject:
  assumes pub: "ri_nport_public (ri_pack_outputs c t hs :: 'd::fs ri_proc) i False a"
  shows "a \<in> t ` set hs"
  using pub
proof (induction hs arbitrary: i)
  case Nil show ?case using Nil.prems by (simp add: ri_nport_public_nonout)
next
  case (Cons h hs)
  have pub: "ri_nport_public (RIPPar (RIPNOut (t h) (c h)) (ri_pack_outputs c t hs) :: 'd ri_proc) i False a"
    by (fact Cons.prems[unfolded ri_pack_outputs.simps])
  from ri_nport_par_cases[OF pub] show ?case
  proof (elim disjE exE conjE)
    fix j assume "i = RIBLeft # j" and port: "ri_nport_public (RIPNOut (t h) (c h) :: 'd ri_proc) j False a"
    have eq: "a = t h" using port by simp
    show ?thesis using eq by simp
  next
    fix j assume "i = RIBRight # j" and port: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) j False a"
    have mem: "a \<in> t ` set hs" by (rule Cons.IH, fact port)
    show ?thesis using mem by simp
  qed
qed

lemma ri_cpar_slot_right_if_absent:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r" and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and slot: "(t,i) \<in> set (ri_primitive_slots p)" and absent: "t \<notin> ri_active_tags F"
  shows "\<exists>j. ri_record_prefix_origin r t i = RIBRight # j"
proof -
  have at: "ri_record_prefix_origin r t i \<in> ri_prefix_positions t (RIPPar F P)"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact slot)
  have empty: "ri_prefix_positions t F = {}" using absent unfolding ri_active_tags_def by simp
  show ?thesis using ri_cpar_prefix_partition[OF at] empty by blast
qed

text \<open>Crossing N-Com exposes the SAME public subject in the ordered
  sender port and in the actual receiver leaf of the original components.\<close>
lemma ri_cpar_crossing_receiver_name:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
  shows "ri_nport_public F i False a \<and> a \<in> ri_proc_names P"
proof -
  from ri_cpar_ncom_boundary[OF red leaf sender recv] obtain c q M where
    le: "L = RIPPar (RIPNOut a m) (RIPNIn a n K A)"
    and absent: "a \<notin> ri_boundary_binders (ri_red_path r)"
    and route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug (ri_red_path r) L) c M"
    and pair: "(RIBRight # j,ri_active_address (ri_red_path r) @ [RIBRight]) \<in> M"
    and pub: "ri_nport_public F i False a" by (elim exE conjE)
  have loc: "ri_leaf_public L [RIBRight] a" unfolding le by (simp add: ri_leaf_public_root ri_names_nin)
  have dst: "ri_leaf_public (ri_act_plug (ri_red_path r) L) (ri_active_address (ri_red_path r) @ [RIBRight]) a"
    unfolding ri_leaf_public_plug_iff by (rule conjI, fact loc, fact absent)
  have src: "ri_leaf_public (RIPPar F P) (RIBRight # j) a" by (rule ri_sc_leaf_public[OF route pair, THEN iffD2], fact dst)
  have pl: "ri_leaf_public P j a" using src by simp
  show ?thesis by (rule conjI, fact pub, rule ri_leaf_public_names, fact pl)
qed

lemma ri_pack_all_slots_right:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar (ri_pack_outputs c t hs) P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
  shows "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBRight # j"
proof (cases p)
  case (RIBPNCom a m n K A B)
  have leaf': "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)" by (fact leaf[unfolded RIBPNCom])
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagNIn \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  from ri_cpar_slot_right_if_absent[OF red leaf' ins no] obtain j where recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j" by (elim exE)
  have out: "\<exists>i. ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
  proof -
    from ri_cpar_slot_side[OF red leaf' os] show ?thesis
    proof (elim disjE)
      assume ex: "\<exists>i. ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
      from ex obtain i where sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i" by (elim exE)
      have both: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) i False a \<and> a \<in> ri_proc_names P"
        by (rule ri_cpar_crossing_receiver_name, fact red, fact leaf', fact sender, fact recv)
      have hit: "a \<in> t ` set hs" by (rule ri_pack_outputs_subject, fact both[THEN conjunct1])
      have bad: "a \<in> t ` set hs \<inter> ri_proc_names P" by (rule IntI, fact hit, fact both[THEN conjunct2])
      from bad fresh show ?thesis by blast
    next
      assume e: "\<exists>i. ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
      show ?thesis by (fact e)
    qed
  qed
  show ?thesis unfolding RIBPNCom using out recv by simp
next
  case (RIBPSpawn A)
  have slot: "(RITagRep,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPSpawn by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagRep \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagRep [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPSpawn using at by simp
next
  case (RIBPNGTrue d A)
  have slot: "(RITagNGuard,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPNGTrue by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagNGuard \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagNGuard [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPNGTrue using at by simp
next
  case (RIBPNGFalse d A)
  have slot: "(RITagNGuard,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPNGFalse by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagNGuard \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagNGuard [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPNGFalse using at by simp
next
  case (RIBPVGTrue d A)
  have slot: "(RITagVGuard,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPVGTrue by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagVGuard \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagVGuard [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPVGTrue using at by simp
next
  case (RIBPVGFalse d A)
  have slot: "(RITagVGuard,[]) \<in> set (ri_primitive_slots p)" unfolding RIBPVGFalse by simp
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  have no: "RITagVGuard \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags by auto
  have at: "\<exists>j. ri_record_prefix_origin r RITagVGuard [] = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact slot, fact no)
  show ?thesis unfolding RIBPVGFalse using at by simp
next
  case (RIBPVSync e D x A B rs v)
  have tags: "ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc) \<subseteq> {RITagNOut}" by (rule ri_pack_outputs_tags)
  show ?thesis
  proof (intro ballI)
    fix z assume mem: "z \<in> set (ri_primitive_slots p)"
    obtain tag i where z: "z = (tag,i)" by (cases z) auto
    have ti: "(tag,i) \<in> set (ri_primitive_slots p)" by (fact mem[unfolded z])
    have tag: "tag = RITagVOut \<or> tag = RITagVIn" using ti unfolding RIBPVSync by auto
    have no: "tag \<notin> ri_active_tags (ri_pack_outputs c t hs :: 'd ri_proc)" using tags tag by auto
    have at: "\<exists>j. ri_record_prefix_origin r tag i = RIBRight # j" by (rule ri_cpar_slot_right_if_absent, fact red, fact leaf, fact ti, fact no)
    show "(case z of (tag,i) \<Rightarrow> \<exists>j. ri_record_prefix_origin r tag i = RIBRight # j)" using at unfolding z by simp
  qed
qed

lemma ri_pack_outputs_red_reflect:
  assumes red: "ri_red k G T (RIPPar (ri_pack_outputs c t hs) P) V"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
  shows "\<exists>Y. ri_red k G T P Y \<and> ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V"
proof -
  from ri_red_cert_iff[THEN iffD1, OF red] obtain r where cert: "ri_red_cert k G T (RIPPar (ri_pack_outputs c t hs) P) V r" by (elim exE)
  from ri_red_cert_normalize[OF cert] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by blast
  have origins: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBRight # j"
    by (rule ri_pack_all_slots_right, fact cert, fact leaf, fact fresh)
  from ri_cpar_actual_internal_right[OF cert leaf origins] obtain C Y where step: "ri_red k G T P Y"
    and terminal: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) Y) V" by (elim exE conjE)
  show ?thesis by (rule exI[where x=Y], rule conjI, fact step, fact terminal)
qed


section \<open>Pack Tau\<close>

(* Source theory: RI_Pack_Tau (v1.1.0). Original body follows. *)

lemma ri_pack_restrict_red_forward:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and body: "ri_red k (ri_pack_open_env J H c hs) T P Q"
  shows "ri_red k J T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
  using fj ft dist inj dis decl body
proof (induction hs arbitrary: J)
  case Nil show ?case using Nil.prems(7) by simp
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(6) by (cases "H h") auto
  have nf: "c h \<notin> dom J" using Cons.prems(5) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(3) by auto+
  have it: "inj_on c (set hs)" using Cons.prems(4) unfolding inj_on_def by auto
  have notin_at: "c h \<notin> c ` set hs" using Cons.prems(4) ht unfolding inj_on_def by auto
  have dtail: "c ` set hs \<inter> dom (J(c h := Some K)) = {}" using Cons.prems(5) notin_at by auto
  have decltail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(6) by simp
  have big: "finite (dom (J(c h := Some K)))" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have inner: "ri_red k (ri_pack_open_env (J(c h := Some K)) H c hs) T P Q"
    by (fact Cons.prems(7)[unfolded ri_pack_open_env.simps hk])
  have red_tail: "ri_red k (J(c h := Some K)) T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs Q)"
    by (rule Cons.IH, fact big, fact Cons.prems(2), fact dt, fact it, fact dtail, fact decltail, fact inner)
  have red_at: "ri_red k J T (RIPNew (c h) K (ri_pack_restrict H c hs P)) (RIPNew (c h) K (ri_pack_restrict H c hs Q))"
    by (rule ri_red.ActNew, fact Cons.prems(1), fact Cons.prems(2), fact nf, fact red_tail)
  have kind_eq: "the (H h) = K" using hk by simp
  show ?case unfolding ri_pack_restrict.simps kind_eq by (fact red_at)
qed

lemma ri_pack_restrict_red_reflect:
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and body: "ri_red k J T (ri_pack_restrict H c hs P) V"
  shows "\<exists>W. ri_red k (ri_pack_open_env J H c hs) T P W \<and> ri_sc J T (ri_pack_restrict H c hs W) V"
  using fj ft dist inj dis decl body
proof (induction hs arbitrary: J V)
  case Nil
  have red_at: "ri_red k J T P V" by (fact Nil.prems(7)[unfolded ri_pack_restrict.simps])
  have sc_at: "ri_sc J T V V" by (rule ri_sc.SCRef, rule ri_red_subject, fact red_at)
  show ?case unfolding ri_pack_open_env.simps ri_pack_restrict.simps
    by (rule exI[where x=V], rule conjI, fact red_at, fact sc_at)
next
  case (Cons h hs)
  obtain K where hk: "H h = Some K" using Cons.prems(6) by (cases "H h") auto
  have nf: "c h \<notin> dom J" using Cons.prems(5) by auto
  have dt: "distinct hs" and ht: "h \<notin> set hs" using Cons.prems(3) by auto+
  have it: "inj_on c (set hs)" using Cons.prems(4) unfolding inj_on_def by auto
  have notin_at: "c h \<notin> c ` set hs" using Cons.prems(4) ht unfolding inj_on_def by auto
  have dtail: "c ` set hs \<inter> dom (J(c h := Some K)) = {}" using Cons.prems(5) notin_at by auto
  have decltail: "\<forall>j\<in>set hs. H j \<noteq> None" using Cons.prems(6) by simp
  have big: "finite (dom (J(c h := Some K)))" by (rule ri_ctx_update_finite, fact Cons.prems(1))
  have kind_eq: "the (H h) = K" using hk by simp
  have outer_at: "ri_red k J T (RIPNew (c h) K (ri_pack_restrict H c hs P)) V"
    by (fact Cons.prems(7)[unfolded ri_pack_restrict.simps kind_eq])
  from ri_seal_raw_tau_inversion[OF nf outer_at] obtain S where
    inner: "ri_red k (J(c h := Some K)) T (ri_pack_restrict H c hs P) S"
    and post: "ri_sc J T V (RIPNew (c h) K S)" by (elim exE conjE)
  from Cons.IH[OF big Cons.prems(2) dt it dtail decltail inner] obtain W where
    run_at: "ri_red k (ri_pack_open_env (J(c h := Some K)) H c hs) T P W"
    and sc_at: "ri_sc (J(c h := Some K)) T (ri_pack_restrict H c hs W) S" by (elim exE conjE)
  have lifted: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c hs W)) (RIPNew (c h) K S)"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact Cons.prems(2), fact nf, fact sc_at)
  have terminal: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c hs W)) V"
    by (rule ri_sc.SCTrans, fact lifted, rule ri_sc.SCSym, fact post)
  have run_full: "ri_red k (ri_pack_open_env J H c (h # hs)) T P W"
    unfolding ri_pack_open_env.simps(2) hk by (rule run_at)
  have terminal_full: "ri_sc J T (ri_pack_restrict H c (h # hs) W) V"
    unfolding ri_pack_restrict.simps(2) kind_eq by (rule terminal)
  show ?case by (rule exI[where x=W], rule conjI, fact run_full, fact terminal_full)
qed

lemma ri_pack_rep_after_red:
  assumes cp: "ri_config_rep G H T c P" and run_at: "ri_red_star k (ri_chart_env G H c) T P A"
  shows "ri_config_rep G H T c A"
  unfolding ri_config_rep_def
  by (rule conjI, rule ri_config_rep_world, fact cp, rule conjI, rule ri_config_rep_chart, fact cp,
      rule ri_red_star_subject, rule ri_config_rep_proc, fact cp, fact run_at)

lemma ri_pack_tau_forward:
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and red: "ri_red k (ri_chart_env G H c) T P A"
  shows "ri_red k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs A)"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  note layout = ri_pack_open_layout[OF cp tok dist sets]
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have run_at: "ri_red k ?L T P A" by (rule ri_red_weaken, fact red, fact layout(6), fact layout(2), fact layout(7), fact tex)
  have pkt: "ri_proc_wf ?L T (ri_pack_outputs c t hs)" by (rule ri_pack_outputs_wf, fact layout(6), fact layout(2), fact layout(8))
  have inner: "ri_red k ?L T (RIPPar (ri_pack_outputs c t hs) P) (RIPPar (ri_pack_outputs c t hs) A)"
    by (rule ri_red.ActRight, fact pkt, fact run_at)
  show ?thesis unfolding ri_pack_process_def
    by (rule ri_pack_restrict_red_forward, fact layout(1), fact layout(2), fact dist, fact layout(3), fact layout(4), fact layout(5), fact inner)
qed

lemma ri_pack_tau_reflect:
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and red: "ri_red k (ri_pack_env G H t) T (ri_pack_process H c t hs P) V"
  shows "\<exists>A. ri_red k (ri_chart_env G H c) T P A \<and> ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs A) V"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  have selftok: "ri_pack_trigger_ok G H c P P t" by (rule ri_pack_trigger_chart[OF cp cp, THEN iffD2], fact tok)
  note layout = ri_pack_open_layout[OF cp selftok dist sets]
  have fresh: "t ` set hs \<inter> ri_proc_names P = {}" using selftok unfolding ri_pack_trigger_ok_def ri_pack_forbidden_def sets by blast
  from ri_pack_restrict_red_reflect[OF layout(1) layout(2) dist layout(3) layout(4) layout(5) red[unfolded ri_pack_process_def]]
  obtain W where step_at: "ri_red k ?L T (RIPPar (ri_pack_outputs c t hs) P) W"
    and post: "ri_sc ?J T (ri_pack_restrict H c hs W) V" by (elim exE conjE)
  from ri_pack_outputs_red_reflect[OF step_at fresh] obtain A where
    inner: "ri_red k ?L T P A" and sc_at: "ri_sc ?L T (RIPPar (ri_pack_outputs c t hs) A) W" by (elim exE conjE)
  have actual: "ri_red k (ri_chart_env G H c) T P A"
    by (rule ri_red_strengthen_names, fact inner, fact layout(7), rule ri_proc_wf_names, rule ri_config_rep_proc, fact cp)
  have lift_at: "ri_sc ?J T (ri_pack_process H c t hs A) (ri_pack_restrict H c hs W)"
    unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc, fact layout(1), fact layout(2), fact dist, fact layout(3), fact layout(4), fact layout(5), fact sc_at)
  have terminal: "ri_sc ?J T (ri_pack_process H c t hs A) V" by (rule ri_sc.SCTrans, fact lift_at, fact post)
  show ?thesis by (rule exI[where x=A], rule conjI, fact actual, fact terminal)
qed

lemma ri_pack_tau_star_reflect:
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_chart_ok (ri_chart_env G H c) H t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and run_at: "ri_red_star k (ri_pack_env G H t) T (ri_pack_process H c t hs P) V"
  shows "\<exists>A. ri_red_star k (ri_chart_env G H c) T P A \<and> ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs A) V"
  using run_at
proof (induction rule: rtranclp_induct)
  case base
  have selftok: "ri_pack_trigger_ok G H c P P t" by (rule ri_pack_trigger_chart[OF cp cp, THEN iffD2], fact tok)
  have wf: "ri_proc_wf (ri_pack_env G H t) T (ri_pack_process H c t hs P)" by (rule ri_pack_process_wf, fact cp, fact selftok, fact dist, fact sets)
  show ?case by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule ri_sc.SCRef, fact wf)
next
  case (step V W)
  from step.IH obtain A where path_at: "ri_red_star k (ri_chart_env G H c) T P A"
    and pre: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs A) V" by (elim exE conjE)
  have ca: "ri_config_rep G H T c A" by (rule ri_pack_rep_after_red, fact cp, fact path_at)
  have run: "ri_red k (ri_pack_env G H t) T (ri_pack_process H c t hs A) W"
    by (rule ri_red.RedCong, fact pre, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
  from ri_pack_tau_reflect[OF ca tok dist sets run] obtain B where next_at: "ri_red k (ri_chart_env G H c) T A B"
    and post: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs B) W" by (elim exE conjE)
  have full: "ri_red_star k (ri_chart_env G H c) T P B" by (rule rtranclp.rtrancl_into_rtrancl, fact path_at, fact next_at)
  show ?case by (rule exI[where x=B], rule conjI, fact full, fact post)
qed

text \<open>Pack9 Tau. The attack is lifted into the original EWBC; every
  defender step is reflected using actual primitive provenance, not an
  assumption that adding a packet is cancellative.\<close>
theorem ri_pack_candidate_tau:
  assumes rel: "ri_pack_candidate k G H T X Y"
  shows "ri_nwss_tau_at k (ri_pack_candidate k) G H T X Y"
proof -
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    and tok: "ri_pack_trigger_ok G H c P Q t" and dist: "distinct hs" and sets: "set hs = dom H"
    and ew: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs Q)"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have tc: "ri_chart_ok (ri_chart_env G H c) H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  show ?thesis unfolding ri_nwss_tau_at_def
  proof (intro allI impI)
    fix A assume attack: "ri_sem_tau k G H T X A"
    from ri_sem_tau_rep[OF cp, THEN iffD1, OF attack[unfolded xx]] obtain P1 where
      run_at: "ri_red k (ri_chart_env G H c) T P P1" and aa: "A = ri_config_class G H T c P1" by (elim exE conjE)
    have ca: "ri_config_rep G H T c P1" by (rule ri_pack_rep_after_red, fact cp, rule r_into_rtranclp, fact run_at)
    have lifted: "ri_red k (ri_pack_env G H t) T (ri_pack_process H c t hs P) (ri_pack_process H c t hs P1)"
      by (rule ri_pack_tau_forward, fact cp, fact tok, fact dist, fact sets, fact run_at)
    from ri_weak_equiv_red_step[OF ew lifted] obtain W where
      defend: "ri_red_star k (ri_pack_env G H t) T (ri_pack_process H c t hs Q) W"
      and related: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P1) W" by (elim exE conjE)
    from ri_pack_tau_star_reflect[OF cq tc dist sets defend] obtain Q1 where
      run_q: "ri_red_star k (ri_chart_env G H c) T Q Q1"
      and post: "ri_sc (ri_pack_env G H t) T (ri_pack_process H c t hs Q1) W" by (elim exE conjE)
    have cb: "ri_config_rep G H T c Q1" by (rule ri_pack_rep_after_red, fact cq, fact run_q)
    have newtok: "ri_pack_trigger_ok G H c P1 Q1 t" by (rule ri_pack_trigger_chart[OF ca cb, THEN iffD2], fact tc)
    have ew1: "ri_ewbc k (ri_pack_env G H t) T (ri_pack_process H c t hs P1) (ri_pack_process H c t hs Q1)"
      by (rule ri_weak_equiv_trans, fact related, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact post)
    let ?B = "ri_config_class G H T c Q1"
    have sem_run: "ri_sem_tau_star k G H T Y ?B" unfolding yy
      by (rule ri_sem_tau_star_rep[OF cq, THEN iffD2], rule exI[where x=Q1], rule conjI, fact run_q, rule refl)
    have pack_at: "ri_pack_candidate k G H T A ?B" unfolding ri_pack_candidate_def
      by (rule exI[where x=c], rule exI[where x=P1], rule exI[where x=Q1], rule exI[where x=t], rule exI[where x=hs],
          rule conjI, fact ca, rule conjI, fact cb, rule conjI, fact aa, rule conjI, rule refl,
          rule conjI, fact newtok, rule conjI, fact dist, rule conjI, fact sets, fact ew1)
    show "\<exists>B. ri_sem_tau_star k G H T Y B \<and> ri_pack_candidate k G H T A B"
      by (rule exI[where x="?B"], rule conjI, fact sem_run, fact pack_at)
  qed
qed

end
