theory RI_Completion_Owner_Trace
  imports RI_Completion_Packet_Record
    RI_Causal_Cross_Provider_Packet
begin

section \<open>Active Owner Record\<close>

(* Source theory: RI_RC_B_Active_Owner_Record (v1.1.0). Original body follows. *)

text \<open>Unlike the live-output lemma, extraction here does not require
that the coordinate still occurs in the local reduct. The frame is
fixed by the supplied certificate. This is necessary for suffixes in
which the selected name becomes vacuous.\<close>
lemma ri_rc_b_frame_owner_extract:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and bound: "a \<in> ri_boundary_binders C"
    and decl: "H a = Some K" and wf: "ri_proc_wf H U P"
  shows "ri_owner_extract G T a K (ri_act_plug C P) (ri_act_plug (ri_open_selected_frame a C) P)"
  using ctx bound decl wf
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case using AHole.prems(1) by simp
next
  case (ALeft G T C H U S)
  have mem: "a \<in> ri_boundary_binders C" by (fact ALeft.prems(1)[unfolded ri_boundary_binders.simps])
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps
    by (rule ri_owner_extract.OELeft, rule ALeft.IH[OF mem ALeft.prems(2,3)], fact ALeft.hyps(2))
next
  case (ARight G T S C H U)
  have mem: "a \<in> ri_boundary_binders C" by (fact ARight.prems(1)[unfolded ri_boundary_binders.simps])
  show ?case unfolding ri_act_plug.simps ri_open_selected_frame.simps
    by (rule ri_owner_extract.OERight, fact ARight.hyps(1), rule ARight.IH[OF mem ARight.prems(2,3)])
next
  case (ANew G T n L C H U)
  show ?case
  proof (cases "a = n")
    case True
    have dis: "dom (G(n := Some L)) \<inter> ri_boundary_binders C = {}"
      by (rule ri_prefix_context_binders_disjoint, fact ANew.hyps(4))
    have absent: "n \<notin> ri_boundary_binders C" using dis unfolding ri_scope_dom_update by auto
    have look: "H n = (G(n := Some L)) n" by (rule ri_boundary_context_decl, fact ANew.hyps(4), fact absent)
    have kind: "K = L" using ANew.prems(2)[unfolded True] look by simp
    have body: "ri_proc_wf (G(n := Some L)) T (ri_act_plug C P)" by (rule ri_act_plug_wf[OF ANew.hyps(4) ANew.prems(3)])
    have opened_n: "ri_open_selected_frame n (RIANew n L # C) = C" by simp
    show ?thesis
      by (simp only: True kind opened_n ri_act_plug.simps,
          rule ri_owner_extract.OEHere, fact ANew.hyps(3), fact body)
  next
    case False
    have mem: "a \<in> ri_boundary_binders C" using ANew.prems(1) False by simp
    have opened: "ri_open_selected_frame a (RIANew n L # C) = RIANew n L # ri_open_selected_frame a C" using False by simp
    show ?thesis by (simp only: opened ri_act_plug.simps,
        rule ri_owner_extract.OENew, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), rule ANew.IH[OF mem ANew.prems(2,3)])
  qed
qed

text \<open>Opening the named frame of the actual normalized record
retains the complete original primitive package and both original SC
routes. The reclosed opened endpoints are structurally congruent to the
actual outer endpoints. This does not assert that an arbitrary earlier
owner presentation has already been transported to this frame.\<close>
theorem ri_rc_b_open_actual_frame:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_red_cert k G T P Q r" and leaf: "ri_red_leaf r = (H,U,L,R,p)"
    and bound: "a \<in> ri_boundary_binders (ri_red_path r)" and decl: "H a = Some K"
  shows "\<exists>c d s A B.
    ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r) \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r) \<and>
    (\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r) \<and>
    (\<forall>t. ri_prefix_route t d = ri_red_prefix_post t r) \<and>
    A = ri_act_plug (ri_open_selected_frame a (ri_red_path r)) L \<and>
    B = ri_act_plug (ri_open_selected_frame a (ri_red_path r)) R \<and>
    ri_owner_extract G T a K (ri_act_plug (ri_red_path r) L) A \<and>
    ri_owner_extract G T a K (ri_act_plug (ri_red_path r) R) B \<and>
    ri_red_cert k (G(a := Some K)) T A B s \<and>
    ri_red_leaf s = ri_red_leaf r \<and>
    ri_sc G T P (RIPNew a K A) \<and> ri_sc G T (RIPNew a K B) Q"
proof -
  let ?C = "ri_red_path r"
  let ?Opened = "ri_open_selected_frame a ?C"
  let ?A = "ri_act_plug ?Opened L"
  let ?B = "ri_act_plug ?Opened R"
  from ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf] obtain c d where
    ctx: "ri_act_wf G T ?C H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug ?C L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug ?C R) Q d (ri_red_post_route r)"
    and pre_routes: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r"
    and post_routes: "\<forall>t. ri_prefix_route t d = ri_red_prefix_post t r" by (elim exE conjE)
  note typed = ri_prim_typed[OF ri_prim_cert_forget[OF prim]]
  have source_owner: "ri_owner_extract G T a K (ri_act_plug ?C L) ?A"
    by (rule ri_rc_b_frame_owner_extract[OF ctx bound decl typed[THEN conjunct1]])
  have target_owner: "ri_owner_extract G T a K (ri_act_plug ?C R) ?B"
    by (rule ri_rc_b_frame_owner_extract[OF ctx bound decl typed[THEN conjunct2]])
  have opened: "ri_act_wf (G(a := Some K)) T ?Opened H U"
    by (rule ri_causal_open_selected_wf[OF ctx bound decl])
  let ?Record = "RIBRAct ?Opened (RIBRPrim (H,U,L,R,p))"
  have step_at: "ri_red_cert k (G(a := Some K)) T ?A ?B ?Record"
    by (rule ri_red_cert.RecAct, fact opened, rule ri_red_cert.RecPrim, fact prim)
  have same: "ri_red_leaf ?Record = ri_red_leaf r" unfolding leaf by simp
  have close_source: "ri_sc G T P (RIPNew a K ?A)"
    by (rule ri_sc.SCTrans, rule ri_sc_route_forget, fact pre, rule ri_owner_extract_reclose, fact source_owner)
  have close_target: "ri_sc G T (RIPNew a K ?B) Q"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_owner_extract_reclose, fact target_owner, rule ri_sc_route_forget, fact post)
  show ?thesis by (rule exI[where x=c], rule exI[where x=d], rule exI[where x="?Record"], rule exI[where x="?A"], rule exI[where x="?B"],
      rule conjI, fact pre, rule conjI, fact post, rule conjI, fact pre_routes, rule conjI, fact post_routes,
      rule conjI, rule refl, rule conjI, rule refl, rule conjI, fact source_owner, rule conjI, fact target_owner,
      rule conjI, fact step_at, rule conjI, fact same, rule conjI, fact close_source, fact close_target)
qed


section \<open>Record Core\<close>

(* Source theory: RI_RC_B_Record_Core (v1.1.0). Original body follows. *)

text \<open>Transport of the actual primitive data. The resource enumeration
  and each slot index are unchanged. In particular this is not just a
  relation on primitive tags or on the endpoints of a reduction.\<close>
fun ri_rc_b_move_prim :: "perm \<Rightarrow> 'd::fs ri_prim_record \<Rightarrow> 'd ri_prim_record" where
  "ri_rc_b_move_prim q (RIBPNCom a m n K P Q) = RIBPNCom (q \<bullet> a) (q \<bullet> m) (q \<bullet> n) K (q \<bullet> P) (q \<bullet> Q)"
| "ri_rc_b_move_prim q (RIBPSpawn P) = RIBPSpawn (q \<bullet> P)"
| "ri_rc_b_move_prim q (RIBPNGTrue c P) = RIBPNGTrue (q \<bullet> c) (q \<bullet> P)"
| "ri_rc_b_move_prim q (RIBPNGFalse c P) = RIBPNGFalse (q \<bullet> c) (q \<bullet> P)"
| "ri_rc_b_move_prim q (RIBPVGTrue c P) = RIBPVGTrue (q \<bullet> c) (q \<bullet> P)"
| "ri_rc_b_move_prim q (RIBPVGFalse c P) = RIBPVGFalse (q \<bullet> c) (q \<bullet> P)"
| "ri_rc_b_move_prim q (RIBPVSync e D x P Q rs u) = RIBPVSync (q \<bullet> e) D (q \<bullet> x) (q \<bullet> P) (q \<bullet> Q) rs (\<lambda>r. q \<bullet> u r)"

fun ri_rc_b_move_leaf :: "perm \<Rightarrow> 'd::fs ri_leaf_record \<Rightarrow> 'd ri_leaf_record" where
  "ri_rc_b_move_leaf q (G,T,L,R,p) = (q \<bullet> G,q \<bullet> T,q \<bullet> L,q \<bullet> R,ri_rc_b_move_prim q p)"

fun ri_rc_b_name_avoid :: "'d ri_prim_record \<Rightarrow> ri_name set" where
  "ri_rc_b_name_avoid (RIBPNCom a m n K P Q) = {n}"
| "ri_rc_b_name_avoid (RIBPSpawn P) = {}"
| "ri_rc_b_name_avoid (RIBPNGTrue c P) = {}"
| "ri_rc_b_name_avoid (RIBPNGFalse c P) = {}"
| "ri_rc_b_name_avoid (RIBPVGTrue c P) = {}"
| "ri_rc_b_name_avoid (RIBPVGFalse c P) = {}"
| "ri_rc_b_name_avoid (RIBPVSync e D x P Q rs u) = {}"

lemma ri_rc_b_name_avoid_finite: "finite (ri_rc_b_name_avoid p)"
  by (cases p) simp_all

lemma ri_rc_b_move_slots:
  "ri_primitive_slots (ri_rc_b_move_prim q p) = ri_primitive_slots p"
  by (cases p) simp_all

text \<open>Only explicit coordinate permutations and weakening of the
  local name interface are allowed. Neither constructor chooses another
  payload, provider, receive graph, or guard. The transitive constructor
  permits the two coordinate refreshes needed to open an arbitrary
  nominal presentation.\<close>
inductive ri_rc_b_leaf_core :: "ri_name set \<Rightarrow> 'd::fs ri_leaf_record \<Rightarrow> 'd ri_leaf_record \<Rightarrow> bool" for F where
  CoreRefl: "ri_rc_b_leaf_core F l l"
| CorePerm: "ri_name_only_perm q \<Longrightarrow> (\<forall>a\<in>F. q \<bullet> a = a) \<Longrightarrow> ri_rc_b_leaf_core F l (ri_rc_b_move_leaf q l)"
| CoreWeak: "ri_ctx_extends G H \<Longrightarrow> ri_rc_b_leaf_core F (G,T,L,R,p) (H,T,L,R,p)"
| CoreTrans: "ri_rc_b_leaf_core F l m \<Longrightarrow> ri_rc_b_leaf_core F m n \<Longrightarrow> ri_rc_b_leaf_core F l n"

fun ri_rc_b_leaf_slots :: "'d ri_leaf_record \<Rightarrow> (ri_prefix_tag \<times> ri_boundary_path) list" where
  "ri_rc_b_leaf_slots (G,T,L,R,p) = ri_primitive_slots p"

lemma ri_rc_b_core_slots:
  assumes "ri_rc_b_leaf_core F l m"
  shows "ri_rc_b_leaf_slots l = ri_rc_b_leaf_slots m"
  using assms
proof (induction rule: ri_rc_b_leaf_core.induct)
  case CoreRefl show ?case by simp
next
  case (CorePerm q l)
  obtain G T L R p where leaf_at: "l = (G,T,L,R,p)" by (metis prod.exhaust)
  show ?case unfolding leaf_at ri_rc_b_move_leaf.simps ri_rc_b_leaf_slots.simps by (simp only: ri_rc_b_move_slots)
next
  case CoreWeak show ?case by simp
next
  case CoreTrans show ?case by (rule trans, fact CoreTrans.IH(1), fact CoreTrans.IH(2))
qed

lemma ri_rc_b_prim_cert_vsync_perm:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes en0: "ri_provider_enum k e rs" and pay0: "ri_payload_resources G T k e u"
    and dim0: "ri_input_dim G e D" and fr0: "x \<notin> dom T"
    and r0: "ri_proc_subst G (T(x := Some D)) G T id (RI_X(x := ri_aggregate k e u)) P Q"
  shows "ri_prim_cert k (p \<bullet> G) (p \<bullet> T)
    (p \<bullet> RIPPar (ri_provider_list e u rs) (RIPVIn e x P)) (p \<bullet> Q)
    (ri_rc_b_move_prim p (RIBPVSync e D x P Q rs u))"
proof -
  have wf: "ri_proc_wf G T Q" by (rule ri_proc_subst_target, fact r0)
  note fin = ri_proc_wf_finite[OF wf]
  have en: "ri_provider_enum k (p \<bullet> e) rs"
    unfolding ri_provider_enum_perm by (fact en0)
  have sub: "set rs \<subseteq> ri_resources k e" using en0 unfolding ri_provider_enum_def by simp
  have prov: "ri_provider_list (p \<bullet> e) (\<lambda>r. p \<bullet> u r) rs =
      p \<bullet> (ri_provider_list e u rs :: 'd ri_proc)"
    by (rule ri_provider_list_perm, fact sub)
  have received: "ri_proc_subst (p \<bullet> G) ((p \<bullet> T)(p \<bullet> x := Some D))
      (p \<bullet> G) (p \<bullet> T) id (RI_X(p \<bullet> x := p \<bullet> ri_aggregate k e u))
      (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_value_receive_perm, fact r0)
  have step_at: "ri_prim_cert k (p \<bullet> G) (p \<bullet> T)
      (RIPPar (ri_provider_list (p \<bullet> e) (\<lambda>r. p \<bullet> u r) rs)
        (RIPVIn (p \<bullet> e) (p \<bullet> x) (p \<bullet> P))) (p \<bullet> Q)
      (RIBPVSync (p \<bullet> e) D (p \<bullet> x) (p \<bullet> P) (p \<bullet> Q) rs (\<lambda>r. p \<bullet> u r))"
    by (rule ri_prim_cert.VSync, fact en,
        rule ri_payload_resources_perm, fact fin[THEN conjunct2], fact pay0,
        rule ri_input_dim_perm_forward, fact fin[THEN conjunct1], fact dim0,
        rule ri_ctx_absent_perm, fact fr0,
        unfold ri_aggregate_perm, fact received)
  show ?thesis unfolding ri_proc.perm_simps ri_rc_b_move_prim.simps by (fact step_at[unfolded prov])
qed

lemma ri_rc_b_prim_cert_perm:
  assumes step_at: "ri_prim_cert k G T P Q r"
  shows "ri_prim_cert k (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) (ri_rc_b_move_prim p r)"
  using step_at
proof (induction rule: ri_prim_cert.induct)
  case NCom
  show ?case unfolding ri_rc_b_move_prim.simps ri_proc.perm_simps permute_pure
    by (rule ri_prim_cert.NCom,
        rule ri_ctx_decl_perm, fact NCom.hyps(1), rule ri_ctx_decl_perm, fact NCom.hyps(2),
        rule ri_ctx_absent_perm, fact NCom.hyps(3), rule ri_name_receive_perm, fact NCom.hyps(4))
next
  case Spawn
  show ?case unfolding ri_rc_b_move_prim.simps ri_proc.perm_simps
    by (rule ri_prim_cert.Spawn, rule ri_proc_wf_perm_forward, fact Spawn.hyps)
next
  case NGTrue
  note fin = ri_proc_wf_finite[OF NGTrue.hyps(2)]
  show ?case unfolding ri_rc_b_move_prim.simps ri_proc.perm_simps
    by (rule ri_prim_cert.NGTrue, rule ri_ncond_wf_perm_forward, fact fin[THEN conjunct1], fact NGTrue.hyps(1),
        rule ri_proc_wf_perm_forward, fact NGTrue.hyps(2), unfold ri_nverdict_perm, fact NGTrue.hyps(3))
next
  case NGFalse
  note fin = ri_proc_wf_finite[OF NGFalse.hyps(2)]
  show ?case unfolding ri_rc_b_move_prim.simps ri_proc.perm_simps
    by (rule ri_prim_cert.NGFalse, rule ri_ncond_wf_perm_forward, fact fin[THEN conjunct1], fact NGFalse.hyps(1),
        rule ri_proc_wf_perm_forward, fact NGFalse.hyps(2), unfold ri_nverdict_perm, fact NGFalse.hyps(3))
next
  case VGTrue
  note fin = ri_proc_wf_finite[OF VGTrue.hyps(2)]
  show ?case unfolding ri_rc_b_move_prim.simps ri_proc.perm_simps
    by (rule ri_prim_cert.VGTrue, rule ri_vcond_wf_perm_forward, fact fin[THEN conjunct2], fact VGTrue.hyps(1),
        rule ri_proc_wf_perm_forward, fact VGTrue.hyps(2), rule ri_vverdict_true_perm_forward, fact fin[THEN conjunct2], fact VGTrue.hyps(3))
next
  case VGFalse
  note fin = ri_proc_wf_finite[OF VGFalse.hyps(2)]
  show ?case unfolding ri_rc_b_move_prim.simps ri_proc.perm_simps
    by (rule ri_prim_cert.VGFalse, rule ri_vcond_wf_perm_forward, fact fin[THEN conjunct2], fact VGFalse.hyps(1),
        rule ri_proc_wf_perm_forward, fact VGFalse.hyps(2), rule ri_vverdict_false_perm_forward, fact fin[THEN conjunct2], fact VGFalse.hyps(3))
next
  case VSync
  show ?case by (rule ri_rc_b_prim_cert_vsync_perm, fact VSync.hyps(1), fact VSync.hyps(2), fact VSync.hyps(3), fact VSync.hyps(4), fact VSync.hyps(5))
qed

text \<open>Fresh name weakening keeps the primitive data literally fixed.
  The avoidance set excludes the one printed input binder of N-Com;
  V-Sync binds a value variable, so it needs no name refresh here.\<close>
lemma ri_rc_b_prim_cert_weaken_fresh:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_prim_cert k G T P Q p" and hf: "finite (dom H)"
    and ext: "ri_ctx_extends G H" and avoid: "ri_rc_b_name_avoid p \<inter> dom H = {}"
  shows "ri_prim_cert k H T P Q p"
  using edge ext avoid
proof (induction rule: ri_prim_cert.induct)
  case (NCom G a m K n T P Q k)
  note typed = ri_ncom_typed[OF NCom.hyps]
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], fact typed[THEN conjunct2])
  have nf: "n \<notin> dom H" using NCom.prems(2) by simp
  have ch: "H a = Some RINameKind" by (rule ri_ctx_extends_at, fact NCom.prems(1), fact NCom.hyps(1))
  have gm: "H m = Some K" by (rule ri_ctx_extends_at, fact NCom.prems(1), fact NCom.hyps(2))
  have graph: "ri_proc_subst (H(n := Some K)) T H T (id(n := m)) RI_X P Q"
    by (rule ri_name_receive_weaken, fact NCom.hyps(4), fact hf, fact ft, fact NCom.prems(1), simp add: ri_ctx_extends_def, fact nf, fact gm)
  show ?case by (rule ri_prim_cert.NCom, fact ch, fact gm, fact nf, fact graph)
next
  case Spawn
  show ?case by (rule ri_prim_cert.Spawn, rule ri_proc_wf_weaken, fact Spawn.hyps, fact hf,
    rule ri_proc_wf_finite[THEN conjunct2], fact Spawn.hyps, fact Spawn.prems(1), simp add: ri_ctx_extends_def)
next
  case NGTrue
  note fin = ri_proc_wf_finite[OF NGTrue.hyps(2)]
  show ?case by (rule ri_prim_cert.NGTrue,
    rule ri_ncond_wf_weaken, fact fin[THEN conjunct1], fact hf, fact NGTrue.prems(1), fact NGTrue.hyps(1),
    rule ri_proc_wf_weaken, fact NGTrue.hyps(2), fact hf, fact fin[THEN conjunct2], fact NGTrue.prems(1), simp add: ri_ctx_extends_def,
    unfold ri_nverdict_def, fact NGTrue.hyps(3)[unfolded ri_nverdict_def])
next
  case NGFalse
  note fin = ri_proc_wf_finite[OF NGFalse.hyps(2)]
  show ?case by (rule ri_prim_cert.NGFalse,
    rule ri_ncond_wf_weaken, fact fin[THEN conjunct1], fact hf, fact NGFalse.prems(1), fact NGFalse.hyps(1),
    rule ri_proc_wf_weaken, fact NGFalse.hyps(2), fact hf, fact fin[THEN conjunct2], fact NGFalse.prems(1), simp add: ri_ctx_extends_def,
    unfold ri_nverdict_def, fact NGFalse.hyps(3)[unfolded ri_nverdict_def])
next
  case VGTrue
  show ?case by (rule ri_prim_cert.VGTrue, fact VGTrue.hyps(1), rule ri_proc_wf_weaken, fact VGTrue.hyps(2), fact hf,
    rule ri_proc_wf_finite[THEN conjunct2], fact VGTrue.hyps(2), fact VGTrue.prems(1), simp add: ri_ctx_extends_def, fact VGTrue.hyps(3))
next
  case VGFalse
  show ?case by (rule ri_prim_cert.VGFalse, fact VGFalse.hyps(1), rule ri_proc_wf_weaken, fact VGFalse.hyps(2), fact hf,
    rule ri_proc_wf_finite[THEN conjunct2], fact VGFalse.hyps(2), fact VGFalse.prems(1), simp add: ri_ctx_extends_def, fact VGFalse.hyps(3))
next
  case (VSync k e rs G T u D x P Q)
  have ft: "finite (dom T)" by (rule ri_proc_wf_finite[THEN conjunct2], rule ri_proc_subst_target, fact VSync.hyps(5))
  have pay: "ri_payload_resources H T k e u" by (rule ri_payload_resources_weaken, fact VSync.hyps(2), fact VSync.prems(1), simp add: ri_ctx_extends_def)
  have dim: "ri_input_dim H e D" by (rule ri_input_dim_weaken, fact VSync.hyps(3), fact VSync.prems(1))
  have adm: "ri_value_adm T (ri_aggregate k e u) D" by (rule ri_aggregate_adm, fact dim, fact pay)
  have graph: "ri_proc_subst H (T(x := Some D)) H T id (RI_X(x := ri_aggregate k e u)) P Q"
    by (rule ri_value_receive_weaken, fact VSync.hyps(5), fact hf, fact ft, fact VSync.prems(1), simp add: ri_ctx_extends_def, fact VSync.hyps(4), fact adm)
  show ?case by (rule ri_prim_cert.VSync, fact VSync.hyps(1), fact pay, fact dim, fact VSync.hyps(4), fact graph)
qed


section \<open>Record Transport\<close>

(* Source theory: RI_RC_B_Record_Transport (v1.1.0). Original body follows. *)

lemma ri_rc_b_record_wrap:
  assumes pre: "ri_sc G T A P" and edge: "ri_red_cert k G T P Q r" and post: "ri_sc G T Q B"
  shows "\<exists>s. ri_red_cert k G T A B s \<and> ri_red_leaf s = ri_red_leaf r"
proof -
  from ri_sc_route_exists[OF pre] obtain c M where c: "ri_sc_route G T A P c M" by (elim exE)
  from ri_sc_route_exists[OF post] obtain d N where d: "ri_sc_route G T Q B d N" by (elim exE)
  show ?thesis by (rule exI[where x="RIBRCong c M r d N"], rule conjI, rule ri_red_cert.RecCong, fact c, fact edge, fact d, simp)
qed

lemma ri_rc_b_record_pre:
  assumes pre: "ri_sc G T A P" and edge: "ri_red_cert k G T P Q r"
  shows "\<exists>s. ri_red_cert k G T A Q s \<and> ri_red_leaf s = ri_red_leaf r"
  by (rule ri_rc_b_record_wrap, fact pre, fact edge, rule ri_sc.SCRef, rule ri_red_subject, rule ri_red_cert_forget, fact edge)

lemma ri_rc_b_normal_record:
  assumes ctx: "ri_act_wf G T C H U" and prim: "ri_prim_cert k H U L R p"
  shows "ri_red_cert k G T (ri_act_plug C L) (ri_act_plug C R) (RIBRAct C (RIBRPrim (H,U,L,R,p)))"
  by (rule ri_red_cert.RecAct, fact ctx, rule ri_red_cert.RecPrim, fact prim)

lemma ri_rc_b_record_perm:
  assumes edge: "ri_red_cert k G T P Q r"
  shows "\<exists>s. ri_red_cert k (q \<bullet> G) (q \<bullet> T) (q \<bullet> P) (q \<bullet> Q) s \<and>
    ri_red_leaf s = ri_rc_b_move_leaf q (ri_red_leaf r)"
proof -
  obtain H U L R p where leaf_at: "ri_red_leaf r = (H,U,L,R,p)" by (metis prod.exhaust)
  from ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf_at] obtain c d where
    ctx: "ri_act_wf G T (ri_red_path r) H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)" by (elim exE conjE)
  let ?C = "ri_act_transport q (ri_red_path r)"
  let ?Record = "(RIBRAct ?C (RIBRPrim (q \<bullet> H,q \<bullet> U,q \<bullet> L,q \<bullet> R,ri_rc_b_move_prim q p)) :: _ ri_red_record)"
  have norm: "ri_red_cert k (q \<bullet> G) (q \<bullet> T) (ri_act_plug ?C (q \<bullet> L)) (ri_act_plug ?C (q \<bullet> R)) ?Record"
    by (rule ri_rc_b_normal_record, rule ri_act_wf_perm_forward, fact ctx, rule ri_rc_b_prim_cert_perm, fact prim)
  have left_at: "ri_sc (q \<bullet> G) (q \<bullet> T) (q \<bullet> P) (ri_act_plug ?C (q \<bullet> L))"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule ri_sc_route_forget, fact pre)
  have right_at: "ri_sc (q \<bullet> G) (q \<bullet> T) (ri_act_plug ?C (q \<bullet> R)) (q \<bullet> Q)"
    unfolding ri_act_plug_perm by (rule ri_sc_perm_forward, rule ri_sc_route_forget, fact post)
  from ri_sc_route_exists[OF left_at] obtain c_move M_move where
    pre_move: "ri_sc_route (q \<bullet> G) (q \<bullet> T) (q \<bullet> P) (ri_act_plug ?C (q \<bullet> L)) c_move M_move"
    by (elim exE)
  from ri_sc_route_exists[OF right_at] obtain d_move N_move where
    post_move: "ri_sc_route (q \<bullet> G) (q \<bullet> T) (ri_act_plug ?C (q \<bullet> R)) (q \<bullet> Q) d_move N_move"
    by (elim exE)
  let ?WrappedRecord = "RIBRCong c_move M_move ?Record d_move N_move"
  have moved: "ri_red_cert k (q \<bullet> G) (q \<bullet> T) (q \<bullet> P) (q \<bullet> Q) ?WrappedRecord"
    by (rule ri_red_cert.RecCong, fact pre_move, fact norm, fact post_move)
  have data_eq: "ri_red_leaf ?WrappedRecord = ri_rc_b_move_leaf q (ri_red_leaf r)"
    unfolding leaf_at by (simp only: ri_red_leaf.simps ri_rc_b_move_leaf.simps)
  show ?thesis by (rule exI[where x="?WrappedRecord"], rule conjI, fact moved, fact data_eq)
qed

lemma ri_rc_b_act_weaken_fresh:
  assumes ctx: "ri_act_wf G T C H U" and fresh: "a \<notin> dom H"
  shows "ri_act_wf (G(a := Some K)) T C (H(a := Some K)) U"
  using ctx fresh
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case by (rule ri_act_wf.AHole, rule ri_ctx_update_finite, fact AHole.hyps(1), fact AHole.hyps(2))
next
  case (ALeft G T C H U S)
  have nf: "a \<notin> dom G" using ALeft.prems ri_ctx_extension_domain[OF ri_act_name_extension[OF ALeft.hyps(1)]] by blast
  show ?case by (rule ri_act_wf.ALeft, rule ALeft.IH, fact ALeft.prems, rule ri_owner_weaken_one, fact ALeft.hyps(2), fact nf)
next
  case (ARight G T S C H U)
  have nf: "a \<notin> dom G" using ARight.prems ri_ctx_extension_domain[OF ri_act_name_extension[OF ARight.hyps(2)]] by blast
  show ?case by (rule ri_act_wf.ARight, rule ri_owner_weaken_one, fact ARight.hyps(1), fact nf, rule ARight.IH, fact ARight.prems)
next
  case (ANew G T n L C H U)
  have nf_big: "a \<notin> dom (G(n := Some L))"
    using ANew.prems ri_ctx_extension_domain[OF ri_act_name_extension[OF ANew.hyps(4)]] by blast
  have ne: "n \<noteq> a" using nf_big by auto
  have nf: "n \<notin> dom (G(a := Some K))" using ANew.hyps(3) ne by simp
  have eq: "(G(n := Some L))(a := Some K) = (G(a := Some K))(n := Some L)"
    by (rule ri_sc_update_comm, fact ne)
  show ?case by (rule ri_act_wf.ANew, rule ri_ctx_update_finite, fact ANew.hyps(1), fact ANew.hyps(2), fact nf,
    fact ANew.IH[OF ANew.prems, unfolded eq])
qed

lemma ri_rc_b_normal_weaken:
  assumes ctx: "ri_act_wf G T C H U" and prim: "ri_prim_cert k H U L R p"
    and fresh: "a \<notin> dom H" and avoid: "a \<notin> ri_rc_b_name_avoid p"
  shows "\<exists>s. ri_red_cert k (G(a := Some K)) T (ri_act_plug C L) (ri_act_plug C R) s \<and>
    ri_red_leaf s = (H(a := Some K),U,L,R,p) \<and> ri_rc_b_leaf_core F (H,U,L,R,p) (ri_red_leaf s)"
proof -
  have fw: "finite (dom (H(a := Some K)))" by (rule ri_ctx_update_finite, rule ri_act_hole_finite[THEN conjunct1], fact ctx)
  have ext: "ri_ctx_extends H (H(a := Some K))" by (rule ri_ctx_fresh_extend, fact fresh)
  have old_avoid: "ri_rc_b_name_avoid p \<inter> dom H = {}" using prim by (cases rule: ri_prim_cert.cases) auto
  have new_avoid: "ri_rc_b_name_avoid p \<inter> dom (H(a := Some K)) = {}" using old_avoid avoid by auto
  have pc: "ri_prim_cert k (H(a := Some K)) U L R p" by (rule ri_rc_b_prim_cert_weaken_fresh[OF prim fw ext new_avoid])
  let ?Record = "RIBRAct C (RIBRPrim (H(a := Some K),U,L,R,p))"
  have edge: "ri_red_cert k (G(a := Some K)) T (ri_act_plug C L) (ri_act_plug C R) ?Record"
    by (rule ri_rc_b_normal_record, rule ri_rc_b_act_weaken_fresh[OF ctx fresh], fact pc)
  have eq_at: "ri_red_leaf ?Record = (H(a := Some K),U,L,R,p)" by simp
  have core: "ri_rc_b_leaf_core F (H,U,L,R,p) (ri_red_leaf ?Record)"
    unfolding eq_at by (rule ri_rc_b_leaf_core.CoreWeak, fact ext)
  show ?thesis by (rule exI[where x="?Record"], rule conjI, fact edge, rule conjI, fact eq_at, fact core)
qed

lemma ri_rc_b_record_weaken:
  assumes edge: "ri_red_cert k G T P Q r" and leaf_at: "ri_red_leaf r = (H,U,L,R,p)"
    and fresh: "a \<notin> dom H" and avoid: "a \<notin> ri_rc_b_name_avoid p"
  shows "\<exists>s. ri_red_cert k (G(a := Some K)) T P Q s \<and> ri_red_leaf s = (H(a := Some K),U,L,R,p)"
proof -
  from ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf_at] obtain c d where
    ctx: "ri_act_wf G T (ri_red_path r) H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)" by (elim exE conjE)
  have nf: "a \<notin> dom G" using fresh ri_ctx_extension_domain[OF ri_act_name_extension[OF ctx]] by blast
  note fin = ri_act_outer_finite[OF ctx]
  have fg: "finite (dom (G(a := Some K)))" by (rule ri_ctx_update_finite, fact fin[THEN conjunct1])
  have ext: "ri_ctx_extends G (G(a := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  have tex: "ri_ctx_extends T T" by (simp add: ri_ctx_extends_def)
  have left_at: "ri_sc (G(a := Some K)) T P (ri_act_plug (ri_red_path r) L)"
    by (rule ri_sc_weaken, rule ri_sc_route_forget, fact pre, fact fg, fact fin[THEN conjunct2], fact ext, fact tex)
  have right_at: "ri_sc (G(a := Some K)) T (ri_act_plug (ri_red_path r) R) Q"
    by (rule ri_sc_weaken, rule ri_sc_route_forget, fact post, fact fg, fact fin[THEN conjunct2], fact ext, fact tex)
  from ri_rc_b_normal_weaken[OF ctx prim fresh avoid, where K=K and F="{}"] obtain s where norm: "ri_red_cert k (G(a := Some K)) T (ri_act_plug (ri_red_path r) L) (ri_act_plug (ri_red_path r) R) s"
    and eq: "ri_red_leaf s = (H(a := Some K),U,L,R,p)"
    and core_unused: "ri_rc_b_leaf_core {} (H,U,L,R,p) (ri_red_leaf s)"
    by blast
  from ri_rc_b_record_wrap[OF left_at norm right_at] obtain t where result: "ri_red_cert k (G(a := Some K)) T P Q t" and data_at: "ri_red_leaf t = ri_red_leaf s" by (elim exE conjE)
  show ?thesis by (rule exI[where x=t], rule conjI, fact result, simp only: data_at eq)
qed


section \<open>Normal Owner\<close>

(* Source theory: RI_RC_B_Normal_Owner (v1.1.0). Original body follows. *)

text \<open>Open the requested extracted owner in a normalized actual
  primitive presentation. The opening coordinate is chosen outside the
  whole hole interface and the primitive input binder. The root case
  moves the actual certificate; the sibling cases weaken that same
  certificate. No premise requires the owner to remain live afterwards.\<close>
theorem ri_rc_b_normal_owner:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and prim: "ri_prim_cert k H U L R p"
    and owner: "ri_owner_extract G T a K (ri_act_plug C L) A"
    and fresh: "a \<notin> dom H" and avoid: "a \<notin> ri_rc_b_name_avoid p"
    and protect: "F \<subseteq> dom G"
  shows "\<exists>B s. ri_red_cert k (G(a := Some K)) T A B s \<and>
    ri_rc_b_leaf_core F (H,U,L,R,p) (ri_red_leaf s) \<and>
    ri_sc G T (RIPNew a K B) (ri_act_plug C R)"
  using ctx prim owner fresh avoid protect
proof (induction arbitrary: A rule: ri_act_wf.induct)
  case (AHole G T)
  have no: "\<not> ri_owner_extract G T a K L A" by (rule ri_owner_prim_no_extract, rule ri_prim_cert_forget, fact AHole.prems(1))
  have impossible: False by (rule notE[OF no], fact AHole.prems(2)[unfolded ri_act_plug.simps])
  show ?case by (rule FalseE, fact impossible)
next
  case (ALeft G T C H U S)
  let ?P = "ri_act_plug C L"
  let ?Q = "ri_act_plug C R"
  let ?l = "(H,U,L,R,p)"
  have own: "ri_owner_extract G T a K (RIPPar ?P S) A" by (fact ALeft.prems(2)[unfolded ri_act_plug.simps])
  have nf: "a \<notin> dom G" by (rule ri_owner_extract_fresh, fact own)
  from ri_owner_extract_par_inv[OF own] show ?case
  proof (elim disjE)
    assume left_at: "\<exists>D. A = RIPPar D S \<and> ri_owner_extract G T a K ?P D"
    from left_at obtain D where eq_at: "A = RIPPar D S" and de: "ri_owner_extract G T a K ?P D" by (elim exE conjE)
    from ALeft.IH[OF ALeft.prems(1) de ALeft.prems(3,4,5)] obtain E s where
      step_at: "ri_red_cert k (G(a := Some K)) T D E s" and core: "ri_rc_b_leaf_core F ?l (ri_red_leaf s)"
      and reclose: "ri_sc G T (RIPNew a K E) ?Q" by (elim exE conjE)
    let ?Record = "RIBRAct [RIAParL S] s"
    have frame: "ri_act_wf (G(a := Some K)) T [RIAParL S] (G(a := Some K)) T"
      by (rule ri_act_wf.ALeft, rule ri_act_wf.AHole, rule ri_proc_wf_finite[THEN conjunct1], rule ri_owner_extract_target, fact de,
          rule ri_proc_wf_finite[THEN conjunct2], fact ALeft.hyps(2), rule ri_owner_weaken_one, fact ALeft.hyps(2), fact nf)
    have child: "ri_red_cert k (G(a := Some K)) T A (RIPPar E S) ?Record" unfolding eq_at
      by (rule ri_red_cert.RecAct[OF frame step_at, unfolded ri_act_plug.simps])
    have core_at: "ri_rc_b_leaf_core F ?l (ri_red_leaf ?Record)" by (simp only: ri_red_leaf.simps, fact core)
    have ew: "ri_proc_wf (G(a := Some K)) T E" by (rule ri_red_subject, rule ri_red_cert_forget, fact step_at)
    have first_at: "ri_sc G T (RIPNew a K (RIPPar E S)) (RIPPar (RIPNew a K E) S)"
      by (rule ri_sc.SCSym, rule ri_owner_hoist_left, fact nf, fact ew, fact ALeft.hyps(2))
    have end_at: "ri_sc G T (RIPNew a K (RIPPar E S)) (RIPPar ?Q S)"
      by (rule ri_sc.SCTrans, fact first_at, rule ri_sc_par_left, fact reclose, fact ALeft.hyps(2))
    show ?thesis unfolding ri_act_plug.simps by (rule exI[where x="RIPPar E S"], rule exI[where x="?Record"], rule conjI, fact child, rule conjI, fact core_at, fact end_at)
  next
    assume right_at: "\<exists>D. A = RIPPar ?P D \<and> ri_owner_extract G T a K S D"
    from right_at obtain D where eq_at: "A = RIPPar ?P D" and de: "ri_owner_extract G T a K S D" by (elim exE conjE)
    from ri_rc_b_normal_weaken[OF ALeft.hyps(1) ALeft.prems(1,3,4), where K=K and F=F] obtain s where
      step_at: "ri_red_cert k (G(a := Some K)) T ?P ?Q s" and core: "ri_rc_b_leaf_core F ?l (ri_red_leaf s)" by (elim exE conjE)
    let ?Record = "RIBRAct [RIAParL D] s"
    note dw = ri_owner_extract_target[OF de]
    note fin = ri_proc_wf_finite[OF dw]
    have frame: "ri_act_wf (G(a := Some K)) T [RIAParL D] (G(a := Some K)) T"
      by (rule ri_act_wf.ALeft, rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact dw)
    have child: "ri_red_cert k (G(a := Some K)) T A (RIPPar ?Q D) ?Record" unfolding eq_at
      by (rule ri_red_cert.RecAct[OF frame step_at, unfolded ri_act_plug.simps])
    have core_at: "ri_rc_b_leaf_core F ?l (ri_red_leaf ?Record)" by (simp only: ri_red_leaf.simps, fact core)
    have qw: "ri_proc_wf G T ?Q" by (rule ri_act_plug_wf, fact ALeft.hyps(1), rule ri_prim_typed[THEN conjunct2], rule ri_prim_cert_forget, fact ALeft.prems(1))
    have ext_at: "ri_owner_extract G T a K (RIPPar ?Q S) (RIPPar ?Q D)" by (rule ri_owner_extract.OERight, fact qw, fact de)
    have end_at: "ri_sc G T (RIPNew a K (RIPPar ?Q D)) (RIPPar ?Q S)" by (rule ri_sc.SCSym, rule ri_owner_extract_reclose, fact ext_at)
    show ?thesis unfolding ri_act_plug.simps by (rule exI[where x="RIPPar ?Q D"], rule exI[where x="?Record"], rule conjI, fact child, rule conjI, fact core_at, fact end_at)
  qed
next
  case (ARight G T S C H U)
  let ?P = "ri_act_plug C L"
  let ?Q = "ri_act_plug C R"
  let ?l = "(H,U,L,R,p)"
  have own: "ri_owner_extract G T a K (RIPPar S ?P) A" by (fact ARight.prems(2)[unfolded ri_act_plug.simps])
  have nf: "a \<notin> dom G" by (rule ri_owner_extract_fresh, fact own)
  from ri_owner_extract_par_inv[OF own] show ?case
  proof (elim disjE)
    assume left_at: "\<exists>D. A = RIPPar D ?P \<and> ri_owner_extract G T a K S D"
    from left_at obtain D where eq_at: "A = RIPPar D ?P" and de: "ri_owner_extract G T a K S D" by (elim exE conjE)
    from ri_rc_b_normal_weaken[OF ARight.hyps(2) ARight.prems(1,3,4), where K=K and F=F] obtain s where
      step_at: "ri_red_cert k (G(a := Some K)) T ?P ?Q s" and core: "ri_rc_b_leaf_core F ?l (ri_red_leaf s)" by (elim exE conjE)
    let ?Record = "RIBRAct [RIAParR D] s"
    note dw = ri_owner_extract_target[OF de]
    note fin = ri_proc_wf_finite[OF dw]
    have frame: "ri_act_wf (G(a := Some K)) T [RIAParR D] (G(a := Some K)) T"
      by (rule ri_act_wf.ARight, fact dw, rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
    have child: "ri_red_cert k (G(a := Some K)) T A (RIPPar D ?Q) ?Record" unfolding eq_at
      by (rule ri_red_cert.RecAct[OF frame step_at, unfolded ri_act_plug.simps])
    have core_at: "ri_rc_b_leaf_core F ?l (ri_red_leaf ?Record)" by (simp only: ri_red_leaf.simps, fact core)
    have qw: "ri_proc_wf G T ?Q" by (rule ri_act_plug_wf, fact ARight.hyps(2), rule ri_prim_typed[THEN conjunct2], rule ri_prim_cert_forget, fact ARight.prems(1))
    have ext_at: "ri_owner_extract G T a K (RIPPar S ?Q) (RIPPar D ?Q)" by (rule ri_owner_extract.OELeft, fact de, fact qw)
    have end_at: "ri_sc G T (RIPNew a K (RIPPar D ?Q)) (RIPPar S ?Q)" by (rule ri_sc.SCSym, rule ri_owner_extract_reclose, fact ext_at)
    show ?thesis unfolding ri_act_plug.simps by (rule exI[where x="RIPPar D ?Q"], rule exI[where x="?Record"], rule conjI, fact child, rule conjI, fact core_at, fact end_at)
  next
    assume right_at: "\<exists>D. A = RIPPar S D \<and> ri_owner_extract G T a K ?P D"
    from right_at obtain D where eq_at: "A = RIPPar S D" and de: "ri_owner_extract G T a K ?P D" by (elim exE conjE)
    from ARight.IH[OF ARight.prems(1) de ARight.prems(3,4,5)] obtain E s where
      step_at: "ri_red_cert k (G(a := Some K)) T D E s" and core: "ri_rc_b_leaf_core F ?l (ri_red_leaf s)"
      and reclose: "ri_sc G T (RIPNew a K E) ?Q" by (elim exE conjE)
    let ?Record = "RIBRAct [RIAParR S] s"
    have frame: "ri_act_wf (G(a := Some K)) T [RIAParR S] (G(a := Some K)) T"
      by (rule ri_act_wf.ARight, rule ri_owner_weaken_one, fact ARight.hyps(1), fact nf,
          rule ri_act_wf.AHole, rule ri_proc_wf_finite[THEN conjunct1], rule ri_owner_extract_target, fact de,
          rule ri_proc_wf_finite[THEN conjunct2], fact ARight.hyps(1))
    have child: "ri_red_cert k (G(a := Some K)) T A (RIPPar S E) ?Record" unfolding eq_at
      by (rule ri_red_cert.RecAct[OF frame step_at, unfolded ri_act_plug.simps])
    have core_at: "ri_rc_b_leaf_core F ?l (ri_red_leaf ?Record)" by (simp only: ri_red_leaf.simps, fact core)
    have ew: "ri_proc_wf (G(a := Some K)) T E" by (rule ri_red_subject, rule ri_red_cert_forget, fact step_at)
    have first_at: "ri_sc G T (RIPNew a K (RIPPar S E)) (RIPPar S (RIPNew a K E))"
      by (rule ri_sc.SCSym, rule ri_owner_red_hoist_right, fact nf, fact ew, fact ARight.hyps(1))
    have end_at: "ri_sc G T (RIPNew a K (RIPPar S E)) (RIPPar S ?Q)"
      by (rule ri_sc.SCTrans, fact first_at, rule ri_sc_par_right, fact ARight.hyps(1), fact reclose)
    show ?thesis unfolding ri_act_plug.simps by (rule exI[where x="RIPPar S E"], rule exI[where x="?Record"], rule conjI, fact child, rule conjI, fact core_at, fact end_at)
  qed
next
  case (ANew G T n J C H U)
  let ?P = "ri_act_plug C L"
  let ?Q = "ri_act_plug C R"
  let ?l = "(H,U,L,R,p)"
  have own: "ri_owner_extract G T a K (RIPNew n J ?P) A" by (fact ANew.prems(2)[unfolded ri_act_plug.simps])
  have nf: "a \<notin> dom G" by (rule ri_owner_extract_fresh, fact own)
  have sub: "dom (G(n := Some J)) \<subseteq> dom H" by (rule ri_ctx_extension_domain, rule ri_act_name_extension, fact ANew.hyps(4))
  have ne: "n \<noteq> a" using ANew.prems(3) sub by auto
  from ri_owner_extract_new_inv[OF own ANew.hyps(3) ne] show ?case
  proof (elim disjE)
    let ?q = "(atom n \<rightleftharpoons> atom a)"
    assume here_at: "K = J \<and> A = ?q \<bullet> ?P"
    note kind_at = here_at[THEN conjunct1]
    note eq_at = here_at[THEN conjunct2]
    note fixed = ri_name_swap_outer[OF ANew.hyps(1,2,3) nf]
    have pn: "?q \<bullet> n = a" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
    have env_at: "?q \<bullet> (G(n := Some J)) = G(a := Some J)" by (simp only: ri_ctx_update_perm fixed pn)
    let ?Record = "(RIBRAct C (RIBRPrim ?l) :: 'd ri_red_record)"
    have norm: "ri_red_cert k (G(n := Some J)) T ?P ?Q ?Record" by (rule ri_rc_b_normal_record, fact ANew.hyps(4), fact ANew.prems(1))
    let ?MovedFrame = "ri_act_transport ?q C"
    let ?MovedRecord = "(RIBRAct ?MovedFrame (RIBRPrim (ri_rc_b_move_leaf ?q ?l)) :: 'd ri_red_record)"
    have moved_frame: "ri_act_wf (?q \<bullet> (G(n := Some J))) (?q \<bullet> T) ?MovedFrame (?q \<bullet> H) (?q \<bullet> U)"
      by (rule ri_act_wf_perm_forward, fact ANew.hyps(4))
    have moved_prim: "ri_prim_cert k (?q \<bullet> H) (?q \<bullet> U) (?q \<bullet> L) (?q \<bullet> R) (ri_rc_b_move_prim ?q p)"
      by (rule ri_rc_b_prim_cert_perm, fact ANew.prems(1))
    have edge_frame: "ri_red_cert k (?q \<bullet> (G(n := Some J))) (?q \<bullet> T)
        (ri_act_plug ?MovedFrame (?q \<bullet> L)) (ri_act_plug ?MovedFrame (?q \<bullet> R)) ?MovedRecord"
      unfolding ri_rc_b_move_leaf.simps
      by (rule ri_rc_b_normal_record, fact moved_frame, fact moved_prim)
    have edge: "ri_red_cert k (?q \<bullet> (G(n := Some J))) (?q \<bullet> T) (?q \<bullet> ?P) (?q \<bullet> ?Q) ?MovedRecord"
      by (fact edge_frame[unfolded ri_act_plug_perm])
    have child: "ri_red_cert k (G(a := Some K)) T A (?q \<bullet> ?Q) ?MovedRecord"
      unfolding eq_at kind_at by (fact edge[unfolded env_at fixed(2)])
    have protects: "\<forall>x\<in>F. ?q \<bullet> x = x"
    proof (rule ballI)
      fix x assume mem: "x \<in> F"
      have xg: "x \<in> dom G" using mem ANew.prems(5) by blast
      have nx: "atom n \<noteq> atom x" and ax: "atom a \<noteq> atom x" using xg nf ANew.hyps(3) by auto+
      show "?q \<bullet> x = x" by (rule ri_swap_fix_atom, fact nx, fact ax)
    qed
    have core: "ri_rc_b_leaf_core F ?l (ri_red_leaf ?MovedRecord)"
      by (simp only: ri_red_leaf.simps, rule ri_rc_b_leaf_core.CorePerm, rule ri_name_only_swap, fact protects)
    have qw: "ri_proc_wf (G(n := Some J)) T ?Q" by (rule ri_red_subject, rule ri_red_cert_forget, fact norm)
    have alpha_at: "RIPNew n J ?Q = RIPNew a J (?q \<bullet> ?Q)" by (rule ri_new_typed_alpha, fact qw, fact nf)
    have end_at: "ri_sc G T (RIPNew a K (?q \<bullet> ?Q)) (RIPNew n J ?Q)"
      unfolding kind_at alpha_at[symmetric] by (rule ri_sc.SCRef, rule ri_owner_close_wf, fact ANew.hyps(3), fact qw)
    show ?thesis unfolding ri_act_plug.simps by (rule exI[where x="?q \<bullet> ?Q"], rule exI[where x="?MovedRecord"], rule conjI, fact child, rule conjI, fact core, fact end_at)
  next
    assume deep_at: "\<exists>D. A = RIPNew n J D \<and> ri_owner_extract (G(n := Some J)) T a K ?P D"
    from deep_at obtain D where eq_at: "A = RIPNew n J D" and de: "ri_owner_extract (G(n := Some J)) T a K ?P D" by (elim exE conjE)
    have protects_big: "F \<subseteq> dom (G(n := Some J))" using ANew.prems(5) by auto
    from ANew.IH[OF ANew.prems(1) de ANew.prems(3,4) protects_big] obtain E s where
      step_at: "ri_red_cert k ((G(n := Some J))(a := Some K)) T D E s"
      and core: "ri_rc_b_leaf_core F ?l (ri_red_leaf s)" and reclose: "ri_sc (G(n := Some J)) T (RIPNew a K E) ?Q" by (elim exE conjE)
    have env_at: "(G(n := Some J))(a := Some K) = (G(a := Some K))(n := Some J)" by (rule ri_sc_update_comm, fact ne)
    have nb: "n \<notin> dom (G(a := Some K))" using ANew.hyps(3) ne by simp
    let ?Record = "RIBRAct [RIANew n J] s"
    have fg: "finite (dom (G(a := Some K)))" by (rule ri_ctx_update_finite, fact ANew.hyps(1))
    have frame: "ri_act_wf (G(a := Some K)) T [RIANew n J] ((G(a := Some K))(n := Some J)) T"
      by (rule ri_act_wf.ANew, fact fg, fact ANew.hyps(2), fact nb, rule ri_act_wf.AHole, rule ri_ctx_update_finite, fact fg, fact ANew.hyps(2))
    have child: "ri_red_cert k (G(a := Some K)) T A (RIPNew n J E) ?Record" unfolding eq_at
      by (rule ri_red_cert.RecAct[OF frame step_at[unfolded env_at], unfolded ri_act_plug.simps])
    have core_at: "ri_rc_b_leaf_core F ?l (ri_red_leaf ?Record)" by (simp only: ri_red_leaf.simps, fact core)
    have ew: "ri_proc_wf ((G(n := Some J))(a := Some K)) T E" by (rule ri_red_subject, rule ri_red_cert_forget, fact step_at)
    have first_at: "ri_sc G T (RIPNew a K (RIPNew n J E)) (RIPNew n J (RIPNew a K E))"
      by (rule ri_sc.SCSym, rule ri_owner_new_comm_wf, fact ANew.hyps(3), fact nf, fact ne, fact ANew.hyps(1), fact ANew.hyps(2), fact ew)
    have end_at: "ri_sc G T (RIPNew a K (RIPNew n J E)) (RIPNew n J ?Q)"
      by (rule ri_sc.SCTrans, fact first_at, rule ri_sc.SCNew, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact reclose)
    show ?thesis unfolding ri_act_plug.simps by (rule exI[where x="RIPNew n J E"], rule exI[where x="?Record"], rule conjI, fact child, rule conjI, fact core_at, fact end_at)
  qed
qed


section \<open>Owner Trace\<close>

(* Source theory: RI_RC_B_Owner_Trace (v1.1.0). Original body follows. *)

text \<open>Reflect the given record, rather than forgetting it and
  invoking existence of an unrelated reduction. The reclosure is at
  the original target. Live extraction uses the verified owner SC
  transport; the vacuous case keeps the actual primitive and weakens.
  The core relation retains the entire local primitive package up to
  explicit coordinate moves and local name-interface extension.\<close>
lemma ri_rc_b_owner_record_fresh:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_red_cert k G T P Q r" and leaf_at: "ri_red_leaf r = (H,U,L,R,p)"
    and own: "ri_owner_extract G T a K P A"
    and fresh: "a \<notin> dom H" and avoid: "a \<notin> ri_rc_b_name_avoid p"
    and protect: "F \<subseteq> dom G"
  shows "\<exists>B s. ri_red_cert k (G(a := Some K)) T A B s \<and>
    ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s) \<and> ri_sc G T (RIPNew a K B) Q"
proof (cases "a \<in> ri_proc_names A")
  case True
  from ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf_at] obtain c d where
    ctx: "ri_act_wf G T (ri_red_path r) H U" and prim: "ri_prim_cert k H U L R p"
    and pre: "ri_sc_route G T P (ri_act_plug (ri_red_path r) L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug (ri_red_path r) R) Q d (ri_red_post_route r)" by (elim exE conjE)
  from ri_owner_extract_sc_transport[OF ri_sc_route_forget[OF pre] own True] obtain D where
    ext_at: "ri_owner_extract G T a K (ri_act_plug (ri_red_path r) L) D" and ad: "ri_sc (G(a := Some K)) T A D" by (elim exE conjE)
  from ri_rc_b_normal_owner[OF ctx prim ext_at fresh avoid protect] obtain B s where
    db: "ri_red_cert k (G(a := Some K)) T D B s" and core: "ri_rc_b_leaf_core F (H,U,L,R,p) (ri_red_leaf s)"
    and reclose: "ri_sc G T (RIPNew a K B) (ri_act_plug (ri_red_path r) R)" by (elim exE conjE)
  from ri_rc_b_record_pre[OF ad db] obtain t where child: "ri_red_cert k (G(a := Some K)) T A B t" and same: "ri_red_leaf t = ri_red_leaf s" by (elim exE conjE)
  have core_at: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf t)" unfolding leaf_at same by (fact core)
  have end_at: "ri_sc G T (RIPNew a K B) Q" by (rule ri_sc.SCTrans, fact reclose, rule ri_sc_route_forget, fact post)
  show ?thesis by (rule exI[where x=B], rule exI[where x=t], rule conjI, fact child, rule conjI, fact core_at, fact end_at)
next
  case False
  have nf: "a \<notin> dom G" by (rule ri_owner_extract_fresh, fact own)
  have pw: "ri_proc_wf G T P" by (rule ri_owner_extract_source, fact own)
  note fin = ri_proc_wf_finite[OF pw]
  have ext: "ri_ctx_extends G (G(a := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  have small: "ri_sc G T A P" by (rule ri_sc.SCSym, rule ri_owner_extract_vacuous(2), fact own, fact False)
  have pre: "ri_sc (G(a := Some K)) T A P" by (rule ri_sc_weaken, fact small, rule ri_ctx_update_finite, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact ext, simp add: ri_ctx_extends_def)
  from ri_rc_b_record_weaken[OF edge leaf_at fresh avoid, where K=K] obtain s where
    step_at: "ri_red_cert k (G(a := Some K)) T P Q s" and data_at: "ri_red_leaf s = (H(a := Some K),U,L,R,p)" by (elim exE conjE)
  from ri_rc_b_record_pre[OF pre step_at] obtain t where child: "ri_red_cert k (G(a := Some K)) T A Q t" and same: "ri_red_leaf t = ri_red_leaf s" by (elim exE conjE)
  have core: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf t)" unfolding leaf_at same data_at
    by (rule ri_rc_b_leaf_core.CoreWeak, rule ri_ctx_fresh_extend, fact fresh)
  have end_at: "ri_sc G T (RIPNew a K Q) Q" by (rule ri_sc_vacuous_new, rule ri_red_subject, rule ri_red_cert_forget, fact edge, fact nf)
  show ?thesis by (rule exI[where x=Q], rule exI[where x=t], rule conjI, fact child, rule conjI, fact core, fact end_at)
qed

theorem ri_rc_b_owner_record:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_red_cert k G T P Q r" and own: "ri_owner_extract G T a K P A"
    and protect: "F \<subseteq> dom G"
  shows "\<exists>B s. ri_red_cert k (G(a := Some K)) T A B s \<and>
    ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s) \<and> ri_sc G T (RIPNew a K B) Q"
proof -
  obtain H U L R p where leaf_at: "ri_red_leaf r = (H,U,L,R,p)" by (metis prod.exhaust)
  have ctx: "ri_act_wf G T (ri_red_path r) H U"
    using ri_red_cert_joint_normalize_fixed_leaf[OF edge leaf_at] by blast
  note fin = ri_act_outer_finite[OF ctx]
  have fh: "finite (dom H)" by (rule ri_act_hole_finite[THEN conjunct1], fact ctx)
  have finite_big: "finite (atom ` (dom H \<union> ri_rc_b_name_avoid p))"
    using fh ri_rc_b_name_avoid_finite[where p=p] by simp
  obtain b :: ri_name where outside_at: "atom b \<notin> atom ` (dom H \<union> ri_rc_b_name_avoid p)" by (rule obtain_at_base[OF finite_big])
  have bh: "b \<notin> dom H" and ba: "b \<notin> ri_rc_b_name_avoid p" using outside_at by auto+
  have bg: "b \<notin> dom G" using bh ri_ctx_extension_domain[OF ri_act_name_extension[OF ctx]] by blast
  have nf: "a \<notin> dom G" by (rule ri_owner_extract_fresh, fact own)
  let ?q = "(atom a \<rightleftharpoons> atom b)"
  note fixed = ri_name_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] nf bg]
  have pb: "?q \<bullet> a = b" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have ib_mid: "(- ?q) \<bullet> (?q \<bullet> a) = a" by (rule permute_minus_cancel)
  have ib: "(- ?q) \<bullet> b = a" by (fact ib_mid[unfolded pb])
  have ig_mid: "(- ?q) \<bullet> (?q \<bullet> G) = G" by (rule permute_minus_cancel)
  have ig: "(- ?q) \<bullet> G = G" by (fact ig_mid[unfolded fixed(1)])
  have it_mid: "(- ?q) \<bullet> (?q \<bullet> T) = T" by (rule permute_minus_cancel)
  have it: "(- ?q) \<bullet> T = T" by (fact it_mid[unfolded fixed(2)])
  have own_b: "ri_owner_extract G T b K P (?q \<bullet> A)" by (rule ri_owner_extract_refresh[OF own bg])
  from ri_rc_b_owner_record_fresh[OF edge leaf_at own_b bh ba protect] obtain B s where
    step_at: "ri_red_cert k (G(b := Some K)) T (?q \<bullet> A) B s"
    and core: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s)" and end_at: "ri_sc G T (RIPNew b K B) Q" by (elim exE conjE)
  from ri_rc_b_record_perm[OF step_at, where q="- ?q"] obtain t where
    moved: "ri_red_cert k ((- ?q) \<bullet> (G(b := Some K))) ((- ?q) \<bullet> T) ((- ?q) \<bullet> (?q \<bullet> A)) ((- ?q) \<bullet> B) t"
    and data_at: "ri_red_leaf t = ri_rc_b_move_leaf (- ?q) (ri_red_leaf s)" by (elim exE conjE)
  have env_at: "(- ?q) \<bullet> (G(b := Some K)) = G(a := Some K)" by (simp only: ri_ctx_update_perm ig ib)
  have child: "ri_red_cert k (G(a := Some K)) T A ((- ?q) \<bullet> B) t" by (fact moved[unfolded env_at it permute_minus_cancel])
  have protects: "\<forall>x\<in>F. (- ?q) \<bullet> x = x"
  proof (rule ballI)
    fix x assume mem: "x \<in> F"
    have xg: "x \<in> dom G" using mem protect by blast
    have ax: "atom a \<noteq> atom x" and bx: "atom b \<noteq> atom x" using xg nf bg by auto+
    have fix_x: "?q \<bullet> x = x" by (rule ri_swap_fix_atom, fact ax, fact bx)
    have undo: "(- ?q) \<bullet> (?q \<bullet> x) = x" by (rule permute_minus_cancel)
    show "(- ?q) \<bullet> x = x" by (fact undo[unfolded fix_x])
  qed
  have core_step: "ri_rc_b_leaf_core F (ri_red_leaf s) (ri_red_leaf t)" unfolding data_at
    by (rule ri_rc_b_leaf_core.CorePerm, rule ri_name_only_inverse, rule ri_name_only_swap, fact protects)
  have core_at: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf t)" by (rule ri_rc_b_leaf_core.CoreTrans[OF core core_step])
  have qw: "ri_proc_wf G T Q" by (rule ri_red_subject, rule ri_red_cert_forget, fact edge)
  have fq: "?q \<bullet> Q = Q" by (rule ri_name_swap_proc_fixed[OF qw nf bg])
  have iq_mid: "(- ?q) \<bullet> (?q \<bullet> Q) = Q" by (rule permute_minus_cancel)
  have iq: "(- ?q) \<bullet> Q = Q" by (fact iq_mid[unfolded fq])
  have new_eq: "(- ?q) \<bullet> RIPNew b K B = RIPNew a K ((- ?q) \<bullet> B)" by (simp only: ri_proc.perm_simps permute_pure ib)
  have end_moved: "ri_sc ((- ?q) \<bullet> G) ((- ?q) \<bullet> T) ((- ?q) \<bullet> RIPNew b K B) ((- ?q) \<bullet> Q)"
    by (rule ri_sc_perm_forward, fact end_at)
  have end_final: "ri_sc G T (RIPNew a K ((- ?q) \<bullet> B)) Q" by (fact end_moved[unfolded ig it new_eq iq])
  show ?thesis by (rule exI[where x="(- ?q) \<bullet> B"], rule exI[where x=t], rule conjI, fact child, rule conjI, fact core_at, fact end_final)
qed

lemma ri_rc_b_open_record_step:
  assumes nf: "a \<notin> dom G" and pre: "ri_sc G T (RIPNew a K A) P" and edge: "ri_red_cert k G T P Q r"
    and protect: "F \<subseteq> dom G"
  shows "\<exists>B s. ri_red_cert k (G(a := Some K)) T A B s \<and>
    ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s) \<and> ri_sc G T (RIPNew a K B) Q"
proof -
  from ri_rc_b_record_pre[OF pre edge] obtain t where e: "ri_red_cert k G T (RIPNew a K A) Q t" and same: "ri_red_leaf t = ri_red_leaf r" by (elim exE conjE)
  have aw: "ri_proc_wf (G(a := Some K)) T A" by (rule ri_boundary_wf_new_body, rule ri_sc_source, fact pre, fact nf)
  have own: "ri_owner_extract G T a K (RIPNew a K A) A" by (rule ri_owner_extract.OEHere, fact nf, fact aw)
  show ?thesis by (fact ri_rc_b_owner_record[OF e own protect, unfolded same])
qed

text \<open>Every edge of the supplied outer record list has a corresponding
  opened edge. The actual outer endpoint is retained even when the
  opening coordinate becomes vacuous. No red-star-to-record conversion
  is used inside the induction.\<close>
theorem ri_rc_b_open_record_path:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes nf: "a \<notin> dom G" and pre: "ri_sc G T (RIPNew a K A) Start"
    and run: "ri_rc_b_record_path k G T Start rs V"
    and protect: "F \<subseteq> dom G"
  shows "\<exists>B ss. ri_rc_b_record_path k (G(a := Some K)) T A ss B \<and>
    list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf rs) (map ri_red_leaf ss) \<and>
    ri_sc G T (RIPNew a K B) V"
  using run
proof (induction rule: ri_rc_b_record_path.induct)
  case PathNil
  show ?case by (rule exI[where x=A], rule exI[where x="[]"], rule conjI, rule ri_rc_b_record_path.PathNil, rule conjI, simp, fact pre)
next
  case (PathSnoc rs Q V r)
  from PathSnoc.IH obtain B ss where path_at: "ri_rc_b_record_path k (G(a := Some K)) T A ss B"
    and cores: "list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf rs) (map ri_red_leaf ss)"
    and sc_at: "ri_sc G T (RIPNew a K B) Q" by (elim exE conjE)
  from ri_rc_b_open_record_step[OF nf sc_at PathSnoc.hyps(2) protect] obtain C s where
    step_at: "ri_red_cert k (G(a := Some K)) T B C s"
    and core_at: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s)" and end_at: "ri_sc G T (RIPNew a K C) V" by (elim exE conjE)
  have path_full: "ri_rc_b_record_path k (G(a := Some K)) T A (ss @ [s]) C" by (rule ri_rc_b_record_path.PathSnoc[OF path_at step_at])
  have cores_full: "list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf (rs @ [r])) (map ri_red_leaf (ss @ [s]))"
    using cores core_at by (simp add: list_all2_appendI)
  show ?case by (rule exI[where x=C], rule exI[where x="ss @ [s]"], rule conjI, fact path_full, rule conjI, fact cores_full, fact end_at)
qed

end
