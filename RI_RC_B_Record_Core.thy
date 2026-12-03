theory RI_RC_B_Record_Core
  imports RI_RC_B_Active_Owner_Record RI_Active_Equivariance RI_Chart_Refresh
begin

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
  fixes G :: "'d::fs ri_nctx"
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
  fixes G :: "'d::fs ri_nctx"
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

end
