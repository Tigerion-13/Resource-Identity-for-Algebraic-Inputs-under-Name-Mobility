theory RI_RC_B_Sealed_Record_Path
  imports RI_RC_B_Owner_Trace RI_RC_B_Acquired_Value
begin

lemma ri_rc_b_core_list_trans:
  assumes xy: "list_all2 (ri_rc_b_leaf_core F) xs ys" and yz: "list_all2 (ri_rc_b_leaf_core F) ys zs"
  shows "list_all2 (ri_rc_b_leaf_core F) xs zs"
  using xy yz
proof (induction arbitrary: zs rule: list_all2_induct)
  case Nil show ?case using Nil.prems by simp
next
  case Cons show ?case using Cons by (cases zs) (auto intro: ri_rc_b_leaf_core.CoreTrans)
qed

lemma ri_rc_b_core_list_slots:
  assumes xy: "list_all2 (ri_rc_b_leaf_core F) xs ys"
  shows "map ri_rc_b_leaf_slots xs = map ri_rc_b_leaf_slots ys"
  using xy by (induction rule: list_all2_induct) (auto intro: ri_rc_b_core_slots)

text \<open>Open the old chart coordinates in their prescribed order. The
  outer record list is supplied once; each opening operates on the
  previous record list rather than forgetting the reduction derivation.
  F can be the full original public interface including all triggers.\<close>
theorem ri_rc_b_restrict_record_path:
  fixes J :: "'d::fs ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and pre: "ri_sc J T (ri_pack_restrict H c hs P) Start"
    and run: "ri_rc_b_record_path k J T Start rs V"
    and protect: "F \<subseteq> dom J"
  shows "\<exists>Q ss. ri_rc_b_record_path k (ri_pack_open_env J H c hs) T P ss Q \<and>
    list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf rs) (map ri_red_leaf ss) \<and>
    ri_sc J T (ri_pack_restrict H c hs Q) V"
  using fj ft dist inj dis decl pre run protect
proof (induction hs arbitrary: J Start rs V)
  case Nil
  have sc: "ri_sc J T P Start" by (fact Nil.prems(7)[unfolded ri_pack_restrict.simps])
  text \<open>The empty record path must retain its initial SC. For a
    nonempty path only the first edge needs a pre-SC wrapper. We use
    the existing snoc induction below, preserving each primitive leaf.\<close>
  have lift: "\<exists>Q ss. ri_rc_b_record_path k J T P ss Q \<and>
    list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf rs) (map ri_red_leaf ss) \<and> ri_sc J T Q V"
    using Nil.prems(8)
  proof (induction rule: ri_rc_b_record_path.induct)
    case PathNil
    show ?case by (rule exI[where x=P], rule exI[where x="[]"], rule conjI, rule ri_rc_b_record_path.PathNil, rule conjI, simp, fact sc)
  next
    case (PathSnoc rs W V r)
    from PathSnoc.IH obtain Q ss where path_at: "ri_rc_b_record_path k J T P ss Q"
      and core: "list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf rs) (map ri_red_leaf ss)" and qsc: "ri_sc J T Q W" by (elim exE conjE)
    from ri_rc_b_record_pre[OF qsc PathSnoc.hyps(2)] obtain s where edge: "ri_red_cert k J T Q V s" and same: "ri_red_leaf s = ri_red_leaf r" by (elim exE conjE)
    have full: "ri_rc_b_record_path k J T P (ss @ [s]) V" by (rule ri_rc_b_record_path.PathSnoc[OF path_at edge])
    have last_core: "ri_rc_b_leaf_core F (ri_red_leaf r) (ri_red_leaf s)" unfolding same by (rule ri_rc_b_leaf_core.CoreRefl)
    have full_core: "list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf (rs @ [r])) (map ri_red_leaf (ss @ [s]))"
      by (simp only: map_append list.map, rule list_all2_appendI, fact core, simp add: last_core)
    show ?case by (rule exI[where x=V], rule exI[where x="ss @ [s]"], rule conjI, fact full, rule conjI, fact full_core,
        rule ri_sc.SCRef, rule ri_red_subject, rule ri_red_cert_forget, fact edge)
  qed
  show ?case unfolding ri_pack_open_env.simps ri_pack_restrict.simps by (fact lift)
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
  have outer_at: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c hs P)) Start" by (fact Cons.prems(7)[unfolded ri_pack_restrict.simps kind_eq])
  from ri_rc_b_open_record_path[OF nf outer_at Cons.prems(8,9)] obtain S mid where
    inner: "ri_rc_b_record_path k (J(c h := Some K)) T (ri_pack_restrict H c hs P) mid S"
    and first_core: "list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf rs) (map ri_red_leaf mid)"
    and post: "ri_sc J T (RIPNew (c h) K S) V" by (elim exE conjE)
  have protects: "F \<subseteq> dom (J(c h := Some K))" using Cons.prems(9) by auto
  have ref: "ri_sc (J(c h := Some K)) T (ri_pack_restrict H c hs P) (ri_pack_restrict H c hs P)"
    by (rule ri_sc.SCRef, rule ri_boundary_wf_new_body, rule ri_sc_source, fact outer_at, fact nf)
  from Cons.IH[OF big Cons.prems(2) dt it dtail decltail ref inner protects] obtain W ss where
    run_at: "ri_rc_b_record_path k (ri_pack_open_env (J(c h := Some K)) H c hs) T P ss W"
    and next_core: "list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf mid) (map ri_red_leaf ss)"
    and sc_at: "ri_sc (J(c h := Some K)) T (ri_pack_restrict H c hs W) S" by (elim exE conjE)
  have lifted: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c hs W)) (RIPNew (c h) K S)"
    by (rule ri_sc.SCNew, fact Cons.prems(1), fact Cons.prems(2), fact nf, fact sc_at)
  have terminal: "ri_sc J T (RIPNew (c h) K (ri_pack_restrict H c hs W)) V" by (rule ri_sc.SCTrans, fact lifted, fact post)
  have run_full: "ri_rc_b_record_path k (ri_pack_open_env J H c (h # hs)) T P ss W" unfolding ri_pack_open_env.simps(2) hk by (fact run_at)
  have core_full: "list_all2 (ri_rc_b_leaf_core F) (map ri_red_leaf rs) (map ri_red_leaf ss)" by (rule ri_rc_b_core_list_trans[OF first_core next_core])
  have terminal_full: "ri_sc J T (ri_pack_restrict H c (h # hs) W) V" unfolding ri_pack_restrict.simps(2) kind_eq by (fact terminal)
  show ?case by (rule exI[where x=W], rule exI[where x=ss], rule conjI, fact run_full, rule conjI, fact core_full, fact terminal_full)
qed

end
