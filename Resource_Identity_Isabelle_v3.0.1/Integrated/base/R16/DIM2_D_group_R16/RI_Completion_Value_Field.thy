theory RI_Completion_Value_Field
  imports RI_Completion_Owner_Trace
    RI_Completion_Acquired_Value
begin

section \<open>Sealed Record Path\<close>

(* Source theory: RI_RC_B_Sealed_Record_Path (v1.1.0). Original body follows. *)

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
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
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


section \<open>Outer Value\<close>

(* Source theory: RI_RC_B_Outer_Value (v1.1.0). Original body follows. *)

text \<open>One chosen sealed defender path, with the same terminal, is
  transported into the acquired-value reflection theorem. The projected
  event sequence is related pointwise by the protected primitive core
  relation. The final comparison uses SC at that very outer terminal.\<close>
theorem ri_rc_b_outer_value_success:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes le: "L = ri_pack_open_env J H c hs"
    and fj: "finite (dom J)" and ft: "finite (dom T)"
    and dc: "distinct hs" and ic: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>j\<in>set hs. H j \<noteq> None"
    and pub: "t h \<in> dom J"
    and plan: "ri_pack_acquire_plan L T c t readers Z (ri_rc_b_value_observer a x v (t h) b)"
    and pw: "ri_proc_wf L T P" and zw: "ri_proc_wf L T Z"
    and rows: "\<forall>j\<in>set (h # hs). L (t j) = Some RINameKind \<and> L (c j) \<noteq> None"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and sub: "set readers \<subseteq> set (h # hs)"
    and dim: "ri_input_dim L (RILeaf a) D" and xf: "x \<notin> dom T" and bf: "b \<notin> dom L"
    and va: "ri_value_adm T v D" and gm: "L (c h) = Some RINameKind"
    and pre: "ri_sc J T (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z)) S"
    and path: "ri_rc_b_record_path k J T S rs V"
    and ew: "ri_ewbc k J T U V" and uf: "t h \<notin> ri_proc_names U"
  shows "\<exists>W ss Q R Y acq before r between rg middle rl after.
    ri_rc_b_record_path k L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) ss W \<and>
    list_all2 (ri_rc_b_leaf_core (dom J)) (map ri_red_leaf rs) (map ri_red_leaf ss) \<and>
    ss = acq @ (before @ [r] @ between @ [rg] @ middle @ [rl] @ after) \<and>
    ri_red_star k L T P Q \<and> ri_lts k L T Q (RIAVOut a v) R \<and> ri_red_star k L T R Y \<and>
    ri_sc J T (ri_pack_process H c t hs Y) V \<and> ri_ewbc k J T U (ri_pack_process H c t hs Y) \<and>
    (\<exists>P0 Released w A S0 W0 GuardStart GuardEnd GateStart GateEnd Qg Ql tail.
      ri_rc_b_record_path k L T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z) acq Released \<and>
      ri_rc_b_record_path k L T Released before S0 \<and> ri_red_cert k L T S0 W0 r \<and>
      ri_rc_b_packet_value_event k L T c t (h # hs) P0 Q R a x
        (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn (t h) b RINameKind RIPZero)) D w A S0 W0 r \<and>
      ri_value_eq T D w v \<and>
      ri_rc_b_record_path k L T W0 between GuardStart \<and> ri_red_cert k L T GuardStart GuardEnd rg \<and>
      ri_rc_b_guard_event k L T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v)) (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg \<and>
      ri_rc_b_record_path k L T GuardEnd middle GateStart \<and> ri_red_cert k L T GateStart GateEnd rl \<and>
      ri_rc_b_gate_event k L T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart GateEnd rl \<and>
      ri_rc_b_record_path k L T GateEnd after W \<and> ri_rc_b_record_path k L T Ql tail Y \<and>
      map ri_red_leaf tail = map ri_red_leaf after)"
proof -
  let ?Start = "RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) Z"
  from ri_rc_b_restrict_record_path[OF fj ft dc ic dis decl pre path subset_refl] obtain W ss where
    run0: "ri_rc_b_record_path k (ri_pack_open_env J H c hs) T ?Start ss W"
    and cores: "list_all2 (ri_rc_b_leaf_core (dom J)) (map ri_red_leaf rs) (map ri_red_leaf ss)"
    and post: "ri_sc J T (ri_pack_restrict H c hs W) V" by (elim exE conjE)
  have run: "ri_rc_b_record_path k L T ?Start ss W" unfolding le by (fact run0)
  have absent: "\<not> ri_barb J T V (t h)" by (rule ri_rc_b_ewbc_no_barb[OF ew uf])
  have noW: "\<not> ri_barb L T W (t h)"
  proof
    assume hit: "ri_barb L T W (t h)"
    have closed: "ri_barb J T (ri_pack_restrict H c hs W) (t h)"
      by (rule ri_rc_b_restrict_barb[OF fj ft dc ic dis decl pub], fact hit[unfolded le])
    have bad: "ri_barb J T V (t h)" by (rule ri_barb_sc[OF post closed])
    show False by (rule notE[OF absent bad])
  qed
  have ref: "ri_sc L T ?Start ?Start"
  proof -
    note fin = ri_proc_wf_finite[OF pw]
    have fw: "ri_proc_wf L T (ri_pack_outputs c t (h # hs))" by (rule ri_pack_outputs_wf[OF fin[THEN conjunct1] ft rows])
    show ?thesis by (rule ri_sc.SCRef, rule ri_colour_par_wf, rule ri_colour_par_wf, fact fw, fact pw, fact zw)
  qed
  from ri_rc_b_acquired_value_success[OF plan pw rows fresh inj dist sub dim xf bf va gm ref run noW]
  obtain Q R Y acq rest before r between rg middle rl after P0 Released w A S0 W0 GuardStart GuardEnd GateStart GateEnd Qg Ql tail where
    split_at: "ss = acq @ rest" and split_tail: "rest = before @ [r] @ between @ [rg] @ middle @ [rl] @ after"
    and body_pre: "ri_red_star k L T P Q" and visible: "ri_lts k L T Q (RIAVOut a v) R"
    and body_post: "ri_red_star k L T R Y" and terminal: "ri_sc L T (RIPPar (ri_pack_outputs c t hs) Y) W"
    and acq_path: "ri_rc_b_record_path k L T ?Start acq Released"
    and prefix_path: "ri_rc_b_record_path k L T Released before S0" and recv_edge: "ri_red_cert k L T S0 W0 r"
    and recv_event: "ri_rc_b_packet_value_event k L T c t (h # hs) P0 Q R a x
      (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn (t h) b RINameKind RIPZero)) D w A S0 W0 r"
    and equal: "ri_value_eq T D w v"
    and guard_path: "ri_rc_b_record_path k L T W0 between GuardStart" and guard_edge: "ri_red_cert k L T GuardStart GuardEnd rg"
    and guard_event: "ri_rc_b_guard_event k L T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v)) (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg"
    and gate_path: "ri_rc_b_record_path k L T GuardEnd middle GateStart" and gate_edge: "ri_red_cert k L T GateStart GateEnd rl"
    and gate_event: "ri_rc_b_gate_event k L T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart GateEnd rl"
    and suffix_path: "ri_rc_b_record_path k L T GateEnd after W" and tail_path: "ri_rc_b_record_path k L T Ql tail Y"
    and leaf_tail: "map ri_red_leaf tail = map ri_red_leaf after"
    by (elim exE conjE)
  have split_full: "ss = acq @ (before @ [r] @ between @ [rg] @ middle @ [rl] @ after)" by (fact split_at[unfolded split_tail])
  have lift: "ri_sc J T (ri_pack_process H c t hs Y) (ri_pack_restrict H c hs W)" unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc[OF fj ft dc ic dis decl], fact terminal[unfolded le])
  have end_at: "ri_sc J T (ri_pack_process H c t hs Y) V" by (rule ri_sc.SCTrans[OF lift post])
  have related: "ri_ewbc k J T U (ri_pack_process H c t hs Y)"
    by (rule ri_weak_equiv_trans, fact ew, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact end_at)
  have events: "(\<exists>P0 Released w A S0 W0 GuardStart GuardEnd GateStart GateEnd Qg Ql tail.
      ri_rc_b_record_path k L T ?Start acq Released \<and>
      ri_rc_b_record_path k L T Released before S0 \<and> ri_red_cert k L T S0 W0 r \<and>
      ri_rc_b_packet_value_event k L T c t (h # hs) P0 Q R a x
        (RIPVGuard (ri_veq_atom (RI_X x) v) (RIPNIn (t h) b RINameKind RIPZero)) D w A S0 W0 r \<and>
      ri_value_eq T D w v \<and>
      ri_rc_b_record_path k L T W0 between GuardStart \<and> ri_red_cert k L T GuardStart GuardEnd rg \<and>
      ri_rc_b_guard_event k L T c t (h # hs) R Qg (RIGValue (ri_veq_atom w v)) (RIPNIn (t h) b RINameKind RIPZero) GuardStart GuardEnd rg \<and>
      ri_rc_b_record_path k L T GuardEnd middle GateStart \<and> ri_red_cert k L T GateStart GateEnd rl \<and>
      ri_rc_b_gate_event k L T c t h hs Qg Ql b RINameKind RIPZero RIPZero GateStart GateEnd rl \<and>
      ri_rc_b_record_path k L T GateEnd after W \<and> ri_rc_b_record_path k L T Ql tail Y \<and>
      map ri_red_leaf tail = map ri_red_leaf after)"
    by (rule exI[where x=P0], rule exI[where x=Released], rule exI[where x=w], rule exI[where x=A], rule exI[where x=S0], rule exI[where x=W0],
        rule exI[where x=GuardStart], rule exI[where x=GuardEnd], rule exI[where x=GateStart], rule exI[where x=GateEnd], rule exI[where x=Qg], rule exI[where x=Ql], rule exI[where x=tail],
        rule conjI, fact acq_path, rule conjI, fact prefix_path, rule conjI, fact recv_edge, rule conjI, fact recv_event, rule conjI, fact equal,
        rule conjI, fact guard_path, rule conjI, fact guard_edge, rule conjI, fact guard_event, rule conjI, fact gate_path, rule conjI, fact gate_edge,
        rule conjI, fact gate_event, rule conjI, fact suffix_path, rule conjI, fact tail_path, fact leaf_tail)
  show ?thesis by (rule exI[where x=W], rule exI[where x=ss], rule exI[where x=Q], rule exI[where x=R], rule exI[where x=Y],
    rule exI[where x=acq], rule exI[where x=before], rule exI[where x=r], rule exI[where x=between], rule exI[where x=rg], rule exI[where x=middle], rule exI[where x=rl], rule exI[where x=after],
    rule conjI, fact run, rule conjI, fact cores, rule conjI, fact split_full, rule conjI, fact body_pre, rule conjI, fact visible, rule conjI, fact body_post, rule conjI, fact end_at, rule conjI, fact related, fact events)
qed


section \<open>Value Field\<close>

(* Source theory: RI_RC_B_Value_Field (v1.1.0). Original body follows. *)

text \<open>Value-output subfield, on an arbitrary common chart. The lock
  and its proof-level index do not change the semantic handle world.
  The defender's one EWBC-selected path is recorded once, before opening
  any handle, and is passed to the record-preserving outer reflection.\<close>
theorem ri_rc_b_value_match_raw:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and out: "ri_lts k (ri_chart_env G H c) T P (RIAVOut a v) R"
  shows "\<exists>B C Y. ri_red_star k (ri_chart_env G H c) T Q B \<and>
    ri_lts k (ri_chart_env G H c) T B (RIAVOut a v) C \<and>
    ri_red_star k (ri_chart_env G H c) T C Y \<and>
    ri_pack_candidate k G H T (ri_config_class G H T c R) (ri_config_class G H T c Y)"
proof -
  let ?E = "ri_chart_env G H c"
  from ri_pack_trigger_exists[OF cp, where Q=Q] obtain t where tok: "ri_pack_trigger_ok G H c P Q t" by (elim exE)
  have fh: "finite (dom H)" by (rule ri_world_finite_parts(2), rule ri_config_rep_world, fact cp)
  from ri_pack_handle_enum[OF fh] obtain hs where dc: "distinct hs" and sets: "set hs = dom H" by (elim exE conjE)
  let ?J = "ri_pack_env G H t"
  let ?OldOpen = "ri_pack_open_env ?J H c hs"
  let ?Pack = "ri_pack_process H c t hs"
  note lay = ri_pack_open_layout[OF cp tok dc sets]
  have tc: "ri_chart_ok ?E H t" by (rule ri_pack_trigger_chart[OF cp cq, THEN iffD1], fact tok)
  have ew: "ri_ewbc k ?J T (?Pack P) (?Pack Q)"
    by (rule ri_pack_candidate_at, fact rel, fact cp, fact cq, rule refl, rule refl, fact tok, fact dc, fact sets)
  from ri_subst_fresh_decl[OF lay(6)] obtain l where lf: "l \<notin> dom ?OldOpen" by (elim exE)
  from ri_subst_fresh_decl[OF fh] obtain h where hf0: "h \<notin> dom H" by (elim exE)
  have hf: "h \<notin> set hs" unfolding sets by (fact hf0)
  let ?c = "c(h := l)"
  let ?t = "t(h := l)"
  let ?PublicLock = "?J(l := Some RINameKind)"
  let ?L = "ri_pack_open_env ?PublicLock H ?c hs"
  let ?O = "RIPNOut l l :: 'd ri_proc"
  let ?F = "ri_pack_outputs ?c ?t hs :: 'd ri_proc"
  let ?PackAux = "ri_pack_process H ?c ?t hs"
  have oldc: "\<And>j. j \<in> set hs \<Longrightarrow> ?c j = c j" using hf by auto
  have oldt: "\<And>j. j \<in> set hs \<Longrightarrow> ?t j = t j" using hf by auto
  have ci: "?c ` set hs = c ` set hs" by (rule image_cong, rule refl, rule oldc, assumption)
  have ti: "?t ` set hs = t ` set hs" by (rule image_cong, rule refl, rule oldt, assumption)
  have clo: "l \<notin> c ` set hs" using lf lay(8) by (auto simp: dom_def)
  have tlo: "l \<notin> t ` set hs" using lf lay(8) by (auto simp: dom_def)
  have jext: "ri_ctx_extends ?J ?OldOpen"
    by (rule ri_rc_b_open_ext[where J="?J" and H=H and c=c and hs=hs], fact lay(4))
  have lj: "l \<notin> dom ?J" using jext lf unfolding ri_ctx_extends_def dom_def by blast
  have le: "l \<notin> dom ?E" using lay(7) lf unfolding ri_ctx_extends_def dom_def by blast
  have off_open: "?L = ri_pack_open_env ?PublicLock H c hs"
    by (rule ri_rc_b_off_index_open[where h=h and hs=hs and c=c and l=l and J="?PublicLock" and H=H], fact hf)
  have update_open: "ri_pack_open_env ?PublicLock H c hs = ?OldOpen(l := Some RINameKind)"
    by (rule ri_pack_open_update_outside[where n=l and c=c and hs=hs and J="?J" and H=H and K=RINameKind], fact clo)
  have lenv: "?L = ?OldOpen(l := Some RINameKind)" by (rule trans[OF off_open update_open])
  have pack_eq: "\<And>R. ?PackAux R = ?Pack R" by (rule ri_rc_b_off_index_process, fact hf)
  have fj: "finite (dom ?PublicLock)" by (rule ri_ctx_update_finite, fact lay(1))
  have fl: "finite (dom ?L)" unfolding lenv by (rule ri_ctx_update_finite, fact lay(6))
  have ft: "finite (dom T)" by (fact lay(2))
  have ic: "inj_on ?c (set hs)" using lay(3) oldc unfolding inj_on_def by metis
  have dis: "?c ` set hs \<inter> dom ?PublicLock = {}" unfolding ci ri_scope_dom_update using clo lay(4) by blast
  have pub: "?t h \<in> dom ?PublicLock" by simp
  have old_trigger_dom: "t ` set hs \<subseteq> dom ?J"
    unfolding ri_pack_env_dom sets by blast
  have public_lock_ext: "ri_ctx_extends ?J ?PublicLock"
    by (rule ri_ctx_fresh_extend, fact lj)
  have public_lock_dom: "dom ?J \<subseteq> dom ?PublicLock"
    by (rule ri_ctx_extension_domain, fact public_lock_ext)
  have old_trigger_big: "t ` set hs \<subseteq> dom ?PublicLock"
    by (rule subset_trans, fact old_trigger_dom, fact public_lock_dom)
  have tsub: "?t ` set hs \<subseteq> dom ?PublicLock"
    unfolding ti by (fact old_trigger_big)
  have rows0: "\<forall>j\<in>set hs. ?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
  proof (rule ballI)
    fix j assume jm: "j \<in> set hs"
    have tj: "?t j = t j" by (rule oldt, fact jm)
    have cj: "?c j = c j" by (rule oldc, fact jm)
    have tl: "t j \<noteq> l" using jm tlo by blast
    have cl: "c j \<noteq> l" using jm clo by blast
    have row: "?OldOpen (t j) = Some RINameKind \<and> ?OldOpen (c j) \<noteq> None"
      by (rule bspec[OF lay(8) jm])
    show "?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
      unfolding lenv tj cj using row tl cl by (simp add: fun_upd_apply)
  qed
  have gm: "?L (?c h) = Some RINameKind" unfolding lenv by simp
  have ch: "?L (?t h) = Some RINameKind" unfolding lenv by simp
  have rows: "\<forall>j\<in>set (h # hs). ?L (?t j) = Some RINameKind \<and> ?L (?c j) \<noteq> None"
    using rows0 gm ch by simp
  have it: "inj_on ?t (set (h # hs))"
    using tok hf tlo unfolding ri_pack_trigger_ok_def sets[symmetric] inj_on_def by auto
  have dt: "distinct (h # hs)" using dc hf by simp
  have ee: "ri_ctx_extends ?E ?L" using lay(7) lf unfolding lenv ri_ctx_extends_def dom_def by auto
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have pl: "ri_proc_wf ?L T P" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cp, fact fl, fact ft, fact ee, fact tex)
  have ql: "ri_proc_wf ?L T Q" by (rule ri_proc_wf_weaken, rule ri_config_rep_proc, fact cq, fact fl, fact ft, fact ee, fact tex)
  have expose: "ri_sc ?E T P (RIPPar (RIPVOut a v) R)" by (rule ri_lts_vout_exposure, fact out)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF expose]]
  have ow: "ri_proc_wf ?E T (RIPVOut a v)" by (fact parts[THEN conjunct1])
  have rw: "ri_proc_wf ?E T R" by (fact parts[THEN conjunct2])
  obtain D where decl: "?E a = Some (RIValueKind D)" and va: "ri_value_adm T v D"
    using ow by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
  have decl_big: "?L a = Some (RIValueKind D)" by (rule ri_ctx_extends_at[OF ee decl])
  have dim: "ri_input_dim ?L (RILeaf a) D" by (rule ri_input_dim.Leaf, fact decl_big)
  have expose_big: "ri_sc ?L T P (RIPPar (RIPVOut a v) R)" by (rule ri_sc_weaken[OF expose fl ft ee tex])
  have out_big: "ri_lts k ?L T P (RIAVOut a v) R" by (rule ri_vout_exposure_lts, fact expose_big)
  from ri_subst_fresh_decl[OF fl] obtain b where bf: "b \<notin> dom ?L" by (elim exE)
  from ri_subst_fresh_decl[OF ft] obtain x where xf: "x \<notin> dom T" by (elim exE)
  let ?Obs = "ri_rc_b_value_observer a x v (?t h) b"
  have obs_w: "ri_proc_wf ?L T ?Obs" by (rule ri_rc_b_value_observer_wf[OF fl ft xf bf ch decl_big va])
  from ri_rc_b_public_plan_layout[where J="?PublicLock" and H=H and c="?c" and hs=hs and L="?L" and t="?t", OF refl obs_w rows0 dis tsub]
  obtain Z where plan: "ri_pack_acquire_plan ?L T ?c ?t hs Z ?Obs" and zj: "ri_proc_wf ?PublicLock T Z"
    and zl: "ri_proc_wf ?L T Z" by (elim exE conjE)
  have lw: "ri_proc_wf ?PublicLock T ?O" by (rule ri_proc_wf.WFNOut, fact fj, fact ft, rule fun_upd_same, rule fun_upd_same)
  have lw': "ri_proc_wf ?PublicLock T (RIPNOut (?t h) (?c h))" by (simp only: fun_upd_same lw)
  have fw: "ri_proc_wf ?L T ?F" by (rule ri_pack_outputs_wf, fact fl, fact ft, fact rows0)
  have ffull: "ri_proc_wf ?L T (ri_pack_outputs ?c ?t (h # hs))" by (rule ri_pack_outputs_wf, fact fl, fact ft, fact rows)
  have pre_p: "ri_sc ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P)))
    (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z))"
  proof -
    note s = ri_rc_b_outer_observer_sc[where L="?L", OF refl fj ft dc ic dis lay(5) zj lw' pl fw]
    show ?thesis using s by (simp only: fun_upd_same pack_eq)
  qed
  have pre_q: "ri_sc ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q)))
    (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z))"
  proof -
    note s = ri_rc_b_outer_observer_sc[where L="?L", OF refl fj ft dc ic dis lay(5) zj lw' ql fw]
    show ?thesis using s by (simp only: fun_upd_same pack_eq)
  qed
  have ew1: "ri_ewbc k ?PublicLock T (?Pack P) (?Pack Q)"
    by (rule ri_ewbc_public_extension, fact ew, fact fj, rule ri_ctx_fresh_extend, fact lj)
  have start: "ri_ewbc k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) (RIPPar Z (RIPPar ?O (?Pack Q)))"
    by (rule ri_pack_ewbc_public_par, rule ri_pack_ewbc_public_par, fact ew1, fact lw, fact zj)
  have sub: "set hs \<subseteq> set (h # hs)"
  proof (rule subsetI)
    fix j assume mem: "j \<in> set hs"
    show "j \<in> set (h # hs)"
      by (simp only: list.set, rule insertI2, fact mem)
  qed
  have source_open: "ri_red_star k ?L T (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z) (RIPPar ?F R)"
    by (rule ri_rc_b_acquired_value_replay[OF plan out_big decl_big va xf bf rows gm sub])
  have source_closed: "ri_red_star k ?PublicLock T
      (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) P) Z)) (?PackAux R)"
    unfolding ri_pack_process_def by (rule ri_rc_b_restrict_star_forward[OF fj ft dc ic dis lay(5)], fact source_open)
  from ri_rc_b_star_from_sc[OF pre_p source_closed] obtain U where source: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack P))) U"
    and usc: "ri_sc ?PublicLock T U (?PackAux R)" by (elim exE conjE)
  from ri_weak_equiv_star[OF start source] obtain V where defend: "ri_red_star k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q))) V"
    and end_ew: "ri_ewbc k ?PublicLock T U V" by (elim exE conjE)
  have end_source: "ri_ewbc k ?PublicLock T (?PackAux R) V"
    by (rule ri_weak_equiv_trans, rule ri_sc_weak_equiv, rule ri_sc.SCSym, fact usc, fact end_ew)
  have cr: "ri_config_rep G H T c R" by (rule ri_causal_rep_from_wf[OF cp rw])
  have tok_r: "ri_pack_trigger_ok G H c R R t" by (rule ri_pack_trigger_chart[OF cr cr, THEN iffD2], fact tc)
  have rwpack: "ri_proc_wf ?J T (?Pack R)" by (rule ri_pack_process_wf[OF cr tok_r dc sets])
  have ufree: "?t h \<notin> ri_proc_names (?PackAux R)"
    using ri_proc_wf_names[OF rwpack] lj by (simp only: fun_upd_same pack_eq, blast)
  have tn: "t ` set hs \<inter> dom ?E = {}" using tc unfolding ri_chart_ok_def sets by blast
  have qnames: "ri_proc_names Q \<subseteq> dom ?E" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cq)
  have full_triggers: "?t ` set (h # hs) = insert l (t ` set hs)" by (simp only: list.set image_insert fun_upd_same ti)
  have qfresh: "?t ` set (h # hs) \<inter> ri_proc_names Q = {}" unfolding full_triggers using tn le qnames by blast
  have pre: "ri_sc ?PublicLock T (ri_pack_restrict H ?c hs (RIPPar (RIPPar (ri_pack_outputs ?c ?t (h # hs)) Q) Z))
      (RIPPar Z (RIPPar ?O (?Pack Q)))" by (rule ri_sc.SCSym, fact pre_q)
  from ri_rc_b_record_path_total[OF defend] obtain rs where outer_path: "ri_rc_b_record_path k ?PublicLock T (RIPPar Z (RIPPar ?O (?Pack Q))) rs V" by (elim exE)
  from ri_rc_b_outer_value_success[where J="?PublicLock" and H=H and c="?c" and t="?t" and hs=hs and h=h and readers=hs and L="?L" and P=Q and U="?PackAux R",
      OF refl fj ft dc ic dis lay(5) pub plan ql zl rows qfresh it dt sub dim xf bf va gm pre outer_path end_source ufree]
  obtain B C Y where pre_big: "ri_red_star k ?L T Q B" and vis_big: "ri_lts k ?L T B (RIAVOut a v) C"
    and post_big: "ri_red_star k ?L T C Y" and end_at: "ri_ewbc k ?PublicLock T (?PackAux R) (?PackAux Y)" by (elim exE conjE)
  have pre_small: "ri_red_star k ?E T Q B" by (rule ri_red_star_strengthen_names[OF pre_big ee qnames])
  have cb: "ri_config_rep G H T c B" by (rule ri_cpar_star_rep[OF cq pre_small])
  have bn: "ri_proc_names B \<subseteq> dom ?E" by (rule ri_proc_wf_names, rule ri_config_rep_proc, fact cb)
  have expose_c: "ri_sc ?E T B (RIPPar (RIPVOut a v) C)"
    by (rule ri_sc_strengthen_names, rule ri_lts_vout_exposure, fact vis_big, fact ee, fact bn)
  have vis_small: "ri_lts k ?E T B (RIAVOut a v) C" by (rule ri_vout_exposure_lts, fact expose_c)
  have cw: "ri_proc_wf ?E T C" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, fact expose_c)
  have cn: "ri_proc_names C \<subseteq> dom ?E" by (rule ri_proc_wf_names, fact cw)
  have post_small: "ri_red_star k ?E T C Y" by (rule ri_red_star_strengthen_names[OF post_big ee cn])
  have cc: "ri_config_rep G H T c C" by (rule ri_causal_rep_from_wf[OF cb cw])
  have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_star_rep[OF cc post_small])
  have tok_y: "ri_pack_trigger_ok G H c Y Y t" by (rule ri_pack_trigger_chart[OF cy cy, THEN iffD2], fact tc)
  have ywpack: "ri_proc_wf ?J T (?Pack Y)" by (rule ri_pack_process_wf[OF cy tok_y dc sets])
  have final_ew: "ri_ewbc k ?J T (?Pack R) (?Pack Y)"
    by (rule ri_rc_b_ewbc_drop_lock, fact end_at[unfolded pack_eq], fact rwpack, fact ywpack, fact lj)
  have tok_final: "ri_pack_trigger_ok G H c R Y t" by (rule ri_pack_trigger_chart[OF cr cy, THEN iffD2], fact tc)
  have candidate: "ri_pack_candidate k G H T (ri_config_class G H T c R) (ri_config_class G H T c Y)"
    unfolding ri_pack_candidate_def by (rule exI[where x=c], rule exI[where x=R], rule exI[where x=Y], rule exI[where x=t], rule exI[where x=hs],
      rule conjI, fact cr, rule conjI, fact cy, rule conjI, rule refl, rule conjI, rule refl, rule conjI, fact tok_final, rule conjI, fact dc, rule conjI, fact sets, fact final_ew)
  show ?thesis by (rule exI[where x=B], rule exI[where x=C], rule exI[where x=Y], rule conjI, fact pre_small, rule conjI, fact vis_small, rule conjI, fact post_small, fact candidate)
qed

text \<open>The exact value-output part of the original Pack Out clause.
  No extra reflection hypothesis or NWSS output field is assumed.\<close>
theorem ri_pack_candidate_value_out:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_pack_candidate k G H T X Y"
    and attack: "ri_nb_class_step k G H T X (RISNVOut u v) A"
  shows "\<exists>B. ri_sem_weak_out k G H T Y (RISNVOut u v) B \<and> ri_pack_candidate k G H T A B"
proof -
  from rel obtain c P Q t hs where cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and xx: "X = ri_config_class G H T c P" and yy: "Y = ri_config_class G H T c Q"
    unfolding ri_pack_candidate_def by (elim exE conjE)
  have ok: "ri_nb_ok G H T (RISNVOut u v)" by (fact attack[unfolded ri_nb_class_step_def, THEN conjunct1])
  note raw = ri_nb_class_step_rep[OF cp ok, THEN iffD1, OF attack[unfolded xx], unfolded ri_nb_realize.simps ri_nb_target.simps]
  from raw obtain R where out: "ri_lts k (ri_chart_env G H c) T P (RIAVOut (ri_realize_ref c u) v) R"
    and aa: "A = ri_config_class G H T c R" by (elim exE conjE)
  from ri_rc_b_value_match_raw[OF rel[unfolded xx yy] cp cq out] obtain B C Z where
    pre: "ri_red_star k (ri_chart_env G H c) T Q B" and vis: "ri_lts k (ri_chart_env G H c) T B (RIAVOut (ri_realize_ref c u) v) C"
    and post: "ri_red_star k (ri_chart_env G H c) T C Z" and related: "ri_pack_candidate k G H T (ri_config_class G H T c R) (ri_config_class G H T c Z)" by (elim exE conjE)
  have label: "ri_sem_output_label (RISNVOut u v)" by simp
  have weak: "ri_sem_weak_out k G H T Y (RISNVOut u v) (ri_config_class G H T c Z)" unfolding yy
    by (rule ri_sem_weak_out_rep[OF cq label ok, THEN iffD2], rule exI[where x=B], rule exI[where x=C], rule exI[where x=Z],
      rule conjI, fact pre, simp only: ri_nb_realize.simps, rule conjI, fact vis, rule conjI, fact post, rule refl)
  show ?thesis by (rule exI[where x="ri_config_class G H T c Z"], rule conjI, fact weak, fact related[folded aa])
qed

end
