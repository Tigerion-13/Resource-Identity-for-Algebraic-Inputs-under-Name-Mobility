theory RI_RC_B_Name_Success
  imports RI_RC_B_Name_Packet
begin

lemma ri_rc_b_name_eq_receive:
  assumes "v \<noteq> x"
  shows "ri_ncond_rename (id(x := m)) (ri_name_eq_atom x v) = ri_name_eq_atom m v"
  using assms by (simp add: ri_ncond_rename_def RI_Guard_Syntax.ri_guard_map.simps ri_natom_rename.simps)

lemma ri_rc_b_name_output_names:
  assumes out: "ri_lts k G T P (RIANOut a m) R"
  shows "ri_proc_names R \<subseteq> ri_proc_names P"
  using ri_sc_names[OF ri_lts_nout_exposure[OF out]] by (auto simp: ri_names_par)

lemma ri_rc_b_bound_output_names:
  assumes out: "ri_lts k G T P (RIABOut a m K) R"
  shows "ri_proc_names R \<subseteq> insert m (ri_proc_names P)"
  using ri_sc_names[OF ri_lts_bout_exposure[OF out]] by (auto simp: ri_names_par ri_names_new)

text \<open>Direct-L in the already opened environment. The gate event, its
source SC, its target SC and the unmodified actual suffix are returned
by the same guard/gate inversion. No administrative equivalence is used.\<close>
lemma ri_rc_b_name_direct_l:
  fixes G :: "'d::fs ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P)
       (RIPNGuard g (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)))) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and zf: "z \<notin> dom G" and gm: "G (c h) = Some RINameKind"
    and tail_wf: "ri_proc_wf G T (ri_rc_b_name_tail opt m)"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>pre rg middle rl post S W U Z Q R.
    rs = pre @ [rg] @ middle @ [rl] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W rg \<and>
    ri_rc_b_guard_event k G T c t (h # hs) P Q (RIGName g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)) S W rg \<and>
    ri_nverdict G g = RITrue \<and> ri_red_star k G T P Q \<and>
    ri_rc_b_record_path k G T W middle U \<and> ri_red_cert k G T U Z rl \<and>
    ri_rc_b_gate_event k G T c t h hs Q R z RINameKind (ri_rc_b_name_tail opt m) (ri_rc_b_name_tail opt m) U Z rl \<and>
    ri_red_star k G T Q R \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) R) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m))) U \<and>
    ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) (ri_rc_b_name_tail opt m)) Z \<and>
    ri_rc_b_record_path k G T Z post V"
proof -
  let ?Tail = "ri_rc_b_name_tail opt m :: 'd ri_proc"
  let ?Gate = "RIPNIn (t h) z RINameKind ?Tail"
  have graph: "ri_proc_subst (G(z := Some RINameKind)) T G T (id(z := c h)) RI_X ?Tail ?Tail"
    by (rule ri_rc_b_name_tail_gate_graph[OF tail_wf zf gm])
  have sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_guard_wrap (RIGName g) ?Gate)) Start"
    unfolding ri_guard_wrap.simps by (fact initial)
  from ri_rc_b_guard_gate_success[OF sc fresh inj dist zf gm graph run absent] obtain pre rg middle rl post S W U Z Q R where
    split_at: "rs = pre @ [rg] @ middle @ [rl] @ post" and prefix_path: "ri_rc_b_record_path k G T Start pre S" and guard_edge: "ri_red_cert k G T S W rg"
    and guard_event: "ri_rc_b_guard_event k G T c t (h # hs) P Q (RIGName g) ?Gate S W rg"
    and truth: "ri_guard_verdict G T (RIGName g) = RITrue" and body_pre: "ri_red_star k G T P Q"
    and gate_sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) Q) ?Gate) W"
    and mid: "ri_rc_b_record_path k G T W middle U" and gate_edge: "ri_red_cert k G T U Z rl"
    and gate_event: "ri_rc_b_gate_event k G T c t h hs Q R z RINameKind ?Tail ?Tail U Z rl"
    and body_more: "ri_red_star k G T Q R" and terminal: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) ?Tail) Z"
    and suffix: "ri_rc_b_record_path k G T Z post V" by (elim exE conjE)
  have source: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) R) ?Gate) U"
    using gate_event unfolding ri_rc_b_gate_event_def by blast
  show ?thesis by (rule exI[where x=pre], rule exI[where x=rg], rule exI[where x=middle], rule exI[where x=rl], rule exI[where x=post], rule exI[where x=S], rule exI[where x=W], rule exI[where x=U], rule exI[where x=Z], rule exI[where x=Q], rule exI[where x=R],
    rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact guard_edge, rule conjI, fact guard_event,
    rule conjI, fact truth[unfolded ri_guard_verdict.simps], rule conjI, fact body_pre, rule conjI, fact mid, rule conjI, fact gate_edge, rule conjI, fact gate_event,
    rule conjI, fact body_more, rule conjI, fact source, rule conjI, fact terminal, fact suffix)
qed

text \<open>Post-L is ordinary inert packet reflection. A bound test adds
exactly one new output, not a second copy of the old packet.\<close>
lemma ri_rc_b_name_post_l:
  fixes G :: "'d::fs ri_nctx"
  assumes sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (ri_rc_b_name_tail opt m)) Start"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
    and new_fresh: "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names P"
    and jf: "j \<notin> set hs"
    and run: "ri_rc_b_record_path k G T Start rs V"
  shows "\<exists>Y ss. ri_rc_b_record_path k G T P ss Y \<and>
     map ri_red_leaf ss = map ri_red_leaf rs \<and>
     ri_sc G T (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  note parts = ri_completion_wf_par_components[OF ri_sc_source[OF sc]]
  note inside = ri_completion_wf_par_components[OF parts[THEN conjunct1]]
  have fw: "ri_proc_wf G T ?F" by (fact inside[THEN conjunct1])
  have pw: "ri_proc_wf G T P" by (fact inside[THEN conjunct2])
  show ?thesis
  proof (cases opt)
    case None
    have pre: "ri_sc G T (RIPPar ?F P) Start"
      by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_sc_par_unit, fact parts[THEN conjunct1], fact sc[unfolded None ri_rc_b_name_tail.simps])
    show ?thesis unfolding None option.case by (rule ri_rc_b_packet_record_path[OF pre fresh run])
  next
    case (Some s)
    have ow: "ri_proc_wf G T (RIPNOut s m)" by (fact parts[THEN conjunct2, unfolded Some ri_rc_b_name_tail.simps])
    have old: "ri_pack_outputs (c(j := m)) (t(j := s)) hs = ?F"
      using jf by (induction hs) auto
    have packet: "ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs) = RIPPar (RIPNOut s m) ?F"
      by (simp only: ri_pack_outputs.simps fun_upd_same old)
    have arrange: "ri_sc G T (RIPPar (RIPPar (RIPNOut s m) ?F) P) (RIPPar (RIPPar ?F P) (RIPNOut s m))"
      by (rule ri_sc.SCTrans, rule ri_sc_par_assoc_wf[OF ow fw pw], rule ri_sc_par_comm_wf, fact ow, fact parts[THEN conjunct1])
    have pre: "ri_sc G T (RIPPar (ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) P) Start"
      unfolding packet by (rule ri_sc.SCTrans, fact arrange, fact sc[unfolded Some ri_rc_b_name_tail.simps])
    have tf: "(t(j := s)) ` set (j # hs) \<inter> ri_proc_names P = {}" using fresh new_fresh Some jf by auto
    show ?thesis unfolding Some option.case by (rule ri_rc_b_packet_record_path[OF pre tf run])
  qed
qed

text \<open>The selected owner is opened only at the actual receiving edge.
The old environment and its public lock remain fixed; the actual suffix
is transported once under that owner, with a pointwise primitive-core
certificate and reclosure at the original endpoint.\<close>
lemma ri_rc_b_name_open_suffix:
  fixes G :: "'d::fs ri_nctx"
  assumes mf: "m \<notin> dom G" and sc: "ri_sc G T (RIPNew m K A) Start"
    and run: "ri_rc_b_record_path k G T Start rs V" and lock: "l \<in> dom G"
    and absent: "\<not> ri_barb G T V l"
  shows "\<exists>B ss. ri_rc_b_record_path k (G(m := Some K)) T A ss B \<and>
    list_all2 (ri_rc_b_leaf_core (dom G)) (map ri_red_leaf rs) (map ri_red_leaf ss) \<and>
    ri_sc G T (RIPNew m K B) V \<and> \<not> ri_barb (G(m := Some K)) T B l"
proof -
  from ri_rc_b_open_record_path[OF mf sc run subset_refl] obtain B ss where path: "ri_rc_b_record_path k (G(m := Some K)) T A ss B"
    and cores: "list_all2 (ri_rc_b_leaf_core (dom G)) (map ri_red_leaf rs) (map ri_red_leaf ss)"
    and endpoint: "ri_sc G T (RIPNew m K B) V" by (elim exE conjE)
  note fin = ri_proc_wf_finite[OF ri_sc_source[OF endpoint]]
  have noB: "\<not> ri_barb (G(m := Some K)) T B l"
  proof
    assume hit: "ri_barb (G(m := Some K)) T B l"
    have closed: "ri_barb G T (RIPNew m K B) l" by (rule ri_barb_under_new[OF hit lock mf fin[THEN conjunct1] fin[THEN conjunct2]])
    have bad: "ri_barb G T V l" by (rule ri_barb_sc[OF endpoint closed])
    show False by (rule notE[OF absent bad])
  qed
  show ?thesis by (rule exI[where x=B], rule exI[where x=ss], rule conjI, fact path, rule conjI, fact cores, rule conjI, fact endpoint, fact noB)
qed

text \<open>Exact receive continuation in either world. This is a common
component of Free Name Out and Bound Out: the kind of the received name
is not used to decide success before the guard is run.\<close>
lemma ri_rc_b_received_name_sc:
  fixes G J :: "'d::fs ri_nctx"
  assumes fin: "finite (dom G)" "finite (dom J)" "finite (dom T)"
    and ext: "ri_ctx_extends G J" and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and dm: "J m = Some K" and lock: "G l = Some RINameKind" and zf: "z \<notin> dom J"
    and guard: "ri_ncond_wf (G(x := Some K)) g" and trigger: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind"
    and edge: "ri_lts k G T (ri_rc_b_name_observer a x K g l b opt) (RIANIn a n K) X"
    and actual: "ri_proc_subst (G(n := Some K)) T J T (id(n := m)) RI_X X Y"
  shows "ri_sc J T Y (RIPNGuard (ri_ncond_rename (id(x := m)) g) (RIPNIn l z RINameKind (ri_rc_b_name_tail opt m)))"
proof -
  note intended = ri_rc_b_name_guard_graph[OF fin ext xf bf bx dm lock zf guard trigger]
  show ?thesis by (rule ri_rc_b_isolated_receive_cross, fact edge[unfolded ri_rc_b_name_observer_def], fact xf, fact intended, fact actual)
qed

lemma ri_rc_b_name_tail_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and dm: "G m = Some K"
    and trig: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind"
  shows "ri_proc_wf G T (ri_rc_b_name_tail opt m)"
proof (cases opt)
  case None show ?thesis unfolding None ri_rc_b_name_tail.simps by (rule ri_proc_wf.WFZero, fact fg, fact ft)
next
  case (Some s)
  have d: "G s = Some RINameKind" using trig Some by blast
  show ?thesis unfolding Some ri_rc_b_name_tail.simps by (rule ri_proc_wf.WFNOut, fact fg, fact ft, fact d, fact dm)
qed

text \<open>Same suffix from the received continuation to the actual
terminal. Return the actual lock source/target through direct-L, then
reflect the remaining supplied suffix as an inert packet.\<close>
lemma ri_rc_b_name_after_receive:
  fixes G :: "'d::fs ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P)
       (RIPNGuard g (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)))) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and zf: "z \<notin> dom G" and gm: "G (c h) = Some RINameKind"
    and tail_wf: "ri_proc_wf G T (ri_rc_b_name_tail opt m)"
    and nf: "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names P"
    and jf: "j \<notin> set hs"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>Y pre rg middle rl post S W U Z Q R ss.
    ri_nverdict G g = RITrue \<and> ri_red_star k G T P Y \<and>
    rs = pre @ [rg] @ middle @ [rl] @ post \<and>
    ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W rg \<and>
    ri_rc_b_guard_event k G T c t (h # hs) P Q (RIGName g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)) S W rg \<and>
    ri_rc_b_record_path k G T W middle U \<and> ri_red_cert k G T U Z rl \<and>
    ri_rc_b_gate_event k G T c t h hs Q R z RINameKind (ri_rc_b_name_tail opt m) (ri_rc_b_name_tail opt m) U Z rl \<and>
    ri_rc_b_record_path k G T Z post V \<and> ri_rc_b_record_path k G T R ss Y \<and>
    map ri_red_leaf ss = map ri_red_leaf post \<and>
    ri_sc G T (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V"
proof -
  from ri_rc_b_name_direct_l[OF initial fresh inj dist zf gm tail_wf run absent] obtain pre rg middle rl post S W U Z Q R where
    split_at: "rs = pre @ [rg] @ middle @ [rl] @ post" and prefix_path: "ri_rc_b_record_path k G T Start pre S" and guard_edge: "ri_red_cert k G T S W rg"
    and guard_event: "ri_rc_b_guard_event k G T c t (h # hs) P Q (RIGName g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m)) S W rg"
    and truth: "ri_nverdict G g = RITrue" and body_pre: "ri_red_star k G T P Q"
    and mid: "ri_rc_b_record_path k G T W middle U" and gate_edge: "ri_red_cert k G T U Z rl"
    and gate_event: "ri_rc_b_gate_event k G T c t h hs Q R z RINameKind (ri_rc_b_name_tail opt m) (ri_rc_b_name_tail opt m) U Z rl"
    and body_more: "ri_red_star k G T Q R"
    and gate_source: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) R) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m))) U"
    and terminal: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) R) (ri_rc_b_name_tail opt m)) Z"
    and suffix: "ri_rc_b_record_path k G T Z post V" by (elim exE conjE)
  have body_to_l: "ri_red_star k G T P R" by (rule rtranclp_trans[OF body_pre body_more])
  have rf: "t ` set hs \<inter> ri_proc_names R = {}" using fresh ri_red_star_names_subset[OF body_to_l] by auto
  have nf': "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names R" using nf ri_red_star_names_subset[OF body_to_l] by blast
  from ri_rc_b_name_post_l[OF terminal rf nf' jf suffix] obtain Y ss where body_path: "ri_rc_b_record_path k G T R ss Y"
    and leaves: "map ri_red_leaf ss = map ri_red_leaf post"
    and endpoint: "ri_sc G T (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V" by (elim exE conjE)
  have body: "ri_red_star k G T P Y" by (rule rtranclp_trans, fact body_to_l, rule ri_rc_b_record_path_forget, fact body_path)
  show ?thesis by (rule exI[where x=Y], rule exI[where x=pre], rule exI[where x=rg], rule exI[where x=middle], rule exI[where x=rl], rule exI[where x=post], rule exI[where x=S], rule exI[where x=W], rule exI[where x=U], rule exI[where x=Z], rule exI[where x=Q], rule exI[where x=R], rule exI[where x=ss],
    rule conjI, fact truth, rule conjI, fact body, rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact guard_edge, rule conjI, fact guard_event, rule conjI, fact mid, rule conjI, fact gate_edge, rule conjI, fact gate_event, rule conjI, fact suffix, rule conjI, fact body_path, rule conjI, fact leaves, fact endpoint)
qed

end
