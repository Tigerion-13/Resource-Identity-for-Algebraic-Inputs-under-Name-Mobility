theory RI_RC_B_Name_Reflection
  imports RI_RC_B_Name_Success
begin

text \<open>The test is not assumed to accept a public or a private payload.
The actual selected receive determines which environment is used. In the
private branch, open exactly its owner over the supplied remaining record
list, and reclose the terminal. Guard success is an output of this proof.
\<close>
theorem ri_rc_b_name_reflect:
  fixes G :: "'d::fs ri_nctx"
  assumes initial: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (h # hs)) P) (ri_rc_b_name_observer a x K g (t h) b opt)) Start"
    and fresh: "t ` set (h # hs) \<inter> ri_proc_names P = {}"
    and rows: "\<forall>i\<in>set (h # hs). G (t i) = Some RINameKind \<and> G (c i) \<noteq> None"
    and af: "a \<notin> t ` set (h # hs)"
    and inj: "inj_on t (set (h # hs))" and dist: "distinct (h # hs)"
    and xf: "x \<notin> dom G" and bf: "b \<notin> dom G" and bx: "b \<noteq> x"
    and lock: "G (t h) = Some RINameKind" and gm: "G (c h) = Some RINameKind"
    and guard: "ri_ncond_wf (G(x := Some K)) g"
    and trigger: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind \<and> s \<notin> ri_proc_names P"
    and jf: "j \<notin> set hs"
    and run: "ri_rc_b_record_path k G T Start rs V" and absent: "\<not> ri_barb G T V (t h)"
  shows "\<exists>Q R m Y pre r post S W f M d N.
    rs = pre @ [r] @ post \<and> ri_rc_b_record_path k G T Start pre S \<and> ri_red_cert k G T S W r \<and>
    ri_rc_b_record_path k G T W post V \<and> ri_red_star k G T P Q \<and>
    ri_rc_b_selected_name k G T (RIPPar (ri_pack_outputs c t (h # hs)) Q) a x K
      (RIPNGuard g (RIPNIn (t h) b RINameKind (ri_rc_b_name_tail opt x))) W (RIBRCong f M r d N) \<and>
    ((G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and>
      ri_nverdict (G(m := Some K)) (ri_ncond_rename (id(x := m)) g) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and>
      ri_sc G T (RIPNew m K (RIPPar (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs)) Y)) V))"
proof -
  let ?F = "ri_pack_outputs c t (h # hs) :: 'd ri_proc"
  let ?Body = "RIPNGuard g (RIPNIn (t h) b RINameKind (ri_rc_b_name_tail opt x))"
  let ?I = "RIPNIn a x K ?Body"
  let ?Packet = "(\<lambda>m. (case opt of None \<Rightarrow> ri_pack_outputs c t hs | Some s \<Rightarrow> ri_pack_outputs (c(j := m)) (t(j := s)) (j # hs))) :: ri_name \<Rightarrow> 'd ri_proc"
  note fin = ri_proc_wf_finite[OF ri_sc_source[OF initial]]
  have fg: "finite (dom G)" by (fact fin[THEN conjunct1])
  have ft: "finite (dom T)" by (fact fin[THEN conjunct2])
  have trig: "\<forall>s. opt = Some s \<longrightarrow> G s = Some RINameKind" using trigger by blast
  from ri_rc_b_first_packet_name[OF initial[unfolded ri_rc_b_name_observer_def] fresh run absent] obtain pre r post S W Q f M d N where
    split_at: "rs = pre @ [r] @ post" and prefix_path: "ri_rc_b_record_path k G T Start pre S" and receive_edge: "ri_red_cert k G T S W r"
    and suffix: "ri_rc_b_record_path k G T W post V" and body_pre: "ri_red_star k G T P Q"
    and pre_sc: "ri_sc G T (RIPPar (RIPPar ?F Q) ?I) S"
    and selected: "ri_rc_b_selected_name k G T (RIPPar ?F Q) a x K ?Body W (RIBRCong f M r d N)" by (elim exE conjE)
  from ri_rc_b_selected_name_packet[OF selected af] obtain J U L Wprim m n A B q i R X Yrecv where
    leaf_at: "ri_red_leaf (RIBRCong f M r d N) = (J,U,L,Wprim,RIBPNCom a m n K A B)"
    and send_at: "ri_record_prefix_origin (RIBRCong f M r d N) RITagNOut [RIBLeft] = RIBLeft # RIBRight # q"
    and recv_at: "ri_record_prefix_origin (RIBRCong f M r d N) RITagNIn [RIBRight] = RIBRight # i"
    and input: "ri_lts k G T ?I (RIANIn a n K) X"
    and branches: "(G m = Some K \<and> ri_all_cut G T Q q R \<and> ri_lts k G T Q (RIANOut a m) R \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Yrecv \<and> ri_sc G T (RIPPar (RIPPar ?F R) Yrecv) W) \<or>
      (m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path (RIBRCong f M r d N)) \<and> n \<noteq> m \<and>
       ri_lts k G T Q (RIABOut a m K) R \<and> ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Yrecv \<and>
       ri_sc G T (RIPNew m K (RIPPar (RIPPar ?F R) Yrecv)) W)" by (elim exE conjE)
  have input_at: "ri_lts k G T (ri_rc_b_name_observer a x K g (t h) b opt) (RIANIn a n K) X" unfolding ri_rc_b_name_observer_def by (fact input)
  have qnames: "ri_proc_names Q \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact body_pre)
  have qf: "t ` set (h # hs) \<inter> ri_proc_names Q = {}" using fresh qnames by blast
  have success: "\<exists>Y. (G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue \<and>
      ri_red_star k G T R Y \<and> ri_sc G T (RIPPar (?Packet m) Y) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and> ri_nverdict (G(m := Some K)) (ri_ncond_rename (id(x := m)) g) = RITrue \<and>
      ri_red_star k (G(m := Some K)) T R Y \<and> ri_sc G T (RIPNew m K (RIPPar (?Packet m) Y)) V)"
  using branches
  proof (elim disjE)
    assume public_branch: "G m = Some K \<and> ri_all_cut G T Q q R \<and> ri_lts k G T Q (RIANOut a m) R \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Yrecv \<and> ri_sc G T (RIPPar (RIPPar ?F R) Yrecv) W"
    from public_branch have dm: "G m = Some K" and out: "ri_lts k G T Q (RIANOut a m) R"
      and actual: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Yrecv"
      and mix: "ri_sc G T (RIPPar (RIPPar ?F R) Yrecv) W" by blast+
    have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
    have rnames: "ri_proc_names R \<subseteq> ri_proc_names Q" by (rule ri_rc_b_name_output_names, fact out)
    have rf: "t ` set (h # hs) \<inter> ri_proc_names R = {}" using qf rnames by blast
    have nf: "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names R" using trigger qnames rnames by blast
    from ri_subst_fresh_decl[OF fg] obtain z where zf: "z \<notin> dom G" by (elim exE)
    note receive = ri_rc_b_received_name_sc[OF fg fg ft ext xf bf bx dm lock zf guard trig input_at actual]
    let ?Guard = "RIPNGuard (ri_ncond_rename (id(x := m)) g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m))"
    have packet_wf: "ri_proc_wf G T (RIPPar ?F R)" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_source, fact mix)
    have initial_guard: "ri_sc G T (RIPPar (RIPPar ?F R) ?Guard) W" by (rule ri_sc.SCTrans, rule ri_sc_par_right, fact packet_wf, rule ri_sc.SCSym, fact receive, fact mix)
    have tail_wf: "ri_proc_wf G T (ri_rc_b_name_tail opt m)" by (rule ri_rc_b_name_tail_wf[OF fg ft dm trig])
    note success_at = ri_rc_b_name_after_receive[where j=j, OF initial_guard rf inj dist zf gm tail_wf nf jf suffix absent]
    from success_at have assembled: "\<exists>Z. ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue \<and> ri_red_star k G T R Z \<and> ri_sc G T (RIPPar (?Packet m) Z) V" by blast
    from assembled obtain Z where truth: "ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue" and body_post: "ri_red_star k G T R Z" and terminal: "ri_sc G T (RIPPar (?Packet m) Z) V" by (elim exE conjE)
    show ?thesis by (rule exI[where x=Z], rule disjI1, rule conjI, fact dm, rule conjI, fact out, rule conjI, fact truth, rule conjI, fact body_post, fact terminal)
  next
    assume private_branch: "m \<notin> dom G \<and> J m = Some K \<and> m \<in> ri_boundary_binders (ri_red_path (RIBRCong f M r d N)) \<and> n \<noteq> m \<and>
       ri_lts k G T Q (RIABOut a m K) R \<and> ri_proc_subst (G(n := Some K)) T (G(m := Some K)) T (id(n := m)) RI_X X Yrecv \<and>
       ri_sc G T (RIPNew m K (RIPPar (RIPPar ?F R) Yrecv)) W"
    let ?Opened = "G(m := Some K)"
    from private_branch have mf: "m \<notin> dom G" and out: "ri_lts k G T Q (RIABOut a m K) R"
      and actual: "ri_proc_subst (G(n := Some K)) T ?Opened T (id(n := m)) RI_X X Yrecv"
      and mix: "ri_sc G T (RIPNew m K (RIPPar (RIPPar ?F R) Yrecv)) W" by blast+
    have fj: "finite (dom ?Opened)" by (rule ri_ctx_update_finite, fact fg)
    have ext: "ri_ctx_extends G ?Opened" by (rule ri_ctx_fresh_extend, fact mf)
    have dm: "?Opened m = Some K" by simp
    have lock_open: "?Opened (t h) = Some RINameKind" by (rule ri_ctx_extends_at[OF ext lock])
    have gm_open: "?Opened (c h) = Some RINameKind" by (rule ri_ctx_extends_at[OF ext gm])
    have trig_open: "\<forall>s. opt = Some s \<longrightarrow> ?Opened s = Some RINameKind" using trig ri_ctx_extends_at[OF ext] by blast
    have maux: "m \<notin> t ` set (h # hs)"
      using mf rows by auto
    have rnames: "ri_proc_names R \<subseteq> insert m (ri_proc_names Q)" by (rule ri_rc_b_bound_output_names, fact out)
    have rf: "t ` set (h # hs) \<inter> ri_proc_names R = {}" using qf rnames maux by blast
    have nf: "\<forall>s. opt = Some s \<longrightarrow> s \<notin> ri_proc_names R"
    proof (intro allI impI)
      fix s
      assume opt_at: "opt = Some s"
      have decl: "G s = Some RINameKind" using trigger opt_at by blast
      have pfree: "s \<notin> ri_proc_names P" using trigger opt_at by blast
      have sdom: "s \<in> dom G" by (rule domI, fact decl)
      have sm: "s \<noteq> m"
      proof
        assume eq: "s = m"
        have mdom: "m \<in> dom G" by (fact sdom[unfolded eq])
        show False by (rule notE[OF mf mdom])
      qed
      show "s \<notin> ri_proc_names R"
      proof
        assume mem: "s \<in> ri_proc_names R"
        have in_insert: "s \<in> insert m (ri_proc_names Q)"
          by (rule subsetD[OF rnames mem])
        have qmem: "s \<in> ri_proc_names Q"
          using in_insert sm by simp
        have pmem: "s \<in> ri_proc_names P" by (rule subsetD[OF qnames qmem])
        show False by (rule notE[OF pfree pmem])
      qed
    qed
    from ri_subst_fresh_decl[OF fj] obtain z where zf: "z \<notin> dom ?Opened" by (elim exE)
    note receive = ri_rc_b_received_name_sc[OF fg fj ft ext xf bf bx dm lock zf guard trig input_at actual]
    let ?Guard = "RIPNGuard (ri_ncond_rename (id(x := m)) g) (RIPNIn (t h) z RINameKind (ri_rc_b_name_tail opt m))"
    have lock_dom: "t h \<in> dom G" using lock by auto
    from ri_rc_b_name_open_suffix[OF mf mix suffix lock_dom absent] obtain Vopen opened_records where
      opened_path: "ri_rc_b_record_path k ?Opened T (RIPPar (RIPPar ?F R) Yrecv) opened_records Vopen"
      and cores: "list_all2 (ri_rc_b_leaf_core (dom G)) (map ri_red_leaf post) (map ri_red_leaf opened_records)"
      and reclose: "ri_sc G T (RIPNew m K Vopen) V" and no_open: "\<not> ri_barb ?Opened T Vopen (t h)" by (elim exE conjE)
    have packet_wf: "ri_proc_wf ?Opened T (RIPPar ?F R)"
    proof -
      have rows_open: "\<forall>i\<in>set (h # hs). ?Opened (t i) = Some RINameKind \<and> ?Opened (c i) \<noteq> None" using rows ri_ctx_extends_at[OF ext] by (auto simp: dom_def)
      have fw: "ri_proc_wf ?Opened T ?F" by (rule ri_pack_outputs_wf[OF fj ft rows_open])
      have rw: "ri_proc_wf ?Opened T R" by (fact ri_lts_subject[OF out, unfolded ri_action_nctx.simps ri_action_vctx.simps])
      show ?thesis by (rule ri_colour_par_wf[OF fw rw])
    qed
    have initial_guard: "ri_sc ?Opened T (RIPPar (RIPPar ?F R) ?Guard) (RIPPar (RIPPar ?F R) Yrecv)" by (rule ri_sc_par_right, fact packet_wf, rule ri_sc.SCSym, fact receive)
    have tail_wf: "ri_proc_wf ?Opened T (ri_rc_b_name_tail opt m)" by (rule ri_rc_b_name_tail_wf[OF fj ft dm trig_open])
    note success_at = ri_rc_b_name_after_receive[where j=j, OF initial_guard rf inj dist zf gm_open tail_wf nf jf opened_path no_open]
    from success_at have assembled: "\<exists>Z. ri_nverdict ?Opened (ri_ncond_rename (id(x := m)) g) = RITrue \<and> ri_red_star k ?Opened T R Z \<and> ri_sc ?Opened T (RIPPar (?Packet m) Z) Vopen" by blast
    from assembled obtain Z where truth: "ri_nverdict ?Opened (ri_ncond_rename (id(x := m)) g) = RITrue" and body_post: "ri_red_star k ?Opened T R Z" and terminal: "ri_sc ?Opened T (RIPPar (?Packet m) Z) Vopen" by (elim exE conjE)
    have end_at: "ri_sc G T (RIPNew m K (RIPPar (?Packet m) Z)) V" by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact fg, fact ft, fact mf, fact terminal, fact reclose)
    show ?thesis by (rule exI[where x=Z], rule disjI2, rule conjI, fact mf, rule conjI, fact out, rule conjI, fact truth, rule conjI, fact body_post, fact end_at)
  qed
  from success obtain Z where result: "(G m = Some K \<and> ri_lts k G T Q (RIANOut a m) R \<and> ri_nverdict G (ri_ncond_rename (id(x := m)) g) = RITrue \<and> ri_red_star k G T R Z \<and> ri_sc G T (RIPPar (?Packet m) Z) V) \<or>
     (m \<notin> dom G \<and> ri_lts k G T Q (RIABOut a m K) R \<and> ri_nverdict (G(m := Some K)) (ri_ncond_rename (id(x := m)) g) = RITrue \<and> ri_red_star k (G(m := Some K)) T R Z \<and> ri_sc G T (RIPNew m K (RIPPar (?Packet m) Z)) V)" by (elim exE)
  show ?thesis by (rule exI[where x=Q], rule exI[where x=R], rule exI[where x=m], rule exI[where x=Z], rule exI[where x=pre], rule exI[where x=r], rule exI[where x=post], rule exI[where x=S], rule exI[where x=W], rule exI[where x=f], rule exI[where x=M], rule exI[where x=d], rule exI[where x=N], rule conjI, fact split_at, rule conjI, fact prefix_path, rule conjI, fact receive_edge, rule conjI, fact suffix, rule conjI, fact body_pre, rule conjI, fact selected, fact result)
qed

end
