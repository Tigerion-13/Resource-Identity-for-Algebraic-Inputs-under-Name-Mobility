theory RI_RC_B_Normal_Owner
  imports RI_RC_B_Record_Transport
begin

text \<open>Open the requested extracted owner in a normalized actual
  primitive presentation. The opening coordinate is chosen outside the
  whole hole interface and the primitive input binder. The root case
  moves the actual certificate; the sibling cases weaken that same
  certificate. No premise requires the owner to remain live afterwards.\<close>
theorem ri_rc_b_normal_owner:
  fixes G :: "'d::fs ri_nctx"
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

end
