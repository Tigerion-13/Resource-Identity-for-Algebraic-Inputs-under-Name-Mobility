theory RI_Name_Receive_Exact
  imports RI_Name_Head_Residual
begin

lemma ri_nin_port_position:
  assumes h: "ri_nin_port P i K a"
  shows "i \<in> ri_all_positions P"
  using h
proof (induction rule: ri_nin_port.induct)
  case RPIn show ?case by simp
next
  case RPLeft
  show ?case unfolding ri_all_positions_par ri_path_prefix_def append_Cons append_Nil
    by (rule UnI1, rule imageI, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_all_positions_par ri_path_prefix_def append_Cons append_Nil
    by (rule UnI2, rule imageI, fact RPRight.IH)
next
  case RPNew
  show ?case unfolding ri_all_positions_new ri_path_prefix_def append_Cons append_Nil
    by (rule imageI, fact RPNew.IH)
qed

lemma ri_lts_nin_port_aux:
  assumes edge: "ri_lts k G T P l Q" and eq: "l = RIANIn a n K"
  shows "\<exists>i. ri_nin_port P i K a"
  using edge eq
proof (induction arbitrary: a n K rule: ri_lts.induct)
  case LNIn show ?case using LNIn.prems by simp
next
  case LVIn show ?case using LVIn.prems by simp
next
  case LVOut show ?case using LVOut.prems by simp
next
  case LNOut show ?case using LNOut.prems by simp
next
  case LPar
  from LPar.IH[OF LPar.prems] show ?case by (elim exE) (rule exI, rule ri_nin_port.RPLeft, assumption)
next
  case (LRes G0 T0 r0 k0 L0 P0 l0 P1)
  have ne: "a \<noteq> r0" using LRes.hyps(5)[unfolded LRes.prems ri_action_names.simps] by auto
  from LRes.IH[OF LRes.prems] obtain i where port: "ri_nin_port P0 i K a" by (elim exE)
  show ?case by (rule exI[where x="RIBBody # i"], rule ri_nin_port.RPNew, fact port, fact ne)
next
  case LOpen show ?case using LOpen.prems by simp
next
  case (LCong G0 T0 P0 P1 k0 l0 P2 Q0)
  from LCong.IH[OF LCong.prems] obtain j where port: "ri_nin_port P1 j K a" by (elim exE)
  from ri_sc_route_exists[OF LCong.hyps(1)] obtain c M where rr: "ri_sc_route G0 T0 P0 P1 c M" by (elim exE)
  from ri_all_sc_route_lift[OF rr] obtain N where all_at: "ri_all_sc_route G0 T0 P0 P1 c N" by (elim exE)
  note parts = ri_route_bij_parts[OF ri_all_sc_route_bij[OF all_at]]
  have jm: "j \<in> ri_all_positions P1" by (rule ri_nin_port_position, fact port)
  have ran: "j \<in> Range N" by (fact jm[folded parts(2)])
  from ran obtain i where pair: "(i,j) \<in> N" by (elim RangeE)
  have left_at: "ri_nin_port P0 i K a" by (rule ri_sc_nin_port[OF all_at pair, THEN iffD2], fact port)
  show ?case by (rule exI[where x=i], fact left_at)
next
  case LTau show ?case using LTau.prems by simp
next
  case LVFill show ?case using LVFill.prems by simp
qed

theorem ri_isolated_nin_label_exact:
  assumes edge: "ri_lts k G T (RIPNIn a b K P) (RIANIn u n D) Q"
  shows "u = a \<and> D = K"
proof -
  from ri_lts_nin_port_aux[OF edge refl] obtain i where port: "ri_nin_port (RIPNIn a b K P) i D u" by (elim exE)
  show ?thesis using port by simp
qed

text \<open>The actual graph is transported to the actual action binder.
Its result is unchanged, because both binders are outside the receiver's
outer context. This compares two noninjective graphs, not a permutation
approximation of name substitution.\<close>
lemma ri_name_receive_refresh_exact:
  fixes G :: "'d::fs ri_nctx"
  assumes graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X P A"
    and bf: "b \<notin> dom G" and nf: "n \<notin> dom G" and dec: "G m = Some K"
  shows "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X
    ((atom b \<rightleftharpoons> atom n) \<bullet> P) A"
proof -
  let ?p = "(atom b \<rightleftharpoons> atom n)"
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  note fin = ri_proc_wf_finite[OF aw]
  note outer = ri_name_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] bf nf]
  have pn: "?p \<bullet> b = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have mem: "m \<in> dom G" by (rule domI, fact dec)
  have mb: "m \<noteq> b" and mn: "m \<noteq> n" using mem bf nf by auto+
  have pm: "?p \<bullet> m = m" by (rule ri_public_name_swap_fixed, fact mb, fact mn)
  have pa: "?p \<bullet> A = A" by (rule ri_name_swap_proc_fixed, fact aw, fact bf, fact nf)
  have moved: "ri_proc_subst ((?p \<bullet> G)(?p \<bullet> b := Some K)) (?p \<bullet> T)
    (?p \<bullet> G) (?p \<bullet> T) (id(?p \<bullet> b := ?p \<bullet> m)) RI_X (?p \<bullet> P) (?p \<bullet> A)"
    by (rule ri_name_receive_perm, fact graph)
  show ?thesis by (fact moved[unfolded outer pn pm pa])
qed

theorem ri_isolated_nin_receive_exact:
  fixes G :: "'d::fs ri_nctx"
  assumes edge: "ri_lts k G T (RIPNIn a b K P) (RIANIn a n K) X"
    and bf: "b \<notin> dom G" and dec: "G m = Some K"
    and intended: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X P A"
    and actual: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y"
  shows "ri_sc G T Y A"
proof -
  have pw: "ri_proc_wf (G(b := Some K)) T P" by (rule ri_proc_subst_source, fact intended)
  have nf: "n \<notin> dom G" by (fact ri_lts_label[OF edge, unfolded ri_action_wf.simps, THEN conjunct2])
  have aligned: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X
      ((atom b \<rightleftharpoons> atom n) \<bullet> P) A"
    by (rule ri_name_receive_refresh_exact, fact intended, fact bf, fact nf, fact dec)
  have sc: "ri_sc (G(n := Some K)) T X ((atom b \<rightleftharpoons> atom n) \<bullet> P)"
    by (rule ri_isolated_nin_residual, fact edge, fact bf, fact pw)
  show ?thesis by (rule ri_sc_subst, fact sc, fact actual, fact aligned)
qed

end
