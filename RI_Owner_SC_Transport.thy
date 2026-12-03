theory RI_Owner_SC_Transport
  imports RI_Owner_SC_Scope_Transport
begin

text \<open>Parallel association preserves each of the three possible
  selected branches. Every lower edge uses the original typed monoid law.\<close>
lemma ri_owner_transfer_par_assoc:
  assumes pw: "ri_proc_wf G T P" and qw: "ri_proc_wf G T Q" and rw: "ri_proc_wf G T R"
  shows "ri_owner_transfer G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) A"
    and live_at: "n \<in> ri_proc_names A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  note fin_at = ri_proc_wf_finite[OF pw]
  have pw_big: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_owner_weaken_one, fact pw, fact nf)
  have qw_big: "ri_proc_wf (G(n := Some K)) T Q" by (rule ri_owner_weaken_one, fact qw, fact nf)
  have rw_big: "ri_proc_wf (G(n := Some K)) T R" by (rule ri_owner_weaken_one, fact rw, fact nf)
  have pwqw: "ri_proc_wf G T (RIPPar P Q)" by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact pw, fact qw)
  have qwrw: "ri_proc_wf G T (RIPPar Q R)" by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact qw, fact rw)
  from ri_owner_extract_par_inv[OF ext_at]
  show "\<exists>B. ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume left_at: "\<exists>D. A = RIPPar D R \<and> ri_owner_extract G T n K (RIPPar P Q) D"
    from left_at obtain D where eq_at: "A = RIPPar D R" and ext_d: "ri_owner_extract G T n K (RIPPar P Q) D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ext_d] show ?thesis
    proof (rule disjE)
      assume p_at: "\<exists>E. D = RIPPar E Q \<and> ri_owner_extract G T n K P E"
      from p_at obtain E where eq_d: "D = RIPPar E Q" and ext_e: "ri_owner_extract G T n K P E" by (elim exE conjE)
      have out_at: "ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) (RIPPar E (RIPPar Q R))"
        by (rule ri_owner_extract.OELeft, fact ext_e, fact qwrw)
      have lower: "ri_sc (G(n := Some K)) T A (RIPPar E (RIPPar Q R))"
        unfolding eq_at eq_d by (rule ri_sc_par_assoc_wf, rule ri_owner_extract_target, fact ext_e, fact qw_big, fact rw_big)
      show ?thesis by (rule exI[where x="RIPPar E (RIPPar Q R)"], rule conjI, fact out_at, fact lower)
    next
      assume q_at: "\<exists>E. D = RIPPar P E \<and> ri_owner_extract G T n K Q E"
      from q_at obtain E where eq_d: "D = RIPPar P E" and ext_e: "ri_owner_extract G T n K Q E" by (elim exE conjE)
      have out_at: "ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) (RIPPar P (RIPPar E R))"
        by (rule ri_owner_extract.OERight, fact pw, rule ri_owner_extract.OELeft, fact ext_e, fact rw)
      have lower: "ri_sc (G(n := Some K)) T A (RIPPar P (RIPPar E R))"
        unfolding eq_at eq_d by (rule ri_sc_par_assoc_wf, fact pw_big, rule ri_owner_extract_target, fact ext_e, fact rw_big)
      show ?thesis by (rule exI[where x="RIPPar P (RIPPar E R)"], rule conjI, fact out_at, fact lower)
    qed
  next
    assume right_at: "\<exists>E. A = RIPPar (RIPPar P Q) E \<and> ri_owner_extract G T n K R E"
    from right_at obtain E where eq_at: "A = RIPPar (RIPPar P Q) E" and ext_e: "ri_owner_extract G T n K R E" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) (RIPPar P (RIPPar Q E))"
      by (rule ri_owner_extract.OERight, fact pw, rule ri_owner_extract.OERight, fact qw, fact ext_e)
    have lower: "ri_sc (G(n := Some K)) T A (RIPPar P (RIPPar Q E))"
      unfolding eq_at by (rule ri_sc_par_assoc_wf, fact pw_big, fact qw_big, rule ri_owner_extract_target, fact ext_e)
    show ?thesis by (rule exI[where x="RIPPar P (RIPPar Q E)"], rule conjI, fact out_at, fact lower)
  qed
qed

lemma ri_owner_transfer_par_assoc_reverse:
  assumes pw: "ri_proc_wf G T P" and qw: "ri_proc_wf G T Q" and rw: "ri_proc_wf G T R"
  shows "ri_owner_transfer G T (RIPPar P (RIPPar Q R)) (RIPPar (RIPPar P Q) R)"
proof (rule ri_owner_transferI)
  fix n K A assume ext_at: "ri_owner_extract G T n K (RIPPar P (RIPPar Q R)) A"
    and live_at: "n \<in> ri_proc_names A"
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact ext_at)
  note fin_at = ri_proc_wf_finite[OF pw]
  have pw_big: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_owner_weaken_one, fact pw, fact nf)
  have qw_big: "ri_proc_wf (G(n := Some K)) T Q" by (rule ri_owner_weaken_one, fact qw, fact nf)
  have rw_big: "ri_proc_wf (G(n := Some K)) T R" by (rule ri_owner_weaken_one, fact rw, fact nf)
  have pwqw: "ri_proc_wf G T (RIPPar P Q)" by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact pw, fact qw)
  have qwrw: "ri_proc_wf G T (RIPPar Q R)" by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact qw, fact rw)
  from ri_owner_extract_par_inv[OF ext_at]
  show "\<exists>B. ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) B \<and> ri_sc (G(n := Some K)) T A B"
  proof (rule disjE)
    assume left_at: "\<exists>E. A = RIPPar E (RIPPar Q R) \<and> ri_owner_extract G T n K P E"
    from left_at obtain E where eq_at: "A = RIPPar E (RIPPar Q R)" and ext_e: "ri_owner_extract G T n K P E" by (elim exE conjE)
    have out_at: "ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar E Q) R)"
      by (rule ri_owner_extract.OELeft, rule ri_owner_extract.OELeft, fact ext_e, fact qw, fact rw)
    have lower: "ri_sc (G(n := Some K)) T A (RIPPar (RIPPar E Q) R)"
      unfolding eq_at by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, rule ri_owner_extract_target, fact ext_e, fact qw_big, fact rw_big)
    show ?thesis by (rule exI[where x="RIPPar (RIPPar E Q) R"], rule conjI, fact out_at, fact lower)
  next
    assume right_at: "\<exists>D. A = RIPPar P D \<and> ri_owner_extract G T n K (RIPPar Q R) D"
    from right_at obtain D where eq_at: "A = RIPPar P D" and ext_d: "ri_owner_extract G T n K (RIPPar Q R) D" by (elim exE conjE)
    from ri_owner_extract_par_inv[OF ext_d] show ?thesis
    proof (rule disjE)
      assume q_at: "\<exists>E. D = RIPPar E R \<and> ri_owner_extract G T n K Q E"
      from q_at obtain E where eq_d: "D = RIPPar E R" and ext_e: "ri_owner_extract G T n K Q E" by (elim exE conjE)
      have out_at: "ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar P E) R)"
        by (rule ri_owner_extract.OELeft, rule ri_owner_extract.OERight, fact pw, fact ext_e, fact rw)
      have lower: "ri_sc (G(n := Some K)) T A (RIPPar (RIPPar P E) R)"
        unfolding eq_at eq_d by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact pw_big, rule ri_owner_extract_target, fact ext_e, fact rw_big)
      show ?thesis by (rule exI[where x="RIPPar (RIPPar P E) R"], rule conjI, fact out_at, fact lower)
    next
      assume r_at: "\<exists>E. D = RIPPar Q E \<and> ri_owner_extract G T n K R E"
      from r_at obtain E where eq_d: "D = RIPPar Q E" and ext_e: "ri_owner_extract G T n K R E" by (elim exE conjE)
      have out_at: "ri_owner_extract G T n K (RIPPar (RIPPar P Q) R) (RIPPar (RIPPar P Q) E)"
        by (rule ri_owner_extract.OERight, fact pwqw, fact ext_e)
      have lower: "ri_sc (G(n := Some K)) T A (RIPPar (RIPPar P Q) E)"
        unfolding eq_at eq_d by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact pw_big, fact qw_big, rule ri_owner_extract_target, fact ext_e)
      show ?thesis by (rule exI[where x="RIPPar (RIPPar P Q) E"], rule conjI, fact out_at, fact lower)
    qed
  qed
qed

text \<open>Original SC induction, proving both directions together.
  Symmetry exchanges the two results; transitivity composes the actual
  intermediate live extraction and retains its lower SC. No route
  totality or general restriction inversion is assumed.\<close>
lemma ri_sc_live_owner_transport:
  assumes sc_at: "ri_sc G T P Q"
  shows "ri_owner_transfer G T P Q \<and> ri_owner_transfer G T Q P"
  using sc_at
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule conjI, rule ri_owner_transfer_refl, rule ri_owner_transfer_refl)
next
  case SCSym
  show ?case by (rule conjI, fact SCSym.IH[THEN conjunct2], fact SCSym.IH[THEN conjunct1])
next
  case SCTrans
  show ?case by (rule conjI, rule ri_owner_transfer_trans, fact SCTrans.IH(1)[THEN conjunct1],
      fact SCTrans.IH(2)[THEN conjunct1], rule ri_owner_transfer_trans,
      fact SCTrans.IH(2)[THEN conjunct2], fact SCTrans.IH(1)[THEN conjunct2])
next
  case SCParUnit
  show ?case by (rule conjI, rule ri_owner_transfer_par_unit, rule ri_owner_transfer_par_unit_reverse)
next
  case SCParComm
  note parts_at = ri_completion_wf_par_components[OF SCParComm.hyps(1)]
  show ?case by (rule conjI, rule ri_owner_transfer_par_comm, fact parts_at[THEN conjunct1], fact parts_at[THEN conjunct2],
      rule ri_owner_transfer_par_comm, fact parts_at[THEN conjunct2], fact parts_at[THEN conjunct1])
next
  case SCParAssoc
  note parts_at = ri_completion_wf_par_components[OF SCParAssoc.hyps(1)]
  note left_at = ri_completion_wf_par_components[OF parts_at[THEN conjunct1]]
  show ?case by (rule conjI, rule ri_owner_transfer_par_assoc, fact left_at[THEN conjunct1], fact left_at[THEN conjunct2],
      fact parts_at[THEN conjunct2], rule ri_owner_transfer_par_assoc_reverse,
      fact left_at[THEN conjunct1], fact left_at[THEN conjunct2], fact parts_at[THEN conjunct2])
next
  case SCNewUnit
  note fin_at = ri_proc_wf_finite[OF SCNewUnit.hyps(3)]
  show ?case by (rule conjI, rule ri_owner_transfer_new_unit, fact SCNewUnit.hyps(1), fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2],
      rule ri_owner_transfer_zero)
next
  case (SCNewComm a G b T K L P)
  note fin_at = ri_proc_wf_finite[OF SCNewComm.hyps(4)]
  have bf_big: "b \<notin> dom (G(a := Some K))" using SCNewComm.hyps(2,3) unfolding ri_scope_dom_update by auto
  have af_big: "a \<notin> dom (G(b := Some L))" using SCNewComm.hyps(1,3) unfolding ri_scope_dom_update by auto
  have w1: "ri_proc_wf ((G(a := Some K))(b := Some L)) T P"
    by (rule ri_boundary_wf_new_body, rule ri_boundary_wf_new_body, fact SCNewComm.hyps(4), fact SCNewComm.hyps(1), fact bf_big)
  have w2: "ri_proc_wf ((G(b := Some L))(a := Some K)) T P"
    by (rule ri_boundary_wf_new_body, rule ri_boundary_wf_new_body, fact SCNewComm.hyps(5), fact SCNewComm.hyps(2), fact af_big)
  have ba: "b \<noteq> a" using SCNewComm.hyps(3) by simp
  show ?case by (rule conjI, rule ri_owner_transfer_new_comm, fact SCNewComm.hyps(1), fact SCNewComm.hyps(2),
      fact SCNewComm.hyps(3), fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact w1,
      rule ri_owner_transfer_new_comm, fact SCNewComm.hyps(2), fact SCNewComm.hyps(1), fact ba,
      fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact w2)
next
  case SCExtr
  note parts_at = ri_completion_wf_par_components[OF SCExtr.hyps(4)]
  show ?case by (rule conjI, rule ri_owner_transfer_extr, fact SCExtr.hyps(1), fact parts_at[THEN conjunct1],
      rule ri_boundary_wf_new_body, fact parts_at[THEN conjunct2], fact SCExtr.hyps(1),
      rule ri_owner_transfer_extr_reverse, fact SCExtr.hyps(1), fact parts_at[THEN conjunct1],
      rule ri_boundary_wf_new_body, fact parts_at[THEN conjunct2], fact SCExtr.hyps(1))
next
  case SCAlgOut
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vout_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vout_impossible, assumption)
next
  case SCAlgNGuard
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_ng_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_ng_impossible, assumption)
next
  case SCAlgVGuard
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vg_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vg_impossible, assumption)
next
  case SCPar
  show ?case by (rule conjI, rule ri_owner_transfer_par, fact SCPar.hyps(1), fact SCPar.hyps(2),
      fact SCPar.IH(1)[THEN conjunct1], fact SCPar.IH(2)[THEN conjunct1],
      rule ri_owner_transfer_par, rule ri_sc.SCSym, fact SCPar.hyps(1), rule ri_sc.SCSym, fact SCPar.hyps(2),
      fact SCPar.IH(1)[THEN conjunct2], fact SCPar.IH(2)[THEN conjunct2])
next
  case SCRep
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_rep_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_rep_impossible, assumption)
next
  case SCNew
  show ?case by (rule conjI, rule ri_owner_transfer_new, fact SCNew.hyps(3), fact SCNew.hyps(1),
      fact SCNew.hyps(2), fact SCNew.hyps(4), fact SCNew.IH[THEN conjunct1],
      rule ri_owner_transfer_new, fact SCNew.hyps(3), fact SCNew.hyps(1), fact SCNew.hyps(2),
      rule ri_sc.SCSym, fact SCNew.hyps(4), fact SCNew.IH[THEN conjunct2])
next
  case SCNIn
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_nin_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_nin_impossible, assumption)
next
  case SCVIn
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vin_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vin_impossible, assumption)
next
  case SCNGuard
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_ng_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_ng_impossible, assumption)
next
  case SCVGuard
  show ?case by (rule conjI, rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vg_impossible, assumption,
      rule ri_owner_transfer_empty, rule notE, rule ri_owner_extract_vg_impossible, assumption)
qed

lemma ri_owner_extract_sc_transport:
  assumes sc_at: "ri_sc G T P Q" and ext_at: "ri_owner_extract G T n K P A" and live_at: "n \<in> ri_proc_names A"
  shows "\<exists>B. ri_owner_extract G T n K Q B \<and> ri_sc (G(n := Some K)) T A B"
  by (rule ri_owner_transfer_at, rule ri_sc_live_owner_transport[THEN conjunct1], fact sc_at, fact ext_at, fact live_at)

end
