theory RI_Active_Owner_Extraction
  imports RI_Bound_Output_Exposure_Converse
begin

text \<open>Open one selected active restriction, leaving every other
  constructor in place. The opening coordinate is absent from the
  entire path environment; an inactive continuation is never traversed.
  This is a presentation certificate, not a new LTS rule or a physical
  declaration ID attached to the alpha quotient.\<close>

inductive ri_owner_extract :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_name \<Rightarrow> 'd ri_kind \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  OEHere: "n \<notin> dom G \<Longrightarrow> ri_proc_wf (G(n := Some K)) T P \<Longrightarrow>
    ri_owner_extract G T n K (RIPNew n K P) P"
| OELeft: "ri_owner_extract G T n K P A \<Longrightarrow> ri_proc_wf G T Q \<Longrightarrow>
    ri_owner_extract G T n K (RIPPar P Q) (RIPPar A Q)"
| OERight: "ri_proc_wf G T P \<Longrightarrow> ri_owner_extract G T n K Q B \<Longrightarrow>
    ri_owner_extract G T n K (RIPPar P Q) (RIPPar P B)"
| OENew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> m \<notin> dom G \<Longrightarrow>
    ri_owner_extract (G(m := Some L)) T n K P A \<Longrightarrow>
    ri_owner_extract G T n K (RIPNew m L P) (RIPNew m L A)"

lemma ri_owner_extract_fresh:
  assumes at: "ri_owner_extract G T n K P A"
  shows "n \<notin> dom G"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  show ?case by (fact OEHere.hyps(1))
next
  case OELeft
  show ?case by (fact OELeft.IH)
next
  case OERight
  show ?case by (fact OERight.IH)
next
  case (OENew G T m L n K P A)
  show ?case
  proof
    assume hit_at: "n \<in> dom G"
    have hit_big: "n \<in> dom (G(m := Some L))"
      unfolding ri_scope_dom_update by (rule insertI2, fact hit_at)
    from OENew.IH hit_big show False by (rule notE)
  qed
qed

lemma ri_owner_close_wf:
  assumes nf: "n \<notin> dom G" and wf_at: "ri_proc_wf (G(n := Some K)) T P"
  shows "ri_proc_wf G T (RIPNew n K P)"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  have fg: "finite (dom G)" using fin_at[THEN conjunct1] unfolding ri_scope_dom_update by auto
  show ?thesis by (rule ri_proc_wf.WFNew, fact fg, fact fin_at[THEN conjunct2], fact nf, fact wf_at)
qed

lemma ri_owner_extract_source:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_proc_wf G T P"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  show ?case by (rule ri_owner_close_wf, fact OEHere.hyps(1), fact OEHere.hyps(2))
next
  case OELeft
  note fin_at = ri_proc_wf_finite[OF OELeft.hyps(2)]
  show ?case by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact OELeft.IH, fact OELeft.hyps(2))
next
  case OERight
  note fin_at = ri_proc_wf_finite[OF OERight.hyps(1)]
  show ?case by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact OERight.hyps(1), fact OERight.IH)
next
  case OENew
  show ?case by (rule ri_proc_wf.WFNew, fact OENew.hyps(1), fact OENew.hyps(2), fact OENew.hyps(3), fact OENew.IH)
qed

lemma ri_owner_weaken_one:
  fixes G :: "'d::fs ri_nctx"
  assumes wf_at: "ri_proc_wf G T P" and nf: "n \<notin> dom G"
  shows "ri_proc_wf (G(n := Some K)) T P"
proof -
  note fin_at = ri_proc_wf_finite[OF wf_at]
  show ?thesis by (rule ri_proc_wf_weaken, fact wf_at, rule ri_ctx_update_finite,
      fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], rule ri_ctx_fresh_extend,
      fact nf, simp add: ri_ctx_extends_def)
qed

lemma ri_owner_extract_target:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_proc_wf (G(n := Some K)) T A"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  show ?case by (fact OEHere.hyps(2))
next
  case (OELeft G T n K P A Q)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact OELeft.hyps(1))
  have q_at: "ri_proc_wf (G(n := Some K)) T Q"
    by (rule ri_owner_weaken_one, fact OELeft.hyps(2), fact nf)
  note fin_at = ri_proc_wf_finite[OF q_at]
  show ?case by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact OELeft.IH, fact q_at)
next
  case (OERight G T P n K Q B)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact OERight.hyps(2))
  have p_at: "ri_proc_wf (G(n := Some K)) T P"
    by (rule ri_owner_weaken_one, fact OERight.hyps(1), fact nf)
  note fin_at = ri_proc_wf_finite[OF p_at]
  show ?case by (rule ri_proc_wf.WFPar, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact p_at, fact OERight.IH)
next
  case (OENew G T m L n K P A)
  have fresh_big: "n \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact OENew.hyps(4))
  have mn: "m \<noteq> n" using fresh_big unfolding ri_scope_dom_update by auto
  have mf: "m \<notin> dom (G(n := Some K))" using OENew.hyps(3) mn unfolding ri_scope_dom_update by auto
  have env_at: "(G(m := Some L))(n := Some K) = (G(n := Some K))(m := Some L)"
    by (rule ri_sc_update_comm, fact mn)
  show ?case by (rule ri_proc_wf.WFNew, rule ri_ctx_update_finite, fact OENew.hyps(1),
      fact OENew.hyps(2), fact mf, fact OENew.IH[unfolded env_at])
qed

text \<open>Derived commutation and scope hoisting, retaining the literal
  opened term. No new SC generator is introduced.\<close>
lemma ri_owner_new_comm_wf:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and mf: "m \<notin> dom G" and nm: "n \<noteq> m"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and wf_at: "ri_proc_wf ((G(n := Some K))(m := Some L)) T P"
  shows "ri_sc G T (RIPNew n K (RIPNew m L P)) (RIPNew m L (RIPNew n K P))"
proof -
  have mf_big: "m \<notin> dom (G(n := Some K))" using mf nm unfolding ri_scope_dom_update by auto
  have nf_big: "n \<notin> dom (G(m := Some L))" using nf nm unfolding ri_scope_dom_update by auto
  have env_at: "(G(n := Some K))(m := Some L) = (G(m := Some L))(n := Some K)"
    by (rule ri_sc_update_comm, fact nm)
  have lhs: "ri_proc_wf G T (RIPNew n K (RIPNew m L P))"
    by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact nf, rule ri_proc_wf.WFNew,
        rule ri_ctx_update_finite, fact fg, fact ft, fact mf_big, fact wf_at)
  have rhs: "ri_proc_wf G T (RIPNew m L (RIPNew n K P))"
    by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact mf, rule ri_proc_wf.WFNew,
        rule ri_ctx_update_finite, fact fg, fact ft, fact nf_big, fact wf_at[unfolded env_at])
  show ?thesis by (rule ri_sc.SCNewComm, fact nf, fact mf, fact nm, fact lhs, fact rhs)
qed

lemma ri_owner_hoist_left:
  fixes G :: "'d::fs ri_nctx"
  assumes nf: "n \<notin> dom G" and wf_at: "ri_proc_wf (G(n := Some K)) T A"
    and q_at: "ri_proc_wf G T Q"
  shows "ri_sc G T (RIPPar (RIPNew n K A) Q) (RIPNew n K (RIPPar A Q))"
proof -
  note fin_at = ri_proc_wf_finite[OF q_at]
  have new_at: "ri_proc_wf G T (RIPNew n K A)"
    by (rule ri_proc_wf.WFNew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact nf, fact wf_at)
  have q_big: "ri_proc_wf (G(n := Some K)) T Q"
    by (rule ri_owner_weaken_one, fact q_at, fact nf)
  have unused_at: "n \<notin> ri_proc_names Q" using ri_proc_wf_names[OF q_at] nf by blast
  have first_at: "ri_sc G T (RIPPar (RIPNew n K A) Q) (RIPPar Q (RIPNew n K A))"
    by (rule ri_sc_par_comm_wf, fact new_at, fact q_at)
  have mid_at: "ri_sc G T (RIPPar Q (RIPNew n K A)) (RIPNew n K (RIPPar Q A))"
    by (rule ri_sc.SCSym, rule ri_sc_extrusion, fact nf, fact unused_at, fact q_big, fact wf_at)
  have end_at: "ri_sc G T (RIPNew n K (RIPPar Q A)) (RIPNew n K (RIPPar A Q))"
    by (rule ri_sc.SCNew, fact fin_at[THEN conjunct1], fact fin_at[THEN conjunct2], fact nf,
        rule ri_sc_par_comm_wf, fact q_big, fact wf_at)
  show ?thesis by (rule ri_sc.SCTrans, fact first_at, rule ri_sc.SCTrans, fact mid_at, fact end_at)
qed

lemma ri_owner_extract_reclose:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_sc G T P (RIPNew n K A)"
  using at
proof (induction rule: ri_owner_extract.induct)
  case OEHere
  show ?case by (rule ri_sc.SCRef, rule ri_owner_close_wf, fact OEHere.hyps(1), fact OEHere.hyps(2))
next
  case (OELeft G T n K P A Q)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact OELeft.hyps(1))
  have first_at: "ri_sc G T (RIPPar P Q) (RIPPar (RIPNew n K A) Q)"
    by (rule ri_sc_par_left, fact OELeft.IH, fact OELeft.hyps(2))
  have end_at: "ri_sc G T (RIPPar (RIPNew n K A) Q) (RIPNew n K (RIPPar A Q))"
    by (rule ri_owner_hoist_left, fact nf, rule ri_owner_extract_target, fact OELeft.hyps(1), fact OELeft.hyps(2))
  show ?case by (rule ri_sc.SCTrans, fact first_at, fact end_at)
next
  case (OERight G T P n K Q B)
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact OERight.hyps(2))
  have unused_at: "n \<notin> ri_proc_names P" using ri_proc_wf_names[OF OERight.hyps(1)] nf by blast
  have first_at: "ri_sc G T (RIPPar P Q) (RIPPar P (RIPNew n K B))"
    by (rule ri_sc_par_right, fact OERight.hyps(1), fact OERight.IH)
  have end_at: "ri_sc G T (RIPPar P (RIPNew n K B)) (RIPNew n K (RIPPar P B))"
    by (rule ri_sc.SCSym, rule ri_sc_extrusion, fact nf, fact unused_at,
        rule ri_owner_weaken_one, fact OERight.hyps(1), fact nf,
        rule ri_owner_extract_target, fact OERight.hyps(2))
  show ?case by (rule ri_sc.SCTrans, fact first_at, fact end_at)
next
  case (OENew G T m L n K P A)
  have fresh_big: "n \<notin> dom (G(m := Some L))" by (rule ri_owner_extract_fresh, fact OENew.hyps(4))
  have nf: "n \<notin> dom G" and mn: "m \<noteq> n" using fresh_big unfolding ri_scope_dom_update by auto+
  have first_at: "ri_sc G T (RIPNew m L P) (RIPNew m L (RIPNew n K A))"
    by (rule ri_sc.SCNew, fact OENew.hyps(1), fact OENew.hyps(2), fact OENew.hyps(3), fact OENew.IH)
  have end_at: "ri_sc G T (RIPNew m L (RIPNew n K A)) (RIPNew n K (RIPNew m L A))"
    by (rule ri_owner_new_comm_wf, fact OENew.hyps(3), fact nf, fact mn,
        fact OENew.hyps(1), fact OENew.hyps(2), rule ri_owner_extract_target, fact OENew.hyps(4))
  show ?case by (rule ri_sc.SCTrans, fact first_at, fact end_at)
qed

lemma ri_owner_extract_names:
  assumes at: "ri_owner_extract G T n K P A"
  shows "ri_proc_names P = ri_proc_names A - {n}"
proof -
  have sc_at: "ri_sc G T P (RIPNew n K A)" by (rule ri_owner_extract_reclose, fact at)
  show ?thesis by (fact ri_sc_names[OF sc_at, unfolded ri_names_new])
qed

text \<open>The literal opened body can be used in an actual Open. This
  implication does not choose a different output or assert that an
  arbitrary outer BOut selects the extracted owner.\<close>
lemma ri_owner_extract_bout:
  fixes G :: "'d::fs ri_nctx"
  assumes at: "ri_owner_extract G T n K P A"
    and chan_at: "G a = Some RINameKind"
    and child_at: "ri_lts k (G(n := Some K)) T A (RIANOut a n) Q"
  shows "ri_lts k G T P (RIABOut a n K) Q"
proof -
  have nf: "n \<notin> dom G" by (rule ri_owner_extract_fresh, fact at)
  have subj: "a \<in> dom G" by (rule domI, fact chan_at)
  have an: "a \<noteq> n" using subj nf by auto
  have tgt_at: "ri_proc_wf (G(n := Some K)) T Q"
    by (fact ri_lts_subject[OF child_at, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have src_at: "ri_proc_wf G T (RIPNew n K A)"
    by (rule ri_owner_close_wf, fact nf, rule ri_owner_extract_target, fact at)
  have form_at: "ri_lts_ok G T (RIPNew n K A) (RIABOut a n K) Q"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact src_at, rule conjI, rule conjI, fact chan_at, fact nf, fact tgt_at)
  have middle_at: "ri_lts k G T (RIPNew n K A) (RIABOut a n K) Q"
    by (rule ri_lts.LOpen, fact nf, fact an, fact child_at, fact form_at)
  show ?thesis by (rule ri_lts_source_sc, rule ri_owner_extract_reclose, fact at, fact middle_at)
qed

end
