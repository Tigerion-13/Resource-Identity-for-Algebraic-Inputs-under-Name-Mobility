theory RI_SC_Transport
  imports RI_Structural_Congruence
begin

text \<open>SC preserves free names, not necessarily free value variables.
The all-future name-guard equality includes equality of name sets.\<close>
lemma ri_names_zero: "ri_proc_names (RIPZero :: 'd::fs ri_proc) = {}"
  by (simp add: ri_proc_names_def ri_proc_supp_zero)
lemma ri_names_par: "ri_proc_names (RIPPar P Q) = ri_proc_names P \<union> ri_proc_names Q"
  by (auto simp: ri_proc_names_def ri_proc_supp_par)
lemma ri_names_rep: "ri_proc_names (RIPRep P) = ri_proc_names P"
  by (simp add: ri_proc_names_def ri_proc_supp_rep)
lemma ri_names_new: "ri_proc_names (RIPNew a K P) = ri_proc_names P - {a}"
  by (auto simp: ri_proc_names_def ri_proc_supp_new)
lemma ri_names_nin: "ri_proc_names (RIPNIn a n K P) = {a} \<union> (ri_proc_names P - {n})"
  by (auto simp: ri_proc_names_def ri_proc_supp_nin)
lemma ri_names_nout: "ri_proc_names (RIPNOut a n :: 'd::fs ri_proc) = {a,n}"
  by (auto simp: ri_proc_names_def ri_proc_supp_nout)
lemma ri_names_vin: "ri_proc_names (RIPVIn e x P) = (atom -` supp e) \<union> ri_proc_names P"
  by (auto simp: ri_proc_names_def ri_proc_supp_vin)
lemma ri_names_vout: "ri_proc_names (RIPVOut a v :: 'd::fs ri_proc) = {a}"
  by (auto simp: ri_proc_names_def ri_proc_supp_vout)
lemma ri_names_ng: "ri_proc_names (RIPNGuard c P) = ri_ncond_names c \<union> ri_proc_names P"
  by (auto simp: ri_proc_names_def ri_proc_supp_ng)
lemma ri_names_vg: "ri_proc_names (RIPVGuard c P) = ri_proc_names P"
  by (auto simp: ri_proc_names_def ri_proc_supp_vg)
lemmas ri_names_simps = ri_names_zero ri_names_par ri_names_rep ri_names_new ri_names_nin
  ri_names_nout ri_names_vin ri_names_vout ri_names_ng ri_names_vg

lemma ri_sc_names:
  assumes sc: "ri_sc G T P Q"
  shows "ri_proc_names P = ri_proc_names Q"
  using sc
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule refl)
next
  case SCSym
  show ?case by (rule sym[OF SCSym.IH])
next
  case SCTrans
  show ?case by (rule trans[OF SCTrans.IH])
next
  case SCParUnit
  show ?case by (simp add: ri_names_simps)
next
  case SCParComm
  show ?case unfolding ri_names_simps by auto
next
  case SCParAssoc
  show ?case unfolding ri_names_simps by auto
next
  case SCNewUnit
  show ?case by (simp add: ri_names_simps)
next
  case SCNewComm
  show ?case unfolding ri_names_simps by auto
next
  case SCExtr
  show ?case unfolding ri_names_simps using SCExtr.hyps(2) by auto
next
  case SCAlgOut
  show ?case by (simp add: ri_names_simps)
next
  case SCAlgNGuard
  show ?case unfolding ri_names_simps using SCAlgNGuard.hyps(1) unfolding ri_ncond_eq_def by auto
next
  case SCAlgVGuard
  show ?case by (simp add: ri_names_simps)
next
  case SCPar
  show ?case by (simp only: ri_names_simps SCPar.IH)
next
  case SCRep
  show ?case by (simp only: ri_names_simps SCRep.IH)
next
  case SCNew
  show ?case by (simp only: ri_names_simps SCNew.IH)
next
  case SCNIn
  show ?case by (simp only: ri_names_simps SCNIn.IH)
next
  case SCVIn
  show ?case by (simp only: ri_names_simps SCVIn.IH)
next
  case SCNGuard
  show ?case by (simp only: ri_names_simps SCNGuard.IH)
next
  case SCVGuard
  show ?case by (simp only: ri_names_simps SCVGuard.IH)
qed

lemma ri_sc_name_fresh_perm:
  assumes fr: "a \<notin> ri_proc_names P"
  shows "p \<bullet> a \<notin> ri_proc_names (p \<bullet> P)"
proof -
  have f: "atom a \<sharp> P" by (rule ri_proc_name_fresh[THEN iffD2, OF fr])
  have f': "(p \<bullet> atom a) \<sharp> (p \<bullet> P)"
    by (rule fresh_permute_iff[THEN iffD2], rule f)
  show ?thesis by (rule ri_proc_name_fresh[THEN iffD1], rule f'[unfolded atom_eqvt])
qed

lemma ri_sc_perm_forward:
  assumes sc: "ri_sc G T P Q"
  shows "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  using sc
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule ri_sc.SCRef, rule ri_proc_wf_perm_forward, rule SCRef.hyps)
next
  case SCSym
  show ?case by (rule ri_sc.SCSym, rule SCSym.IH)
next
  case SCTrans
  show ?case by (rule ri_sc.SCTrans, rule SCTrans.IH(1), rule SCTrans.IH(2))
next
  case SCParUnit
  note lhs = ri_proc_wf_perm_forward[OF SCParUnit.hyps(1), unfolded ri_proc.perm_simps permute_pure]
  note rhs = ri_proc_wf_perm_forward[OF SCParUnit.hyps(2), unfolded ri_proc.perm_simps permute_pure]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCParUnit,
        rule lhs,
        rule rhs)
next
  case SCParComm
  note lhs = ri_proc_wf_perm_forward[OF SCParComm.hyps(1), unfolded ri_proc.perm_simps permute_pure]
  note rhs = ri_proc_wf_perm_forward[OF SCParComm.hyps(2), unfolded ri_proc.perm_simps permute_pure]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCParComm,
        rule lhs,
        rule rhs)
next
  case SCParAssoc
  note lhs = ri_proc_wf_perm_forward[OF SCParAssoc.hyps(1), unfolded ri_proc.perm_simps permute_pure]
  note rhs = ri_proc_wf_perm_forward[OF SCParAssoc.hyps(2), unfolded ri_proc.perm_simps permute_pure]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCParAssoc,
        rule lhs,
        rule rhs)
next
  case SCNewUnit
  note lhs = ri_proc_wf_perm_forward[OF SCNewUnit.hyps(2), unfolded ri_proc.perm_simps permute_pure]
  note rhs = ri_proc_wf_perm_forward[OF SCNewUnit.hyps(3), unfolded ri_proc.perm_simps permute_pure]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCNewUnit,
        rule ri_ctx_absent_perm,
        rule SCNewUnit.hyps(1),
        rule lhs,
        rule rhs)
next
  case SCNewComm
  note lhs = ri_proc_wf_perm_forward[OF SCNewComm.hyps(4), unfolded ri_proc.perm_simps permute_pure]
  note rhs = ri_proc_wf_perm_forward[OF SCNewComm.hyps(5), unfolded ri_proc.perm_simps permute_pure]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCNewComm,
        rule ri_ctx_absent_perm,
        rule SCNewComm.hyps(1),
        rule ri_ctx_absent_perm,
        rule SCNewComm.hyps(2),
        simp add: SCNewComm.hyps(3),
        rule lhs,
        rule rhs)
next
  case SCExtr
  note lhs = ri_proc_wf_perm_forward[OF SCExtr.hyps(3), unfolded ri_proc.perm_simps permute_pure]
  note rhs = ri_proc_wf_perm_forward[OF SCExtr.hyps(4), unfolded ri_proc.perm_simps permute_pure]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCExtr,
        rule ri_ctx_absent_perm,
        rule SCExtr.hyps(1),
        rule ri_sc_name_fresh_perm,
        rule SCExtr.hyps(2),
        rule lhs,
        rule rhs)
next
  case SCAlgOut
  note fin = ri_proc_wf_finite[OF SCAlgOut.hyps(3)]
  note lhs = ri_proc_wf_perm_forward[OF SCAlgOut.hyps(3), unfolded ri_proc.perm_simps permute_pure]
  note rhs = ri_proc_wf_perm_forward[OF SCAlgOut.hyps(4), unfolded ri_proc.perm_simps permute_pure]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCAlgOut,
        rule ri_ctx_decl_perm,
        rule SCAlgOut.hyps(1),
        rule ri_value_eq_perm_forward,
        rule fin[THEN conjunct2],
        rule SCAlgOut.hyps(2),
        rule lhs,
        rule rhs)
next
  case SCAlgNGuard
  note fin = ri_proc_wf_finite[OF SCAlgNGuard.hyps(2)]
  note lhs = ri_proc_wf_perm_forward[OF SCAlgNGuard.hyps(2), unfolded ri_proc.perm_simps permute_pure]
  note rhs = ri_proc_wf_perm_forward[OF SCAlgNGuard.hyps(3), unfolded ri_proc.perm_simps permute_pure]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCAlgNGuard,
        rule ri_ncond_eq_perm_forward,
        rule fin[THEN conjunct1],
        rule SCAlgNGuard.hyps(1),
        rule lhs,
        rule rhs)
next
  case SCAlgVGuard
  note fin = ri_proc_wf_finite[OF SCAlgVGuard.hyps(2)]
  note lhs = ri_proc_wf_perm_forward[OF SCAlgVGuard.hyps(2), unfolded ri_proc.perm_simps permute_pure]
  note rhs = ri_proc_wf_perm_forward[OF SCAlgVGuard.hyps(3), unfolded ri_proc.perm_simps permute_pure]
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCAlgVGuard,
        rule ri_vcond_eq_perm_forward,
        rule fin[THEN conjunct2],
        rule SCAlgVGuard.hyps(1),
        rule lhs,
        rule rhs)
next
  case SCPar
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCPar,
        rule SCPar.IH(1),
        rule SCPar.IH(2))
next
  case SCRep
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCRep,
        rule SCRep.IH)
next
  case SCNew
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCNew,
        rule ri_ctx_perm_finite,
        rule SCNew.hyps(1),
        rule ri_ctx_perm_finite,
        rule SCNew.hyps(2),
        rule ri_ctx_absent_perm,
        rule SCNew.hyps(3),
        rule SCNew.IH[unfolded ri_ctx_update_perm])
next
  case SCNIn
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCNIn,
        rule ri_ctx_perm_finite,
        rule SCNIn.hyps(1),
        rule ri_ctx_perm_finite,
        rule SCNIn.hyps(2),
        rule ri_ctx_decl_perm,
        rule SCNIn.hyps(3),
        rule ri_ctx_absent_perm,
        rule SCNIn.hyps(4),
        rule SCNIn.IH[unfolded ri_ctx_update_perm])
next
  case SCVIn
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCVIn,
        rule ri_ctx_perm_finite,
        rule SCVIn.hyps(1),
        rule ri_ctx_perm_finite,
        rule SCVIn.hyps(2),
        rule ri_input_dim_perm_forward,
        rule SCVIn.hyps(1),
        rule SCVIn.hyps(3),
        rule ri_ctx_absent_perm,
        rule SCVIn.hyps(4),
        rule SCVIn.IH[unfolded ri_ctx_update_perm])
next
  case SCNGuard
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCNGuard,
        rule ri_ctx_perm_finite,
        rule SCNGuard.hyps(1),
        rule ri_ctx_perm_finite,
        rule SCNGuard.hyps(2),
        rule ri_ncond_wf_perm_forward,
        rule SCNGuard.hyps(1),
        rule SCNGuard.hyps(3),
        rule SCNGuard.IH)
next
  case SCVGuard
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_sc.SCVGuard,
        rule ri_ctx_perm_finite,
        rule SCVGuard.hyps(1),
        rule ri_ctx_perm_finite,
        rule SCVGuard.hyps(2),
        rule ri_vcond_wf_perm_forward,
        rule SCVGuard.hyps(2),
        rule SCVGuard.hyps(3),
        rule SCVGuard.IH)
qed

lemma ri_sc_perm_iff:
  "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q) \<longleftrightarrow> ri_sc G T P Q"
proof (rule iffI)
  assume h: "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
  have inverse_step: "ri_sc ((-p) \<bullet> (p \<bullet> G)) ((-p) \<bullet> (p \<bullet> T))
    ((-p) \<bullet> (p \<bullet> P)) ((-p) \<bullet> (p \<bullet> Q))"
    by (rule ri_sc_perm_forward, rule h)
  show "ri_sc G T P Q" using inverse_step by (simp only: permute_minus_cancel)
next
  assume h: "ri_sc G T P Q"
  show "ri_sc (p \<bullet> G) (p \<bullet> T) (p \<bullet> P) (p \<bullet> Q)"
    by (rule ri_sc_perm_forward, rule h)
qed

end
