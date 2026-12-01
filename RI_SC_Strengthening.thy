theory RI_SC_Strengthening
  imports RI_SC_Name_Tests
begin

lemma ri_proc_wf_restrict_names:
  assumes wf: "ri_proc_wf G T P" and ext: "ri_ctx_extends H G"
    and sub: "ri_proc_names P \<subseteq> dom H"
  shows "ri_proc_wf H T P"
proof -
  have refl: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  show ?thesis by (rule ri_proc_wf_strengthen[OF wf ext refl sub ri_proc_wf_vars[OF wf]])
qed

lemma ri_sc_restrict_name_endpoints:
  assumes sc: "ri_sc G T P Q" and ext: "ri_ctx_extends H G"
    and sub: "ri_proc_names P \<subseteq> dom H"
  shows "ri_proc_wf H T P \<and> ri_proc_wf H T Q"
proof -
  have p: "ri_proc_wf H T P" by (rule ri_proc_wf_restrict_names[OF ri_sc_source[OF sc] ext sub])
  have subq: "ri_proc_names Q \<subseteq> dom H" using sub by (simp only: ri_sc_names[OF sc])
  have q: "ri_proc_wf H T Q" by (rule ri_proc_wf_restrict_names[OF ri_sc_target[OF sc] ext subq])
  show ?thesis by (rule conjI[OF p q])
qed

text \<open>Name support is preserved at every SC edge, including transitivity.
  Thus shrinking the name context can follow the original derivation.
  Extensional name guards use completed future tests, not a retraction
  into a context that might lack a kind.\<close>
lemma ri_sc_strengthen_names:
  assumes sc: "ri_sc G T P Q" and ext: "ri_ctx_extends H G"
    and sub: "ri_proc_names P \<subseteq> dom H"
  shows "ri_sc H T P Q"
  using sc ext sub
proof (induction arbitrary: H rule: ri_sc.induct)
  case SCRef
  show ?case by (rule ri_sc.SCRef, rule ri_proc_wf_restrict_names[OF SCRef.hyps SCRef.prems])
next
  case (SCSym G T P Q)
  have sub': "ri_proc_names P \<subseteq> dom H" using SCSym.prems(2) by (simp only: ri_sc_names[OF SCSym.hyps])
  show ?case by (rule ri_sc.SCSym[OF SCSym.IH[OF SCSym.prems(1) sub']])
next
  case (SCTrans G T P Q R)
  have subq: "ri_proc_names Q \<subseteq> dom H" using SCTrans.prems(2) by (simp only: ri_sc_names[OF SCTrans.hyps(1)])
  show ?case by (rule ri_sc.SCTrans[OF SCTrans.IH(1)[OF SCTrans.prems] SCTrans.IH(2)[OF SCTrans.prems(1) subq]])
next
  case (SCParUnit G T P)
  have orig: "ri_sc G T (RIPPar P RIPZero) (P)"
    by (rule ri_sc.SCParUnit[OF SCParUnit.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCParUnit.prems]
  show ?case by (rule ri_sc.SCParUnit[OF wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCParComm G T P Q)
  have orig: "ri_sc G T (RIPPar P Q) (RIPPar Q P)"
    by (rule ri_sc.SCParComm[OF SCParComm.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCParComm.prems]
  show ?case by (rule ri_sc.SCParComm[OF wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCParAssoc G T P Q R)
  have orig: "ri_sc G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
    by (rule ri_sc.SCParAssoc[OF SCParAssoc.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCParAssoc.prems]
  show ?case by (rule ri_sc.SCParAssoc[OF wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCNewUnit n G T K)
  have orig: "ri_sc G T (RIPNew n K RIPZero) (RIPZero)"
    by (rule ri_sc.SCNewUnit[OF SCNewUnit.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCNewUnit.prems]
  have fr: "n \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNewUnit.prems(1) SCNewUnit.hyps(1)])
  show ?case by (rule ri_sc.SCNewUnit[OF fr wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCNewComm a G b T K L P)
  have orig: "ri_sc G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))"
    by (rule ri_sc.SCNewComm[OF SCNewComm.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCNewComm.prems]
  have fra: "a \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNewComm.prems(1) SCNewComm.hyps(1)])
  have frb: "b \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNewComm.prems(1) SCNewComm.hyps(2)])
  show ?case by (rule ri_sc.SCNewComm[OF fra frb SCNewComm.hyps(3) wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCExtr a G P T K Q)
  have orig: "ri_sc G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
    by (rule ri_sc.SCExtr[OF SCExtr.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCExtr.prems]
  have fr: "a \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCExtr.prems(1) SCExtr.hyps(1)])
  show ?case by (rule ri_sc.SCExtr[OF fr SCExtr.hyps(2) wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCAlgOut G a D T v w)
  have orig: "ri_sc G T (RIPVOut a v) (RIPVOut a w)"
    by (rule ri_sc.SCAlgOut[OF SCAlgOut.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCAlgOut.prems]
  have mem: "a \<in> dom H" using SCAlgOut.prems(2) unfolding ri_names_vout by simp
  have decl: "H a = Some (RIValueKind D)" by (rule ri_ctx_restrict_decl[OF SCAlgOut.prems(1) mem SCAlgOut.hyps(1)])
  show ?case by (rule ri_sc.SCAlgOut[OF decl SCAlgOut.hyps(2) wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCAlgNGuard G c d T P)
  have orig: "ri_sc G T (RIPNGuard c P) (RIPNGuard d P)"
    by (rule ri_sc.SCAlgNGuard[OF SCAlgNGuard.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCAlgNGuard.prems]
  have fg: "finite (dom G)" by (rule ri_sc_finite[OF orig, THEN conjunct1])
  have subc: "ri_ncond_names c \<subseteq> dom H" using SCAlgNGuard.prems(2) unfolding ri_names_ng by auto
  have eq: "ri_ncond_eq H c d" by (rule ri_ncond_eq_restrict[OF fg SCAlgNGuard.prems(1) SCAlgNGuard.hyps(1) subc])
  show ?case by (rule ri_sc.SCAlgNGuard[OF eq wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCAlgVGuard T c d G P)
  have orig: "ri_sc G T (RIPVGuard c P) (RIPVGuard d P)"
    by (rule ri_sc.SCAlgVGuard[OF SCAlgVGuard.hyps])
  note wf = ri_sc_restrict_name_endpoints[OF orig SCAlgVGuard.prems]
  show ?case by (rule ri_sc.SCAlgVGuard[OF SCAlgVGuard.hyps(1) wf[THEN conjunct1] wf[THEN conjunct2]])
next
  case (SCPar G T P P' Q Q')
  have p: "ri_proc_names P \<subseteq> dom H" using SCPar.prems(2) unfolding ri_names_par by auto
  have q: "ri_proc_names Q \<subseteq> dom H" using SCPar.prems(2) unfolding ri_names_par by auto
  show ?case by (rule ri_sc.SCPar[OF SCPar.IH(1)[OF SCPar.prems(1) p] SCPar.IH(2)[OF SCPar.prems(1) q]])
next
  case (SCRep G T P Q)
  show ?case by (rule ri_sc.SCRep, rule SCRep.IH[OF SCRep.prems(1)], rule SCRep.prems(2)[unfolded ri_names_rep])
next
  case (SCNew G T a K P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCNew.prems(1) SCNew.hyps(1)])
  have fr: "a \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNew.prems(1) SCNew.hyps(3)])
  have ext: "ri_ctx_extends (H(a := Some K)) (G(a := Some K))" by (rule ri_ctx_extends_update_same[OF SCNew.prems(1)])
  have sub: "ri_proc_names P \<subseteq> dom (H(a := Some K))"
    using SCNew.prems(2) unfolding ri_names_new ri_scope_dom_update by auto
  have body: "ri_sc (H(a := Some K)) T P Q" by (rule SCNew.IH[OF ext sub])
  show ?case by (rule ri_sc.SCNew[OF fh SCNew.hyps(2) fr body])
next
  case (SCNIn G T a n K P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCNIn.prems(1) SCNIn.hyps(1)])
  have fr: "n \<notin> dom H" by (rule ri_ctx_extends_absent_small[OF SCNIn.prems(1) SCNIn.hyps(4)])
  have mem: "a \<in> dom H" using SCNIn.prems(2) unfolding ri_names_nin by auto
  have decl: "H a = Some RINameKind" by (rule ri_ctx_restrict_decl[OF SCNIn.prems(1) mem SCNIn.hyps(3)])
  have ext: "ri_ctx_extends (H(n := Some K)) (G(n := Some K))" by (rule ri_ctx_extends_update_same[OF SCNIn.prems(1)])
  have sub: "ri_proc_names P \<subseteq> dom (H(n := Some K))"
    using SCNIn.prems(2) unfolding ri_names_nin ri_scope_dom_update by auto
  have body: "ri_sc (H(n := Some K)) T P Q" by (rule SCNIn.IH[OF ext sub])
  show ?case by (rule ri_sc.SCNIn[OF fh SCNIn.hyps(2) decl fr body])
next
  case (SCVIn G T e D x P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCVIn.prems(1) SCVIn.hyps(1)])
  have se: "(atom -` supp e) \<subseteq> dom H" using SCVIn.prems(2) unfolding ri_names_vin by auto
  have sp: "ri_proc_names P \<subseteq> dom H" using SCVIn.prems(2) unfolding ri_names_vin by auto
  have dim: "ri_input_dim H e D" by (rule ri_input_dim_local[OF SCVIn.hyps(3) ri_ctx_restrict_on_names[OF SCVIn.prems(1) se]])
  have body: "ri_sc H (T(x := Some D)) P Q" by (rule SCVIn.IH[OF SCVIn.prems(1) sp])
  show ?case by (rule ri_sc.SCVIn[OF fh SCVIn.hyps(2) dim SCVIn.hyps(4) body])
next
  case (SCNGuard G T c P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCNGuard.prems(1) SCNGuard.hyps(1)])
  have sc: "ri_ncond_names c \<subseteq> dom H" using SCNGuard.prems(2) unfolding ri_names_ng by auto
  have sp: "ri_proc_names P \<subseteq> dom H" using SCNGuard.prems(2) unfolding ri_names_ng by auto
  have cond: "ri_ncond_wf H c" by (rule ri_ncond_restrict[OF SCNGuard.prems(1) sc SCNGuard.hyps(3)])
  have body: "ri_sc H T P Q" by (rule SCNGuard.IH[OF SCNGuard.prems(1) sp])
  show ?case by (rule ri_sc.SCNGuard[OF fh SCNGuard.hyps(2) cond body])
next
  case (SCVGuard G T c P Q)
  have fh: "finite (dom H)" by (rule ri_ctx_extends_finite_small[OF SCVGuard.prems(1) SCVGuard.hyps(1)])
  have body: "ri_sc H T P Q" by (rule SCVGuard.IH[OF SCVGuard.prems(1) SCVGuard.prems(2)[unfolded ri_names_vg]])
  show ?case by (rule ri_sc.SCVGuard[OF fh SCVGuard.hyps(2,3) body])
qed

text \<open>Value variables may appear in intermediate SC terms even when
  absent at both endpoints. Erase them with a dimension-polymorphic
  literal. The actual substitution of either small endpoint is identity
  by context independence; the whole original SC derivation is transported.\<close>
definition ri_erase_values :: "'d ri_vctx \<Rightarrow> ri_vvar \<Rightarrow> ri_value_expression" where
  "ri_erase_values U x = (if x \<in> dom U then RI_X x else RI_C 0)"

lemma ri_erase_values_typed:
  assumes ft: "finite (dom T)" and ext: "ri_ctx_extends U T"
  shows "ri_typed_vsubst T U (ri_erase_values U)"
proof -
  have fu: "finite (dom U)" by (rule ri_ctx_extends_finite_small[OF ext ft])
  have at: "\<forall>x D. T x = Some D \<longrightarrow> ri_value_adm U (ri_erase_values U x) D"
  proof (intro allI impI)
    fix x D assume d: "T x = Some D"
    show "ri_value_adm U (ri_erase_values U x) D"
    proof (cases "x \<in> dom U")
      case True
      have decl: "U x = Some D" by (rule ri_ctx_restrict_decl[OF ext True d])
      have adm: "ri_value_adm U (RI_X x) D"
        by (rule ri_value_adm.Var, rule decl)
      show ?thesis using adm True by (simp add: ri_erase_values_def)
    next
      case False
      have adm: "ri_value_adm U (RI_C 0) D" by (rule ri_value_adm.Lit)
      show ?thesis using adm False by (simp add: ri_erase_values_def)
    qed
  qed
  show ?thesis unfolding ri_typed_vsubst_def by (rule conjI[OF ft conjI[OF fu at]])
qed

lemma ri_erase_values_fixed:
  assumes wf: "ri_proc_wf G U P" and ft: "finite (dom T)" and ext: "ri_ctx_extends U T"
  shows "ri_proc_subst G T G U id (ri_erase_values U) P P"
proof -
  have fg: "finite (dom G)" by (rule ri_proc_wf_finite[OF wf, THEN conjunct1])
  have pair: "ri_subst_pair G T G U id (ri_erase_values U)"
    unfolding ri_subst_pair_def by (rule conjI[OF ri_typed_map_id[OF fg] ri_erase_values_typed[OF ft ext]])
  have eg: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have eu: "ri_ctx_extends U U" unfolding ri_ctx_extends_def by simp
  have ag: "ri_maps_agree G U id RI_X id (ri_erase_values U)"
    unfolding ri_maps_agree_def ri_erase_values_def by simp
  show ?thesis by (rule ri_proc_subst_context_extension[OF ri_proc_subst_identity[OF wf] pair eg ext eg eu ag])
qed

lemma ri_sc_strengthen_values:
  assumes sc: "ri_sc G T P Q" and ext: "ri_ctx_extends U T"
    and p: "ri_proc_wf G U P" and q: "ri_proc_wf G U Q"
  shows "ri_sc G U P Q"
proof -
  have ft: "finite (dom T)" by (rule ri_sc_finite[OF sc, THEN conjunct2])
  show ?thesis by (rule ri_sc_subst[OF sc ri_erase_values_fixed[OF p ft ext] ri_erase_values_fixed[OF q ft ext]])
qed

lemma ri_sc_strengthen:
  assumes sc: "ri_sc G T P Q" and eg: "ri_ctx_extends H G" and et: "ri_ctx_extends U T"
    and p: "ri_proc_wf H U P" and q: "ri_proc_wf H U Q"
  shows "ri_sc H U P Q"
proof -
  have n: "ri_proc_names P \<subseteq> dom H" by (rule ri_proc_wf_names[OF p])
  have sc': "ri_sc H T P Q" by (rule ri_sc_strengthen_names[OF sc eg n])
  show ?thesis by (rule ri_sc_strengthen_values[OF sc' et p q])
qed

lemma ri_sc_context_iff:
  assumes eg: "ri_ctx_extends H G" and et: "ri_ctx_extends U T"
    and fg: "finite (dom G)" and ft: "finite (dom T)"
    and p: "ri_proc_wf H U P" and q: "ri_proc_wf H U Q"
  shows "ri_sc G T P Q \<longleftrightarrow> ri_sc H U P Q"
proof (rule iffI)
  assume sc: "ri_sc G T P Q"
  show "ri_sc H U P Q" by (rule ri_sc_strengthen[OF sc eg et p q])
next
  assume sc: "ri_sc H U P Q"
  show "ri_sc G T P Q" by (rule ri_sc_weaken[OF sc fg ft eg et])
qed

end
