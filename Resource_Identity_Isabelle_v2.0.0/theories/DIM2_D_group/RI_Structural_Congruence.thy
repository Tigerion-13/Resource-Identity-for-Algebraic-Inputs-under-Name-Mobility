theory RI_Structural_Congruence
  imports RI_Process_Strengthening
begin

text \<open>FV157 Section 3, Structural Congruence and Resource Realization.
  Least typed congruence on the existing alpha quotient. The primitive
  generators check typed endpoints; the compatible rules mirror P typing.
  NewComm uses distinct binders fresh for the outer context. Alpha refresh
  is HOL equality, not an extra generator. Replication unfolds only in
  reduction, not in structural congruence.\<close>
inductive ri_sc :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  SCRef: "ri_proc_wf G T P \<Longrightarrow> ri_sc G T P P"
| SCSym: "ri_sc G T P Q \<Longrightarrow> ri_sc G T Q P"
| SCTrans: "ri_sc G T P Q \<Longrightarrow> ri_sc G T Q R \<Longrightarrow> ri_sc G T P R"
| SCParUnit: "ri_proc_wf G T (RIPPar P RIPZero) \<Longrightarrow> ri_proc_wf G T P \<Longrightarrow>
    ri_sc G T (RIPPar P RIPZero) P"
| SCParComm: "ri_proc_wf G T (RIPPar P Q) \<Longrightarrow> ri_proc_wf G T (RIPPar Q P) \<Longrightarrow>
    ri_sc G T (RIPPar P Q) (RIPPar Q P)"
| SCParAssoc: "ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<Longrightarrow>
    ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<Longrightarrow>
    ri_sc G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R))"
| SCNewUnit: "n \<notin> dom G \<Longrightarrow> ri_proc_wf G T (RIPNew n K RIPZero) \<Longrightarrow>
    ri_proc_wf G T RIPZero \<Longrightarrow> ri_sc G T (RIPNew n K RIPZero) RIPZero"
| SCNewComm: "a \<notin> dom G \<Longrightarrow> b \<notin> dom G \<Longrightarrow> a \<noteq> b \<Longrightarrow>
    ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<Longrightarrow>
    ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<Longrightarrow>
    ri_sc G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P))"
| SCExtr: "a \<notin> dom G \<Longrightarrow> a \<notin> ri_proc_names P \<Longrightarrow>
    ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<Longrightarrow>
    ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<Longrightarrow>
    ri_sc G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
| SCAlgOut: "G a = Some (RIValueKind D) \<Longrightarrow> ri_value_eq T D v w \<Longrightarrow>
    ri_proc_wf G T (RIPVOut a v) \<Longrightarrow> ri_proc_wf G T (RIPVOut a w) \<Longrightarrow>
    ri_sc G T (RIPVOut a v) (RIPVOut a w)"
| SCAlgNGuard: "ri_ncond_eq G c d \<Longrightarrow>
    ri_proc_wf G T (RIPNGuard c P) \<Longrightarrow> ri_proc_wf G T (RIPNGuard d P) \<Longrightarrow>
    ri_sc G T (RIPNGuard c P) (RIPNGuard d P)"
| SCAlgVGuard: "ri_vcond_eq T c d \<Longrightarrow>
    ri_proc_wf G T (RIPVGuard c P) \<Longrightarrow> ri_proc_wf G T (RIPVGuard d P) \<Longrightarrow>
    ri_sc G T (RIPVGuard c P) (RIPVGuard d P)"
| SCPar: "ri_sc G T P P' \<Longrightarrow> ri_sc G T Q Q' \<Longrightarrow>
    ri_sc G T (RIPPar P Q) (RIPPar P' Q')"
| SCRep: "ri_sc G T P Q \<Longrightarrow> ri_sc G T (RIPRep P) (RIPRep Q)"
| SCNew: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> a \<notin> dom G \<Longrightarrow>
    ri_sc (G(a := Some K)) T P Q \<Longrightarrow> ri_sc G T (RIPNew a K P) (RIPNew a K Q)"
| SCNIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> G a = Some RINameKind \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow> ri_sc (G(n := Some K)) T P Q \<Longrightarrow>
    ri_sc G T (RIPNIn a n K P) (RIPNIn a n K Q)"
| SCVIn: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_input_dim G e D \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow> ri_sc G (T(x := Some D)) P Q \<Longrightarrow>
    ri_sc G T (RIPVIn e x P) (RIPVIn e x Q)"
| SCNGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_ncond_wf G c \<Longrightarrow>
    ri_sc G T P Q \<Longrightarrow> ri_sc G T (RIPNGuard c P) (RIPNGuard c Q)"
| SCVGuard: "finite (dom G) \<Longrightarrow> finite (dom T) \<Longrightarrow> ri_vcond_wf T c \<Longrightarrow>
    ri_sc G T P Q \<Longrightarrow> ri_sc G T (RIPVGuard c P) (RIPVGuard c Q)"

lemma ri_sc_typed:
  assumes sc: "ri_sc G T P Q"
  shows "ri_proc_wf G T P \<and> ri_proc_wf G T Q"
  using sc
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule conjI[OF SCRef.hyps SCRef.hyps])
next
  case SCSym
  show ?case by (rule conjI[OF SCSym.IH[THEN conjunct2] SCSym.IH[THEN conjunct1]])
next
  case SCTrans
  show ?case by (rule conjI[OF SCTrans.IH(1)[THEN conjunct1] SCTrans.IH(2)[THEN conjunct2]])
next
  case SCParUnit
  show ?case by (rule conjI[OF SCParUnit.hyps(1) SCParUnit.hyps(2)])
next
  case SCParComm
  show ?case by (rule conjI[OF SCParComm.hyps(1) SCParComm.hyps(2)])
next
  case SCParAssoc
  show ?case by (rule conjI[OF SCParAssoc.hyps(1) SCParAssoc.hyps(2)])
next
  case SCNewUnit
  show ?case by (rule conjI[OF SCNewUnit.hyps(2) SCNewUnit.hyps(3)])
next
  case SCNewComm
  show ?case by (rule conjI[OF SCNewComm.hyps(4) SCNewComm.hyps(5)])
next
  case SCExtr
  show ?case by (rule conjI[OF SCExtr.hyps(3) SCExtr.hyps(4)])
next
  case SCAlgOut
  show ?case by (rule conjI[OF SCAlgOut.hyps(3) SCAlgOut.hyps(4)])
next
  case SCAlgNGuard
  show ?case by (rule conjI[OF SCAlgNGuard.hyps(2) SCAlgNGuard.hyps(3)])
next
  case SCAlgVGuard
  show ?case by (rule conjI[OF SCAlgVGuard.hyps(2) SCAlgVGuard.hyps(3)])
next
  case SCPar
  note fin = ri_proc_wf_finite[OF SCPar.IH(1)[THEN conjunct1]]
  show ?case by (rule conjI,
    rule ri_proc_wf.WFPar,
    rule fin[THEN conjunct1],
    rule fin[THEN conjunct2],
    rule SCPar.IH(1)[THEN conjunct1],
    rule SCPar.IH(2)[THEN conjunct1],
    rule ri_proc_wf.WFPar,
    rule fin[THEN conjunct1],
    rule fin[THEN conjunct2],
    rule SCPar.IH(1)[THEN conjunct2],
    rule SCPar.IH(2)[THEN conjunct2])
next
  case SCRep
  note fin = ri_proc_wf_finite[OF SCRep.IH[THEN conjunct1]]
  show ?case by (rule conjI,
    rule ri_proc_wf.WFRep,
    rule fin[THEN conjunct1],
    rule fin[THEN conjunct2],
    rule SCRep.IH[THEN conjunct1],
    rule ri_proc_wf.WFRep,
    rule fin[THEN conjunct1],
    rule fin[THEN conjunct2],
    rule SCRep.IH[THEN conjunct2])
next
  case SCNew
  show ?case by (rule conjI, rule ri_proc_wf.WFNew, rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3), rule SCNew.IH[THEN conjunct1],
    rule ri_proc_wf.WFNew, rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3), rule SCNew.IH[THEN conjunct2])
next
  case SCNIn
  show ?case by (rule conjI, rule ri_proc_wf.WFNIn, rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4), rule SCNIn.IH[THEN conjunct1],
    rule ri_proc_wf.WFNIn, rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4), rule SCNIn.IH[THEN conjunct2])
next
  case SCVIn
  show ?case by (rule conjI, rule ri_proc_wf.WFVIn, rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4), rule SCVIn.IH[THEN conjunct1],
    rule ri_proc_wf.WFVIn, rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4), rule SCVIn.IH[THEN conjunct2])
next
  case SCNGuard
  show ?case by (rule conjI, rule ri_proc_wf.WFNGuard, rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3), rule SCNGuard.IH[THEN conjunct1],
    rule ri_proc_wf.WFNGuard, rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3), rule SCNGuard.IH[THEN conjunct2])
next
  case SCVGuard
  show ?case by (rule conjI, rule ri_proc_wf.WFVGuard, rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3), rule SCVGuard.IH[THEN conjunct1],
    rule ri_proc_wf.WFVGuard, rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3), rule SCVGuard.IH[THEN conjunct2])
qed

lemma ri_sc_source: "ri_sc G T P Q \<Longrightarrow> ri_proc_wf G T P"
  by (rule ri_sc_typed[THEN conjunct1], assumption)
lemma ri_sc_target: "ri_sc G T P Q \<Longrightarrow> ri_proc_wf G T Q"
  by (rule ri_sc_typed[THEN conjunct2], assumption)
lemma ri_sc_finite: "ri_sc G T P Q \<Longrightarrow> finite (dom G) \<and> finite (dom T)"
  by (rule ri_proc_wf_finite, rule ri_sc_source, assumption)

lemma ri_sc_par_left:
  "ri_sc G T P Q \<Longrightarrow> ri_proc_wf G T R \<Longrightarrow> ri_sc G T (RIPPar P R) (RIPPar Q R)"
  by (rule ri_sc.SCPar, assumption, rule ri_sc.SCRef, assumption)
lemma ri_sc_par_right:
  "ri_proc_wf G T R \<Longrightarrow> ri_sc G T P Q \<Longrightarrow> ri_sc G T (RIPPar R P) (RIPPar R Q)"
  by (rule ri_sc.SCPar, rule ri_sc.SCRef, assumption, assumption)

text \<open>Typed extrusion from the actual extended-body typings. In
particular no target typing is assumed in this derived rule.\<close>
lemma ri_sc_extrusion:
  assumes fr: "a \<notin> dom G" and unused: "a \<notin> ri_proc_names P"
    and p: "ri_proc_wf (G(a := Some K)) T P" and q: "ri_proc_wf (G(a := Some K)) T Q"
  shows "ri_sc G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q))"
proof -
  have small: "ri_proc_wf G T P" by (rule ri_proc_wf_drop_name[OF p fr unused])
  note fin = ri_proc_wf_finite[OF small]
  note big = ri_proc_wf_finite[OF p]
  have body: "ri_proc_wf (G(a := Some K)) T (RIPPar P Q)"
    by (rule ri_proc_wf.WFPar[OF big[THEN conjunct1] big[THEN conjunct2] p q])
  have lhs: "ri_proc_wf G T (RIPNew a K (RIPPar P Q))"
    by (rule ri_proc_wf.WFNew[OF fin[THEN conjunct1] fin[THEN conjunct2] fr body])
  have nq: "ri_proc_wf G T (RIPNew a K Q)"
    by (rule ri_proc_wf.WFNew[OF fin[THEN conjunct1] fin[THEN conjunct2] fr q])
  have rhs: "ri_proc_wf G T (RIPPar P (RIPNew a K Q))"
    by (rule ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] small nq])
  show ?thesis by (rule ri_sc.SCExtr[OF fr unused lhs rhs])
qed

lemma ri_sc_par_unit:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_sc G T (RIPPar P RIPZero) P"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have z: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero[OF fin[THEN conjunct1] fin[THEN conjunct2]])
  show ?thesis by (rule ri_sc.SCParUnit[OF ri_proc_wf.WFPar[OF fin[THEN conjunct1] fin[THEN conjunct2] wf z] wf])
qed

lemma ri_sc_new_unit:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "a \<notin> dom G"
  shows "ri_sc G T (RIPNew a K RIPZero) RIPZero"
proof -
  have body: "ri_proc_wf (G(a := Some K)) T RIPZero"
    by (rule ri_proc_wf.WFZero[OF ri_ctx_update_finite[OF fg] ft])
  have lhs: "ri_proc_wf G T (RIPNew a K RIPZero)" by (rule ri_proc_wf.WFNew[OF fg ft fr body])
  show ?thesis by (rule ri_sc.SCNewUnit[OF fr lhs ri_proc_wf.WFZero[OF fg ft]])
qed

end
