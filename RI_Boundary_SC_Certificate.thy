theory RI_Boundary_SC_Certificate
  imports RI_Boundary_Route_Algebra
begin

text \<open>Proof-relevant refinement of the nineteen original SC rules.
  The certificate stores raw representative data at each binding generator,
  and the route is a relation between active value-output addresses.
  In particular, Sym reverses the actual premise route and Trans composes
  the two actual premise routes. No quotient by output signature is used.
  This is an auxiliary proof judgement, not a new structural rule.\<close>

datatype ('p,'g,'t,'k,'dim) ri_sc_certificate =
    RIBCRef "'g" "'t" "'p"
  | RIBCSym "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCTrans "('p,'g,'t,'k,'dim) ri_sc_certificate" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCParUnit "'g" "'t" "'p"
  | RIBCParComm "'g" "'t" "'p" "'p"
  | RIBCParAssoc "'g" "'t" "'p" "'p" "'p"
  | RIBCNewUnit "'g" "'t" "ri_name" "'k"
  | RIBCNewComm "'g" "'t" "ri_name" "ri_name" "'k" "'k" "'p"
  | RIBCExtr "'g" "'t" "ri_name" "'k" "'p" "'p"
  | RIBCAlgOut "'g" "'t" "ri_name" "'dim" "ri_value_expression" "ri_value_expression"
  | RIBCAlgNGuard "'g" "'t" "ri_ncond" "ri_ncond" "'p"
  | RIBCAlgVGuard "'g" "'t" "ri_vcond" "ri_vcond" "'p"
  | RIBCPar "('p,'g,'t,'k,'dim) ri_sc_certificate" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCRep "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCNew "'g" "'t" "ri_name" "'k" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCNIn "'g" "'t" "ri_name" "ri_name" "'k" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCVIn "'g" "'t" "ri_input" "'dim" "ri_vvar" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCNGuard "'g" "'t" "ri_ncond" "('p,'g,'t,'k,'dim) ri_sc_certificate"
  | RIBCVGuard "'g" "'t" "ri_vcond" "('p,'g,'t,'k,'dim) ri_sc_certificate"

type_synonym 'd ri_sc_record = "('d ri_proc, 'd ri_nctx, 'd ri_vctx, 'd ri_kind, 'd ri_dim) ri_sc_certificate"

inductive ri_sc_route :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_sc_record \<Rightarrow> ri_boundary_route \<Rightarrow> bool" where
  SCRef: "ri_proc_wf G T P \<Longrightarrow>
    ri_sc_route G T P P (RIBCRef G T P) (ri_route_id (ri_output_positions P))"
| SCSym: "ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T Q P (RIBCSym c1) (converse m1)"
| SCTrans: "ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T Q R c2 m2 \<Longrightarrow>
    ri_sc_route G T P R (RIBCTrans c1 c2) (ri_route_comp m1 m2)"
| SCParUnit: "ri_proc_wf G T (RIPPar P RIPZero) \<Longrightarrow>
    ri_proc_wf G T P \<Longrightarrow>
    ri_sc_route G T (RIPPar P RIPZero) P (RIBCParUnit G T P) (ri_route_prefix [RIBLeft] [] (ri_route_id (ri_output_positions P)))"
| SCParComm: "ri_proc_wf G T (RIPPar P Q) \<Longrightarrow>
    ri_proc_wf G T (RIPPar Q P) \<Longrightarrow>
    ri_sc_route G T (RIPPar P Q) (RIPPar Q P) (RIBCParComm G T P Q) ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_output_positions P))) \<union> (ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_output_positions Q))))"
| SCParAssoc: "ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<Longrightarrow>
    ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<Longrightarrow>
    ri_sc_route G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R)) (RIBCParAssoc G T P Q R) ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_output_positions Q))) \<union> (ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_output_positions R)))))"
| SCNewUnit: "n \<notin> dom G \<Longrightarrow>
    ri_proc_wf G T (RIPNew n K RIPZero) \<Longrightarrow>
    ri_proc_wf G T RIPZero \<Longrightarrow>
    ri_sc_route G T (RIPNew n K RIPZero) RIPZero (RIBCNewUnit G T n K) ({})"
| SCNewComm: "a \<notin> dom G \<Longrightarrow>
    b \<notin> dom G \<Longrightarrow>
    a \<noteq> b \<Longrightarrow>
    ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<Longrightarrow>
    ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<Longrightarrow>
    ri_sc_route G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P)) (RIBCNewComm G T a b K L P) (ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_output_positions P)))"
| SCExtr: "a \<notin> dom G \<Longrightarrow>
    a \<notin> ri_proc_names P \<Longrightarrow>
    ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<Longrightarrow>
    ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<Longrightarrow>
    ri_sc_route G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q)) (RIBCExtr G T a K P Q) ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_output_positions P))) \<union> (ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_output_positions Q))))"
| SCAlgOut: "G a = Some (RIValueKind D) \<Longrightarrow>
    ri_value_eq T D v w \<Longrightarrow>
    ri_proc_wf G T (RIPVOut a v) \<Longrightarrow>
    ri_proc_wf G T (RIPVOut a w) \<Longrightarrow>
    ri_sc_route G T (RIPVOut a v) (RIPVOut a w) (RIBCAlgOut G T a D v w) (ri_route_id {[]})"
| SCAlgNGuard: "ri_ncond_eq G c d \<Longrightarrow>
    ri_proc_wf G T (RIPNGuard c P) \<Longrightarrow>
    ri_proc_wf G T (RIPNGuard d P) \<Longrightarrow>
    ri_sc_route G T (RIPNGuard c P) (RIPNGuard d P) (RIBCAlgNGuard G T c d P) ({})"
| SCAlgVGuard: "ri_vcond_eq T c d \<Longrightarrow>
    ri_proc_wf G T (RIPVGuard c P) \<Longrightarrow>
    ri_proc_wf G T (RIPVGuard d P) \<Longrightarrow>
    ri_sc_route G T (RIPVGuard c P) (RIPVGuard d P) (RIBCAlgVGuard G T c d P) ({})"
| SCPar: "ri_sc_route G T P P' c1 m1 \<Longrightarrow>
    ri_sc_route G T Q Q' c2 m2 \<Longrightarrow>
    ri_sc_route G T (RIPPar P Q) (RIPPar P' Q') (RIBCPar c1 c2) ((ri_route_prefix [RIBLeft] [RIBLeft] (m1)) \<union> (ri_route_prefix [RIBRight] [RIBRight] (m2)))"
| SCRep: "ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPRep P) (RIPRep Q) (RIBCRep c1) ({})"
| SCNew: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    a \<notin> dom G \<Longrightarrow>
    ri_sc_route (G(a := Some K)) T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPNew a K P) (RIPNew a K Q) (RIBCNew G T a K c1) (ri_route_prefix [RIBBody] [RIBBody] (m1))"
| SCNIn: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    G a = Some RINameKind \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow>
    ri_sc_route (G(n := Some K)) T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPNIn a n K P) (RIPNIn a n K Q) (RIBCNIn G T a n K c1) ({})"
| SCVIn: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    ri_input_dim G e D \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow>
    ri_sc_route G (T(x := Some D)) P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPVIn e x P) (RIPVIn e x Q) (RIBCVIn G T e D x c1) ({})"
| SCNGuard: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    ri_ncond_wf G c \<Longrightarrow>
    ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPNGuard c P) (RIPNGuard c Q) (RIBCNGuard G T c c1) ({})"
| SCVGuard: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    ri_vcond_wf T c \<Longrightarrow>
    ri_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_sc_route G T (RIPVGuard c P) (RIPVGuard c Q) (RIBCVGuard G T c c1) ({})"

lemma ri_sc_route_forget:
  assumes h: "ri_sc_route G T P Q c m"
  shows "ri_sc G T P Q"
  using h
proof (induction rule: ri_sc_route.induct)
  case SCRef
  show ?case by (rule ri_sc.SCRef, rule SCRef.hyps)
next
  case SCSym
  show ?case by (rule ri_sc.SCSym, rule SCSym.IH)
next
  case SCTrans
  show ?case by (rule ri_sc.SCTrans, rule SCTrans.IH(1), rule SCTrans.IH(2))
next
  case SCParUnit
  show ?case by (rule ri_sc.SCParUnit, rule SCParUnit.hyps(1), rule SCParUnit.hyps(2))
next
  case SCParComm
  show ?case by (rule ri_sc.SCParComm, rule SCParComm.hyps(1), rule SCParComm.hyps(2))
next
  case SCParAssoc
  show ?case by (rule ri_sc.SCParAssoc, rule SCParAssoc.hyps(1), rule SCParAssoc.hyps(2))
next
  case SCNewUnit
  show ?case by (rule ri_sc.SCNewUnit, rule SCNewUnit.hyps(1), rule SCNewUnit.hyps(2), rule SCNewUnit.hyps(3))
next
  case SCNewComm
  show ?case by (rule ri_sc.SCNewComm, rule SCNewComm.hyps(1), rule SCNewComm.hyps(2), rule SCNewComm.hyps(3), rule SCNewComm.hyps(4), rule SCNewComm.hyps(5))
next
  case SCExtr
  show ?case by (rule ri_sc.SCExtr, rule SCExtr.hyps(1), rule SCExtr.hyps(2), rule SCExtr.hyps(3), rule SCExtr.hyps(4))
next
  case SCAlgOut
  show ?case by (rule ri_sc.SCAlgOut, rule SCAlgOut.hyps(1), rule SCAlgOut.hyps(2), rule SCAlgOut.hyps(3), rule SCAlgOut.hyps(4))
next
  case SCAlgNGuard
  show ?case by (rule ri_sc.SCAlgNGuard, rule SCAlgNGuard.hyps(1), rule SCAlgNGuard.hyps(2), rule SCAlgNGuard.hyps(3))
next
  case SCAlgVGuard
  show ?case by (rule ri_sc.SCAlgVGuard, rule SCAlgVGuard.hyps(1), rule SCAlgVGuard.hyps(2), rule SCAlgVGuard.hyps(3))
next
  case SCPar
  show ?case by (rule ri_sc.SCPar, rule SCPar.IH(1), rule SCPar.IH(2))
next
  case SCRep
  show ?case by (rule ri_sc.SCRep, rule SCRep.IH)
next
  case SCNew
  show ?case by (rule ri_sc.SCNew, rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3), rule SCNew.IH)
next
  case SCNIn
  show ?case by (rule ri_sc.SCNIn, rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4), rule SCNIn.IH)
next
  case SCVIn
  show ?case by (rule ri_sc.SCVIn, rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4), rule SCVIn.IH)
next
  case SCNGuard
  show ?case by (rule ri_sc.SCNGuard, rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3), rule SCNGuard.IH)
next
  case SCVGuard
  show ?case by (rule ri_sc.SCVGuard, rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3), rule SCVGuard.IH)
qed

lemma ri_sc_route_exists:
  assumes h: "ri_sc G T P Q"
  shows "\<exists>c m. ri_sc_route G T P Q c m"
  using h
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCRef, rule SCRef.hyps)
next
  case SCSym
  show ?case using SCSym.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCSym, assumption)
next
  case SCTrans
  show ?case using SCTrans.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCTrans, assumption, assumption)
next
  case SCParUnit
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCParUnit, rule SCParUnit.hyps(1), rule SCParUnit.hyps(2))
next
  case SCParComm
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCParComm, rule SCParComm.hyps(1), rule SCParComm.hyps(2))
next
  case SCParAssoc
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCParAssoc, rule SCParAssoc.hyps(1), rule SCParAssoc.hyps(2))
next
  case SCNewUnit
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCNewUnit, rule SCNewUnit.hyps(1), rule SCNewUnit.hyps(2), rule SCNewUnit.hyps(3))
next
  case SCNewComm
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCNewComm, rule SCNewComm.hyps(1), rule SCNewComm.hyps(2), rule SCNewComm.hyps(3), rule SCNewComm.hyps(4), rule SCNewComm.hyps(5))
next
  case SCExtr
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCExtr, rule SCExtr.hyps(1), rule SCExtr.hyps(2), rule SCExtr.hyps(3), rule SCExtr.hyps(4))
next
  case SCAlgOut
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCAlgOut, rule SCAlgOut.hyps(1), rule SCAlgOut.hyps(2), rule SCAlgOut.hyps(3), rule SCAlgOut.hyps(4))
next
  case SCAlgNGuard
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCAlgNGuard, rule SCAlgNGuard.hyps(1), rule SCAlgNGuard.hyps(2), rule SCAlgNGuard.hyps(3))
next
  case SCAlgVGuard
  show ?case
    by (rule exI, rule exI, rule ri_sc_route.SCAlgVGuard, rule SCAlgVGuard.hyps(1), rule SCAlgVGuard.hyps(2), rule SCAlgVGuard.hyps(3))
next
  case SCPar
  show ?case using SCPar.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCPar, assumption, assumption)
next
  case SCRep
  show ?case using SCRep.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCRep, assumption)
next
  case SCNew
  show ?case using SCNew.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCNew, rule SCNew.hyps(1), rule SCNew.hyps(2), rule SCNew.hyps(3), assumption)
next
  case SCNIn
  show ?case using SCNIn.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCNIn, rule SCNIn.hyps(1), rule SCNIn.hyps(2), rule SCNIn.hyps(3), rule SCNIn.hyps(4), assumption)
next
  case SCVIn
  show ?case using SCVIn.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCVIn, rule SCVIn.hyps(1), rule SCVIn.hyps(2), rule SCVIn.hyps(3), rule SCVIn.hyps(4), assumption)
next
  case SCNGuard
  show ?case using SCNGuard.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCNGuard, rule SCNGuard.hyps(1), rule SCNGuard.hyps(2), rule SCNGuard.hyps(3), assumption)
next
  case SCVGuard
  show ?case using SCVGuard.IH
    by (elim exE) (rule exI, rule exI, rule ri_sc_route.SCVGuard, rule SCVGuard.hyps(1), rule SCVGuard.hyps(2), rule SCVGuard.hyps(3), assumption)
qed

lemma ri_sc_route_iff:
  "ri_sc G T P Q \<longleftrightarrow> (\<exists>c m. ri_sc_route G T P Q c m)"
proof (rule iffI)
  assume h: "ri_sc G T P Q"
  show "\<exists>c m. ri_sc_route G T P Q c m" by (rule ri_sc_route_exists, rule h)
next
  assume h: "\<exists>c m. ri_sc_route G T P Q c m"
  from h obtain c m where h': "ri_sc_route G T P Q c m" by (elim exE)
  show "ri_sc G T P Q" by (rule ri_sc_route_forget, rule h')
qed

end
