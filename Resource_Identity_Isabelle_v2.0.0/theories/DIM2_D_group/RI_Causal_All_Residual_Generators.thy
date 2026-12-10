theory RI_Causal_All_Residual_Generators
  imports RI_Causal_All_Cut
begin

section \<open>Causal All Cuts\<close>

(* Source theory: RI_Causal_All_Cuts (v1.1.0). Original body follows. *)

inductive ri_all_cuts :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> ri_boundary_path list \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  BCNil: "ri_proc_wf G T P \<Longrightarrow> ri_all_cuts G T P [] P"
| BCCons: "ri_all_cut G T P i Q \<Longrightarrow> ri_all_cuts G T Q ps R \<Longrightarrow>
    ri_all_cuts G T P (i # ps) R"

lemma ri_all_cuts_typed:
  assumes h: "ri_all_cuts G T P ps Q"
  shows "ri_proc_wf G T Q"
  using h
proof (induction rule: ri_all_cuts.induct)
  case BCNil
  show ?case by (rule BCNil.hyps)
next
  case BCCons
  show ?case by (rule BCCons.IH)
qed

lemma ri_all_cuts_source:
  assumes h: "ri_all_cuts G T P ps Q"
  shows "ri_proc_wf G T P"
  using h
proof (induction rule: ri_all_cuts.induct)
  case BCNil
  show ?case by (rule BCNil.hyps)
next
  case BCCons
  show ?case by (rule ri_all_cut_source[OF BCCons.hyps(1)])
qed

lemma ri_all_cuts_positions:
  assumes h: "ri_all_cuts G T P ps Q"
  shows "ri_all_positions Q = ri_all_positions P - set ps"
  using h
proof (induction rule: ri_all_cuts.induct)
  case BCNil
  show ?case by simp
next
  case (BCCons G T P i Q ps R)
  note cut = ri_all_cut_positions[OF BCCons.hyps(1)]
  show ?case unfolding BCCons.IH cut by auto
qed

lemma ri_all_cuts_support:
  assumes h: "ri_all_cuts G T P ps Q"
  shows "supp Q \<subseteq> supp P"
  using h
proof (induction rule: ri_all_cuts.induct)
  case BCNil
  show ?case by (rule subset_refl)
next
  case BCCons
  show ?case by (rule subset_trans, rule BCCons.IH, rule ri_all_cut_support[OF BCCons.hyps(1)])
qed

lemma ri_all_cuts_total:
  assumes wf: "ri_proc_wf G T P" and dis: "distinct ps" and sub: "set ps \<subseteq> ri_all_positions P"
  shows "\<exists>Q. ri_all_cuts G T P ps Q"
  using wf dis sub
proof (induction ps arbitrary: P)
  case Nil
  show ?case by (rule exI[where x=P], rule ri_all_cuts.BCNil, rule Nil.prems(1))
next
  case (Cons i ps)
  have pos: "i \<in> ri_all_positions P" using Cons.prems(3) by auto
  obtain Q where cut: "ri_all_cut G T P i Q" using ri_all_cut_exists[OF Cons.prems(1) pos] by (elim exE)
  have wf: "ri_proc_wf G T Q" by (rule ri_all_cut_typed[OF cut])
  have di_tail: "distinct ps" using Cons.prems(2) by simp
  have no: "i \<notin> set ps" using Cons.prems(2) by simp
  have sub: "set ps \<subseteq> ri_all_positions P" using Cons.prems(3) by auto
  have sub': "set ps \<subseteq> ri_all_positions Q" unfolding ri_all_cut_positions[OF cut] using sub no by auto
  obtain R where tail: "ri_all_cuts G T Q ps R" using Cons.IH[OF wf di_tail sub'] by (elim exE)
  show ?case by (rule exI[where x=R], rule ri_all_cuts.BCCons[OF cut tail])
qed

lemma ri_all_cuts_nil_inv:
  assumes h: "ri_all_cuts G T P [] Q"
  shows "P = Q"
  using h by (cases rule: ri_all_cuts.cases) simp_all

lemma ri_all_cuts_cons_inv:
  assumes h: "ri_all_cuts G T P (i # ps) R"
  shows "\<exists>Q. ri_all_cut G T P i Q \<and> ri_all_cuts G T Q ps R"
  using h by (cases rule: ri_all_cuts.cases) auto

lemma ri_all_cuts_unique:
  assumes h: "ri_all_cuts G T P ps Q" and k: "ri_all_cuts H U P ps R"
  shows "Q = R"
  using h k
proof (induction arbitrary: R rule: ri_all_cuts.induct)
  case BCNil
  show ?case by (rule ri_all_cuts_nil_inv[OF BCNil.prems])
next
  case (BCCons G T P i Q ps S)
  obtain B where c: "ri_all_cut H U P i B" and r: "ri_all_cuts H U B ps R"
    using ri_all_cuts_cons_inv[OF BCCons.prems] by (elim exE conjE)
  have same: "B = Q" by (rule ri_all_cut_unique[OF c BCCons.hyps(1)])
  have r': "ri_all_cuts H U Q ps R" by (fact r[unfolded same])
  show ?case by (rule BCCons.IH[OF r'])
qed

lemma ri_all_cuts_exists_unique:
  assumes wf: "ri_proc_wf G T P" and di: "distinct ps" and sub: "set ps \<subseteq> ri_all_positions P"
  shows "\<exists>!Q. ri_all_cuts G T P ps Q"
proof -
  obtain Q where q: "ri_all_cuts G T P ps Q" using ri_all_cuts_total[OF wf di sub] by (elim exE)
  show ?thesis
  proof (rule ex1I[where a=Q])
    show "ri_all_cuts G T P ps Q" by (rule q)
    fix R assume r: "ri_all_cuts G T P ps R"
    show "R = Q" by (rule ri_all_cuts_unique[OF r q])
  qed
qed



section \<open>Causal All Routes\<close>

(* Source theory: RI_Causal_All_Routes (v1.1.0). Original body follows. *)

text \<open>Same original nineteen rules, same certificate datatype;
  only the route component now includes all seven active prefix kinds.
  The correspondence theorems below establish conservativity in both
  directions, with the identical certificate retained.\<close>
inductive ri_all_sc_route :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_sc_record \<Rightarrow> ri_boundary_route \<Rightarrow> bool" where
  SCRef: "ri_proc_wf G T P \<Longrightarrow>
    ri_all_sc_route G T P P (RIBCRef G T P) (ri_route_id (ri_all_positions P))"
| SCSym: "ri_all_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_all_sc_route G T Q P (RIBCSym c1) (converse m1)"
| SCTrans: "ri_all_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_all_sc_route G T Q R c2 m2 \<Longrightarrow>
    ri_all_sc_route G T P R (RIBCTrans c1 c2) (ri_route_comp m1 m2)"
| SCParUnit: "ri_proc_wf G T (RIPPar P RIPZero) \<Longrightarrow>
    ri_proc_wf G T P \<Longrightarrow>
    ri_all_sc_route G T (RIPPar P RIPZero) P (RIBCParUnit G T P) (ri_route_prefix [RIBLeft] [] (ri_route_id (ri_all_positions P)))"
| SCParComm: "ri_proc_wf G T (RIPPar P Q) \<Longrightarrow>
    ri_proc_wf G T (RIPPar Q P) \<Longrightarrow>
    ri_all_sc_route G T (RIPPar P Q) (RIPPar Q P) (RIBCParComm G T P Q) ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> (ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q))))"
| SCParAssoc: "ri_proc_wf G T (RIPPar (RIPPar P Q) R) \<Longrightarrow>
    ri_proc_wf G T (RIPPar P (RIPPar Q R)) \<Longrightarrow>
    ri_all_sc_route G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R)) (RIBCParAssoc G T P Q R) ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> (ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))"
| SCNewUnit: "n \<notin> dom G \<Longrightarrow>
    ri_proc_wf G T (RIPNew n K RIPZero) \<Longrightarrow>
    ri_proc_wf G T RIPZero \<Longrightarrow>
    ri_all_sc_route G T (RIPNew n K RIPZero) RIPZero (RIBCNewUnit G T n K) ({})"
| SCNewComm: "a \<notin> dom G \<Longrightarrow>
    b \<notin> dom G \<Longrightarrow>
    a \<noteq> b \<Longrightarrow>
    ri_proc_wf G T (RIPNew a K (RIPNew b L P)) \<Longrightarrow>
    ri_proc_wf G T (RIPNew b L (RIPNew a K P)) \<Longrightarrow>
    ri_all_sc_route G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P)) (RIBCNewComm G T a b K L P) (ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_all_positions P)))"
| SCExtr: "a \<notin> dom G \<Longrightarrow>
    a \<notin> ri_proc_names P \<Longrightarrow>
    ri_proc_wf G T (RIPNew a K (RIPPar P Q)) \<Longrightarrow>
    ri_proc_wf G T (RIPPar P (RIPNew a K Q)) \<Longrightarrow>
    ri_all_sc_route G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q)) (RIBCExtr G T a K P Q) ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> (ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q))))"
| SCAlgOut: "G a = Some (RIValueKind D) \<Longrightarrow>
    ri_value_eq T D v w \<Longrightarrow>
    ri_proc_wf G T (RIPVOut a v) \<Longrightarrow>
    ri_proc_wf G T (RIPVOut a w) \<Longrightarrow>
    ri_all_sc_route G T (RIPVOut a v) (RIPVOut a w) (RIBCAlgOut G T a D v w) (ri_route_id {[]})"
| SCAlgNGuard: "ri_ncond_eq G c d \<Longrightarrow>
    ri_proc_wf G T (RIPNGuard c P) \<Longrightarrow>
    ri_proc_wf G T (RIPNGuard d P) \<Longrightarrow>
    ri_all_sc_route G T (RIPNGuard c P) (RIPNGuard d P) (RIBCAlgNGuard G T c d P) (ri_route_id {[]})"
| SCAlgVGuard: "ri_vcond_eq T c d \<Longrightarrow>
    ri_proc_wf G T (RIPVGuard c P) \<Longrightarrow>
    ri_proc_wf G T (RIPVGuard d P) \<Longrightarrow>
    ri_all_sc_route G T (RIPVGuard c P) (RIPVGuard d P) (RIBCAlgVGuard G T c d P) (ri_route_id {[]})"
| SCPar: "ri_all_sc_route G T P P' c1 m1 \<Longrightarrow>
    ri_all_sc_route G T Q Q' c2 m2 \<Longrightarrow>
    ri_all_sc_route G T (RIPPar P Q) (RIPPar P' Q') (RIBCPar c1 c2) ((ri_route_prefix [RIBLeft] [RIBLeft] (m1)) \<union> (ri_route_prefix [RIBRight] [RIBRight] (m2)))"
| SCRep: "ri_all_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_all_sc_route G T (RIPRep P) (RIPRep Q) (RIBCRep c1) (ri_route_id {[]})"
| SCNew: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    a \<notin> dom G \<Longrightarrow>
    ri_all_sc_route (G(a := Some K)) T P Q c1 m1 \<Longrightarrow>
    ri_all_sc_route G T (RIPNew a K P) (RIPNew a K Q) (RIBCNew G T a K c1) (ri_route_prefix [RIBBody] [RIBBody] (m1))"
| SCNIn: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    G a = Some RINameKind \<Longrightarrow>
    n \<notin> dom G \<Longrightarrow>
    ri_all_sc_route (G(n := Some K)) T P Q c1 m1 \<Longrightarrow>
    ri_all_sc_route G T (RIPNIn a n K P) (RIPNIn a n K Q) (RIBCNIn G T a n K c1) (ri_route_id {[]})"
| SCVIn: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    ri_input_dim G e D \<Longrightarrow>
    x \<notin> dom T \<Longrightarrow>
    ri_all_sc_route G (T(x := Some D)) P Q c1 m1 \<Longrightarrow>
    ri_all_sc_route G T (RIPVIn e x P) (RIPVIn e x Q) (RIBCVIn G T e D x c1) (ri_route_id {[]})"
| SCNGuard: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    ri_ncond_wf G c \<Longrightarrow>
    ri_all_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_all_sc_route G T (RIPNGuard c P) (RIPNGuard c Q) (RIBCNGuard G T c c1) (ri_route_id {[]})"
| SCVGuard: "finite (dom G) \<Longrightarrow>
    finite (dom T) \<Longrightarrow>
    ri_vcond_wf T c \<Longrightarrow>
    ri_all_sc_route G T P Q c1 m1 \<Longrightarrow>
    ri_all_sc_route G T (RIPVGuard c P) (RIPVGuard c Q) (RIBCVGuard G T c c1) (ri_route_id {[]})"


lemma ri_all_sc_route_lift:
  assumes h: "ri_sc_route G T P Q c M"
  shows "\<exists>N. ri_all_sc_route G T P Q c N"
  using h
proof (induction rule: ri_sc_route.induct)
  case SCRef
  show ?case by (rule exI, rule ri_all_sc_route.SCRef, fact SCRef.hyps)
next
  case SCSym
  show ?case using SCSym.IH
    by (elim exE) (rule exI, rule ri_all_sc_route.SCSym, assumption)
next
  case SCTrans
  show ?case using SCTrans.IH(1) SCTrans.IH(2)
    by (elim exE) (rule exI, rule ri_all_sc_route.SCTrans, assumption, assumption)
next
  case SCParUnit
  show ?case by (rule exI, rule ri_all_sc_route.SCParUnit, fact SCParUnit.hyps(1), fact SCParUnit.hyps(2))
next
  case SCParComm
  show ?case by (rule exI, rule ri_all_sc_route.SCParComm, fact SCParComm.hyps(1), fact SCParComm.hyps(2))
next
  case SCParAssoc
  show ?case by (rule exI, rule ri_all_sc_route.SCParAssoc, fact SCParAssoc.hyps(1), fact SCParAssoc.hyps(2))
next
  case SCNewUnit
  show ?case by (rule exI, rule ri_all_sc_route.SCNewUnit, fact SCNewUnit.hyps(1), fact SCNewUnit.hyps(2), fact SCNewUnit.hyps(3))
next
  case SCNewComm
  show ?case by (rule exI, rule ri_all_sc_route.SCNewComm, fact SCNewComm.hyps(1), fact SCNewComm.hyps(2), fact SCNewComm.hyps(3), fact SCNewComm.hyps(4), fact SCNewComm.hyps(5))
next
  case SCExtr
  show ?case by (rule exI, rule ri_all_sc_route.SCExtr, fact SCExtr.hyps(1), fact SCExtr.hyps(2), fact SCExtr.hyps(3), fact SCExtr.hyps(4))
next
  case SCAlgOut
  show ?case by (rule exI, rule ri_all_sc_route.SCAlgOut, fact SCAlgOut.hyps(1), fact SCAlgOut.hyps(2), fact SCAlgOut.hyps(3), fact SCAlgOut.hyps(4))
next
  case SCAlgNGuard
  show ?case by (rule exI, rule ri_all_sc_route.SCAlgNGuard, fact SCAlgNGuard.hyps(1), fact SCAlgNGuard.hyps(2), fact SCAlgNGuard.hyps(3))
next
  case SCAlgVGuard
  show ?case by (rule exI, rule ri_all_sc_route.SCAlgVGuard, fact SCAlgVGuard.hyps(1), fact SCAlgVGuard.hyps(2), fact SCAlgVGuard.hyps(3))
next
  case SCPar
  show ?case using SCPar.IH(1) SCPar.IH(2)
    by (elim exE) (rule exI, rule ri_all_sc_route.SCPar, assumption, assumption)
next
  case SCRep
  show ?case using SCRep.IH
    by (elim exE) (rule exI, rule ri_all_sc_route.SCRep, assumption)
next
  case (SCNew G T a K P Q c1 m1)
  from SCNew.IH obtain N where inner: "ri_all_sc_route (G(a := Some K)) T P Q c1 N"
    by (elim exE)
  have outer: "ri_all_sc_route G T (RIPNew a K P) (RIPNew a K Q) (RIBCNew G T a K c1)
      (ri_route_prefix [RIBBody] [RIBBody] N)"
    by (rule ri_all_sc_route.SCNew, fact SCNew.hyps(1), fact SCNew.hyps(2), fact SCNew.hyps(3), fact inner)
  show ?case by (rule exI, fact outer)
next
  case (SCNIn G T a n K P Q c1 m1)
  from SCNIn.IH obtain N where inner: "ri_all_sc_route (G(n := Some K)) T P Q c1 N"
    by (elim exE)
  have outer: "ri_all_sc_route G T (RIPNIn a n K P) (RIPNIn a n K Q) (RIBCNIn G T a n K c1)
      (ri_route_id {[]})"
    by (rule ri_all_sc_route.SCNIn, fact SCNIn.hyps(1), fact SCNIn.hyps(2), fact SCNIn.hyps(3), fact SCNIn.hyps(4), fact inner)
  show ?case by (rule exI, fact outer)
next
  case (SCVIn G T e D x P Q c1 m1)
  from SCVIn.IH obtain N where inner: "ri_all_sc_route G (T(x := Some D)) P Q c1 N"
    by (elim exE)
  have outer: "ri_all_sc_route G T (RIPVIn e x P) (RIPVIn e x Q) (RIBCVIn G T e D x c1)
      (ri_route_id {[]})"
    by (rule ri_all_sc_route.SCVIn, fact SCVIn.hyps(1), fact SCVIn.hyps(2), fact SCVIn.hyps(3), fact SCVIn.hyps(4), fact inner)
  show ?case by (rule exI, fact outer)
next
  case (SCNGuard G T c P Q c1 m1)
  from SCNGuard.IH obtain N where inner: "ri_all_sc_route G T P Q c1 N"
    by (elim exE)
  have outer: "ri_all_sc_route G T (RIPNGuard c P) (RIPNGuard c Q) (RIBCNGuard G T c c1)
      (ri_route_id {[]})"
    by (rule ri_all_sc_route.SCNGuard, fact SCNGuard.hyps(1), fact SCNGuard.hyps(2), fact SCNGuard.hyps(3), fact inner)
  show ?case by (rule exI, fact outer)
next
  case (SCVGuard G T c P Q c1 m1)
  from SCVGuard.IH obtain N where inner: "ri_all_sc_route G T P Q c1 N"
    by (elim exE)
  have outer: "ri_all_sc_route G T (RIPVGuard c P) (RIPVGuard c Q) (RIBCVGuard G T c c1)
      (ri_route_id {[]})"
    by (rule ri_all_sc_route.SCVGuard, fact SCVGuard.hyps(1), fact SCVGuard.hyps(2), fact SCVGuard.hyps(3), fact inner)
  show ?case by (rule exI, fact outer)
qed

lemma ri_all_sc_route_original:
  assumes h: "ri_all_sc_route G T P Q c M"
  shows "\<exists>N. ri_sc_route G T P Q c N"
  using h
proof (induction rule: ri_all_sc_route.induct)
  case SCRef
  show ?case by (rule exI, rule ri_sc_route.SCRef, fact SCRef.hyps)
next
  case SCSym
  show ?case using SCSym.IH
    by (elim exE) (rule exI, rule ri_sc_route.SCSym, assumption)
next
  case SCTrans
  show ?case using SCTrans.IH(1) SCTrans.IH(2)
    by (elim exE) (rule exI, rule ri_sc_route.SCTrans, assumption, assumption)
next
  case SCParUnit
  show ?case by (rule exI, rule ri_sc_route.SCParUnit, fact SCParUnit.hyps(1), fact SCParUnit.hyps(2))
next
  case SCParComm
  show ?case by (rule exI, rule ri_sc_route.SCParComm, fact SCParComm.hyps(1), fact SCParComm.hyps(2))
next
  case SCParAssoc
  show ?case by (rule exI, rule ri_sc_route.SCParAssoc, fact SCParAssoc.hyps(1), fact SCParAssoc.hyps(2))
next
  case SCNewUnit
  show ?case by (rule exI, rule ri_sc_route.SCNewUnit, fact SCNewUnit.hyps(1), fact SCNewUnit.hyps(2), fact SCNewUnit.hyps(3))
next
  case SCNewComm
  show ?case by (rule exI, rule ri_sc_route.SCNewComm, fact SCNewComm.hyps(1), fact SCNewComm.hyps(2), fact SCNewComm.hyps(3), fact SCNewComm.hyps(4), fact SCNewComm.hyps(5))
next
  case SCExtr
  show ?case by (rule exI, rule ri_sc_route.SCExtr, fact SCExtr.hyps(1), fact SCExtr.hyps(2), fact SCExtr.hyps(3), fact SCExtr.hyps(4))
next
  case SCAlgOut
  show ?case by (rule exI, rule ri_sc_route.SCAlgOut, fact SCAlgOut.hyps(1), fact SCAlgOut.hyps(2), fact SCAlgOut.hyps(3), fact SCAlgOut.hyps(4))
next
  case SCAlgNGuard
  show ?case by (rule exI, rule ri_sc_route.SCAlgNGuard, fact SCAlgNGuard.hyps(1), fact SCAlgNGuard.hyps(2), fact SCAlgNGuard.hyps(3))
next
  case SCAlgVGuard
  show ?case by (rule exI, rule ri_sc_route.SCAlgVGuard, fact SCAlgVGuard.hyps(1), fact SCAlgVGuard.hyps(2), fact SCAlgVGuard.hyps(3))
next
  case SCPar
  show ?case using SCPar.IH(1) SCPar.IH(2)
    by (elim exE) (rule exI, rule ri_sc_route.SCPar, assumption, assumption)
next
  case SCRep
  show ?case using SCRep.IH
    by (elim exE) (rule exI, rule ri_sc_route.SCRep, assumption)
next
  case (SCNew G T a K P Q c1 m1)
  from SCNew.IH obtain N where inner: "ri_sc_route (G(a := Some K)) T P Q c1 N"
    by (elim exE)
  have outer: "ri_sc_route G T (RIPNew a K P) (RIPNew a K Q) (RIBCNew G T a K c1)
      (ri_route_prefix [RIBBody] [RIBBody] N)"
    by (rule ri_sc_route.SCNew, fact SCNew.hyps(1), fact SCNew.hyps(2), fact SCNew.hyps(3), fact inner)
  show ?case by (rule exI, fact outer)
next
  case (SCNIn G T a n K P Q c1 m1)
  from SCNIn.IH obtain N where inner: "ri_sc_route (G(n := Some K)) T P Q c1 N"
    by (elim exE)
  have outer: "ri_sc_route G T (RIPNIn a n K P) (RIPNIn a n K Q) (RIBCNIn G T a n K c1)
      ({})"
    by (rule ri_sc_route.SCNIn, fact SCNIn.hyps(1), fact SCNIn.hyps(2), fact SCNIn.hyps(3), fact SCNIn.hyps(4), fact inner)
  show ?case by (rule exI, fact outer)
next
  case (SCVIn G T e D x P Q c1 m1)
  from SCVIn.IH obtain N where inner: "ri_sc_route G (T(x := Some D)) P Q c1 N"
    by (elim exE)
  have outer: "ri_sc_route G T (RIPVIn e x P) (RIPVIn e x Q) (RIBCVIn G T e D x c1)
      ({})"
    by (rule ri_sc_route.SCVIn, fact SCVIn.hyps(1), fact SCVIn.hyps(2), fact SCVIn.hyps(3), fact SCVIn.hyps(4), fact inner)
  show ?case by (rule exI, fact outer)
next
  case (SCNGuard G T c P Q c1 m1)
  from SCNGuard.IH obtain N where inner: "ri_sc_route G T P Q c1 N"
    by (elim exE)
  have outer: "ri_sc_route G T (RIPNGuard c P) (RIPNGuard c Q) (RIBCNGuard G T c c1)
      ({})"
    by (rule ri_sc_route.SCNGuard, fact SCNGuard.hyps(1), fact SCNGuard.hyps(2), fact SCNGuard.hyps(3), fact inner)
  show ?case by (rule exI, fact outer)
next
  case (SCVGuard G T c P Q c1 m1)
  from SCVGuard.IH obtain N where inner: "ri_sc_route G T P Q c1 N"
    by (elim exE)
  have outer: "ri_sc_route G T (RIPVGuard c P) (RIPVGuard c Q) (RIBCVGuard G T c c1)
      ({})"
    by (rule ri_sc_route.SCVGuard, fact SCVGuard.hyps(1), fact SCVGuard.hyps(2), fact SCVGuard.hyps(3), fact inner)
  show ?case by (rule exI, fact outer)
qed

lemma ri_all_sc_route_forget:
  assumes h: "ri_all_sc_route G T P Q c M"
  shows "ri_sc G T P Q"
proof -
  from ri_all_sc_route_original[OF h] obtain N where sc: "ri_sc_route G T P Q c N" by (elim exE)
  show ?thesis by (rule ri_sc_route_forget, fact sc)
qed

lemma ri_all_sc_route_bij:
  assumes h: "ri_all_sc_route G T P Q c M"
  shows "ri_route_bij (ri_all_positions P) (ri_all_positions Q) M"
  using h
proof (induction rule: ri_all_sc_route.induct)
  case SCRef
  show ?case by (rule ri_route_id_bij)
next
  case SCSym
  show ?case by (rule ri_route_converse_bij, fact SCSym.IH)
next
  case SCTrans
  show ?case by (rule ri_route_comp_bij, fact SCTrans.IH(1), fact SCTrans.IH(2))
next
  case SCParUnit
  show ?case
    by (simp only: ri_all_positions_par ri_all_positions_zero ri_path_prefix_empty Un_empty_right,
        rule ri_route_prefix_bij[OF ri_route_id_bij, where ys="[]", unfolded ri_path_prefix_nil])
next
  case SCParComm
  show ?case unfolding ri_all_positions_par by (rule ri_route_comm_bij)
next
  case SCParAssoc
  show ?case by (simp only: ri_all_positions_par ri_path_prefix_union ri_path_prefix_append append_Cons append_Nil,
        rule ri_route_assoc_bij)
next
  case SCNewUnit
  show ?case unfolding ri_all_positions_new ri_all_positions_zero ri_path_prefix_empty by (rule ri_route_empty_bij)
next
  case SCNewComm
  show ?case by (simp only: ri_all_positions_new ri_path_prefix_append append_Cons append_Nil,
        rule ri_route_prefix_bij, rule ri_route_id_bij)
next
  case SCExtr
  show ?case by (simp only: ri_all_positions_par ri_all_positions_new ri_path_prefix_union ri_path_prefix_append append_Cons append_Nil,
        rule ri_route_extr_bij)
next
  case SCAlgOut
  show ?case unfolding ri_all_positions_vout by (rule ri_route_id_bij)
next
  case SCAlgNGuard
  show ?case unfolding ri_all_positions_nguard by (rule ri_route_id_bij)
next
  case SCAlgVGuard
  show ?case unfolding ri_all_positions_vguard by (rule ri_route_id_bij)
next
  case SCPar
  show ?case unfolding ri_all_positions_par by (rule ri_route_parallel_bij, fact SCPar.IH(1), fact SCPar.IH(2))
next
  case SCRep
  show ?case unfolding ri_all_positions_rep by (rule ri_route_id_bij)
next
  case SCNew
  show ?case unfolding ri_all_positions_new by (rule ri_route_prefix_bij, fact SCNew.IH)
next
  case SCNIn
  show ?case unfolding ri_all_positions_nin by (rule ri_route_id_bij)
next
  case SCVIn
  show ?case unfolding ri_all_positions_vin by (rule ri_route_id_bij)
next
  case SCNGuard
  show ?case unfolding ri_all_positions_nguard by (rule ri_route_id_bij)
next
  case SCVGuard
  show ?case unfolding ri_all_positions_vguard by (rule ri_route_id_bij)
qed

text \<open>Monotonicity is applied before exposing the images in the route
  definitions. In particular the three branches of associativity and
  the two branches of extrusion retain their respective source sets.\<close>
lemma ri_all_route_id_mono:
  assumes h: "A \<subseteq> B"
  shows "ri_route_id A \<subseteq> ri_route_id B"
  using h unfolding ri_route_id_def by blast

lemma ri_all_route_prefix_mono:
  assumes h: "M \<subseteq> N"
  shows "ri_route_prefix xs ys M \<subseteq> ri_route_prefix xs ys N"
  unfolding ri_route_prefix_def by (rule image_mono, fact h)

lemma ri_all_route_comp_mono:
  assumes l: "M \<subseteq> M'" and r: "N \<subseteq> N'"
  shows "ri_route_comp M N \<subseteq> ri_route_comp M' N'"
  using l r unfolding ri_route_comp_def by blast

lemma ri_all_route_converse_mono:
  assumes h: "M \<subseteq> N"
  shows "converse M \<subseteq> converse N"
  using h by blast

lemma ri_all_prefix_positions_sub:
  "ri_prefix_positions t P \<subseteq> ri_all_positions P"
proof (rule subsetI)
  fix i assume at: "i \<in> ri_prefix_positions t P"
  show "i \<in> ri_all_positions P"
    unfolding ri_all_positions_member by (rule exI[where x=t], fact at)
qed

lemma ri_all_route_prefix_id_mono:
  "ri_route_prefix xs ys (ri_route_id (ri_prefix_positions t P))
    \<subseteq> ri_route_prefix xs ys (ri_route_id (ri_all_positions P))"
  by (rule ri_all_route_prefix_mono, rule ri_all_route_id_mono,
      rule ri_all_prefix_positions_sub)

lemma ri_all_sc_route_contains:
  assumes h: "ri_all_sc_route G T P Q c M"
  shows "ri_prefix_route t c \<subseteq> M"
  using h
proof (induction rule: ri_all_sc_route.induct)
  case SCRef
  show ?case unfolding ri_prefix_route.simps
    by (rule ri_all_route_id_mono, rule ri_all_prefix_positions_sub)
next
  case SCSym
  show ?case unfolding ri_prefix_route.simps
    by (rule ri_all_route_converse_mono, fact SCSym.IH)
next
  case SCTrans
  show ?case unfolding ri_prefix_route.simps
    by (rule ri_all_route_comp_mono, fact SCTrans.IH(1), fact SCTrans.IH(2))
next
  case SCParUnit
  show ?case unfolding ri_prefix_route.simps by (rule ri_all_route_prefix_id_mono)
next
  case SCParComm
  show ?case unfolding ri_prefix_route.simps
    by (rule Un_mono, rule ri_all_route_prefix_id_mono, rule ri_all_route_prefix_id_mono)
next
  case SCParAssoc
  show ?case unfolding ri_prefix_route.simps
    by (rule Un_mono, rule ri_all_route_prefix_id_mono, rule Un_mono,
        rule ri_all_route_prefix_id_mono, rule ri_all_route_prefix_id_mono)
next
  case SCNewUnit
  show ?case unfolding ri_prefix_route.simps by (rule subset_refl)
next
  case SCNewComm
  show ?case unfolding ri_prefix_route.simps by (rule ri_all_route_prefix_id_mono)
next
  case SCExtr
  show ?case unfolding ri_prefix_route.simps
    by (rule Un_mono, rule ri_all_route_prefix_id_mono, rule ri_all_route_prefix_id_mono)
next
  case SCAlgOut
  show ?case by (simp only: ri_prefix_route.simps, rule ri_all_route_id_mono, simp split: if_splits)
next
  case SCAlgNGuard
  show ?case by (simp only: ri_prefix_route.simps, rule ri_all_route_id_mono, simp split: if_splits)
next
  case SCAlgVGuard
  show ?case by (simp only: ri_prefix_route.simps, rule ri_all_route_id_mono, simp split: if_splits)
next
  case SCPar
  show ?case unfolding ri_prefix_route.simps
    by (rule Un_mono, rule ri_all_route_prefix_mono, fact SCPar.IH(1),
        rule ri_all_route_prefix_mono, fact SCPar.IH(2))
next
  case SCRep
  show ?case by (simp only: ri_prefix_route.simps, rule ri_all_route_id_mono, simp split: if_splits)
next
  case SCNew
  show ?case unfolding ri_prefix_route.simps
    by (rule ri_all_route_prefix_mono, fact SCNew.IH)
next
  case SCNIn
  show ?case by (simp only: ri_prefix_route.simps, rule ri_all_route_id_mono, simp split: if_splits)
next
  case SCVIn
  show ?case by (simp only: ri_prefix_route.simps, rule ri_all_route_id_mono, simp split: if_splits)
next
  case SCNGuard
  show ?case by (simp only: ri_prefix_route.simps, rule ri_all_route_id_mono, simp split: if_splits)
next
  case SCVGuard
  show ?case by (simp only: ri_prefix_route.simps, rule ri_all_route_id_mono, simp split: if_splits)
qed

lemma ri_all_sc_route_exact:
  assumes h: "ri_all_sc_route G T P Q c M"
  shows "M = (\<Union>t. ri_prefix_route t c)"
proof (rule equalityI)
  from ri_all_sc_route_original[OF h] obtain N where old: "ri_sc_route G T P Q c N" by (elim exE)
  note parts = ri_route_bij_parts[OF ri_all_sc_route_bij[OF h]]
  show "M \<subseteq> (\<Union>t. ri_prefix_route t c)"
  proof (rule subsetI)
    fix e assume mem: "e \<in> M"
    obtain i j where pair: "e = (i,j)" by (cases e) simp
    have ij: "(i,j) \<in> M" by (fact mem[unfolded pair])
    have pos: "i \<in> ri_all_positions P" unfolding parts(1)[symmetric] by (rule DomainI, fact ij)
    from pos obtain t where ti: "i \<in> ri_prefix_positions t P" unfolding ri_all_positions_member by blast
    note tp = ri_route_bij_parts[OF ri_sc_prefix_route_bij[OF old, where t=t]]
    have dom: "i \<in> Domain (ri_prefix_route t c)" by (fact ti[folded tp(1)])
    from dom obtain j' where ij': "(i,j') \<in> ri_prefix_route t c" by (elim DomainE)
    have ijm: "(i,j') \<in> M" by (rule subsetD, rule ri_all_sc_route_contains[OF h], fact ij')
    have eq: "j' = j" by (rule ri_route_functional_at[OF parts(3) ijm ij])
    have "(i,j) \<in> ri_prefix_route t c" by (fact ij'[unfolded eq])
    thus "e \<in> (\<Union>t. ri_prefix_route t c)" unfolding pair by blast
  qed
next
  show "(\<Union>t. ri_prefix_route t c) \<subseteq> M"
    using ri_all_sc_route_contains[OF h] by blast
qed


section \<open>Causal All Residual Core\<close>

(* Source theory: RI_Causal_All_Residual_Core (v1.1.0). Original body follows. *)

definition ri_all_cut_square where
  "ri_all_cut_square G T P Q M \<longleftrightarrow>
    (\<forall>i j. (i,j) \<in> M \<longrightarrow> (\<exists>A B c.
      ri_all_cut G T P i A \<and> ri_all_cut G T Q j B \<and>
      ri_all_sc_route G T A B c (M - {(i,j)})))"

lemma ri_all_cut_squareI:
  assumes h: "\<And>i j. (i,j) \<in> M \<Longrightarrow> \<exists>A B c.
      ri_all_cut G T P i A \<and> ri_all_cut G T Q j B \<and>
      ri_all_sc_route G T A B c (M - {(i,j)})"
  shows "ri_all_cut_square G T P Q M"
  unfolding ri_all_cut_square_def by (intro allI impI, rule h)
lemma ri_all_cut_squareD:
  assumes h: "ri_all_cut_square G T P Q M" and ij: "(i,j) \<in> M"
  shows "\<exists>A B c. ri_all_cut G T P i A \<and> ri_all_cut G T Q j B \<and>
      ri_all_sc_route G T A B c (M - {(i,j)})"
  proof -
  note at = h[unfolded ri_all_cut_square_def, THEN spec[where x=i], THEN spec[where x=j]]
  show ?thesis by (rule mp[OF at ij])
qed

lemma ri_all_cut_square_empty: "ri_all_cut_square G T P Q {}"
  unfolding ri_all_cut_square_def by simp

lemma ri_all_cut_square_ref:
  assumes wf: "ri_proc_wf G T P"
  shows "ri_all_cut_square G T P P (ri_route_id (ri_all_positions P))"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ri_route_id (ri_all_positions P)"
  have pos: "i \<in> ri_all_positions P" and eq: "j = i" using ij unfolding ri_route_id_def by auto
  obtain A where cut: "ri_all_cut G T P i A" using ri_all_cut_exists[OF wf pos] by (elim exE)
  have route: "ri_all_sc_route G T A A (RIBCRef G T A) (ri_route_id (ri_all_positions A))"
    by (rule ri_all_sc_route.SCRef, rule ri_all_cut_typed[OF cut])
  have r: "ri_all_sc_route G T A A (RIBCRef G T A) (ri_route_id (ri_all_positions P) - {(i,i)})"
    by (fact route[unfolded ri_all_cut_positions[OF cut] ri_route_id_delete])
  show "\<exists>A B c. ri_all_cut G T P i A \<and> ri_all_cut G T P j B \<and>
      ri_all_sc_route G T A B c (ri_route_id (ri_all_positions P) - {(i,j)})"
    unfolding eq by (rule exI, rule exI, rule exI, rule conjI, rule cut, rule conjI, rule cut, rule r)
qed

lemma ri_all_cut_square_sym:
  assumes sq: "ri_all_cut_square G T P Q M"
  shows "ri_all_cut_square G T Q P (converse M)"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> converse M"
  have ji: "(j,i) \<in> M" by (rule converseD[OF ij])
  obtain A B c where l: "ri_all_cut G T P j A" and r: "ri_all_cut G T Q i B"
    and res: "ri_all_sc_route G T A B c (M - {(j,i)})" using ri_all_cut_squareD[OF sq ji] by (elim exE conjE)
  have out: "ri_all_sc_route G T B A (RIBCSym c) (converse M - {(i,j)})"
    using ri_all_sc_route.SCSym[OF res] by (simp only: ri_route_delete_converse)
  show "\<exists>A B c. ri_all_cut G T Q i A \<and> ri_all_cut G T P j B \<and>
    ri_all_sc_route G T A B c (converse M - {(i,j)})"
    by (rule exI, rule exI, rule exI, rule conjI, rule r, rule conjI, rule l, rule out)
qed

lemma ri_all_cut_square_trans:
  assumes l: "ri_all_sc_route G T P Q c M" and r: "ri_all_sc_route G T Q R d N"
    and sq: "ri_all_cut_square G T P Q M" "ri_all_cut_square G T Q R N"
  shows "ri_all_cut_square G T P R (ri_route_comp M N)"
proof (rule ri_all_cut_squareI)
  fix i k :: ri_boundary_path
  assume ik: "(i,k) \<in> ri_route_comp M N"
  obtain j where ij: "(i,j) \<in> M" and jk: "(j,k) \<in> N" using ik unfolding ri_route_comp_def by auto
  obtain A B c' where a: "ri_all_cut G T P i A" and b: "ri_all_cut G T Q j B"
    and first: "ri_all_sc_route G T A B c' (M - {(i,j)})" using ri_all_cut_squareD[OF sq(1) ij] by (elim exE conjE)
  obtain B' C d' where b': "ri_all_cut G T Q j B'" and cc: "ri_all_cut G T R k C"
    and second: "ri_all_sc_route G T B' C d' (N - {(j,k)})" using ri_all_cut_squareD[OF sq(2) jk] by (elim exE conjE)
  have eq: "B' = B" by (rule ri_all_cut_unique[OF b' b])
  have second': "ri_all_sc_route G T B C d' (N - {(j,k)})" by (fact second[unfolded eq])
  note mp = ri_route_bij_parts[OF ri_all_sc_route_bij[OF l]]
  note np = ri_route_bij_parts[OF ri_all_sc_route_bij[OF r]]
  note route_eq = ri_route_delete_comp[OF ij jk mp(3) mp(4) np(3) np(4)]
  have res: "ri_all_sc_route G T A C (RIBCTrans c' d') (ri_route_comp M N - {(i,k)})"
    by (fact ri_all_sc_route.SCTrans[OF first second', unfolded route_eq])
  show "\<exists>A B c. ri_all_cut G T P i A \<and> ri_all_cut G T R k B \<and>
    ri_all_sc_route G T A B c (ri_route_comp M N - {(i,k)})"
    by (rule exI, rule exI, rule exI, rule conjI, rule a, rule conjI, rule cc, rule res)
qed


section \<open>Causal All Residual Context\<close>

(* Source theory: RI_Causal_All_Residual_Context (v1.1.0). Original body follows. *)

lemma ri_all_cut_square_new:
  assumes sq: "ri_all_cut_square (G(a := Some K)) T P Q M"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "a \<notin> dom G"
  shows "ri_all_cut_square G T (RIPNew a K P) (RIPNew a K Q) (ri_route_prefix [RIBBody] [RIBBody] M)"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ri_route_prefix [RIBBody] [RIBBody] M"
  obtain u v where uv: "(u,v) \<in> M" and ix: "i = [RIBBody] @ u" and jx: "j = [RIBBody] @ v"
    using ij by (elim ri_route_prefix_pair)
  obtain A B c where l: "ri_all_cut (G(a := Some K)) T P u A"
    and r: "ri_all_cut (G(a := Some K)) T Q v B"
    and sc: "ri_all_sc_route (G(a := Some K)) T A B c (M - {(u,v)})"
    using ri_all_cut_squareD[OF sq uv] by (elim exE conjE)
  have lc: "ri_all_cut G T (RIPNew a K P) i (RIPNew a K A)"
    unfolding ix append_Cons append_Nil by (rule ri_all_cut_new[OF l fg ft fr])
  have rc: "ri_all_cut G T (RIPNew a K Q) j (RIPNew a K B)"
    unfolding jx append_Cons append_Nil by (rule ri_all_cut_new[OF r fg ft fr])
  have res: "ri_all_sc_route G T (RIPNew a K A) (RIPNew a K B) (RIBCNew G T a K c)
       (ri_route_prefix [RIBBody] [RIBBody] M - {(i,j)})"
    unfolding ix jx using ri_all_sc_route.SCNew[OF fg ft fr sc] by (simp only: ri_route_prefix_delete)
  show "\<exists>A B c. ri_all_cut G T (RIPNew a K P) i A \<and> ri_all_cut G T (RIPNew a K Q) j B \<and>
    ri_all_sc_route G T A B c (ri_route_prefix [RIBBody] [RIBBody] M - {(i,j)})"
    by (rule exI, rule exI, rule exI, rule conjI, rule lc, rule conjI, rule rc, rule res)
qed

lemma ri_all_cut_square_par:
  assumes l: "ri_all_sc_route G T P P' c M" and r: "ri_all_sc_route G T Q Q' d N"
    and sq: "ri_all_cut_square G T P P' M" "ri_all_cut_square G T Q Q' N"
  shows "ri_all_cut_square G T (RIPPar P Q) (RIPPar P' Q')
    (ri_route_prefix [RIBLeft] [RIBLeft] M \<union> ri_route_prefix [RIBRight] [RIBRight] N)"
proof (rule ri_all_cut_squareI)
  let ?M = "ri_route_prefix [RIBLeft] [RIBLeft] M"
  let ?N = "ri_route_prefix [RIBRight] [RIBRight] N"
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ?M \<union> ?N"
  note lw = ri_sc_typed[OF ri_all_sc_route_forget[OF l]]
  note rw = ri_sc_typed[OF ri_all_sc_route_forget[OF r]]
  from ij show "\<exists>A B c. ri_all_cut G T (RIPPar P Q) i A \<and> ri_all_cut G T (RIPPar P' Q') j B \<and>
    ri_all_sc_route G T A B c ((?M \<union> ?N) - {(i,j)})"
  proof (rule UnE)
    assume mem: "(i,j) \<in> ?M"
    obtain u v where uv: "(u,v) \<in> M" and ix: "i = [RIBLeft] @ u" and jx: "j = [RIBLeft] @ v"
      using mem by (elim ri_route_prefix_pair)
    obtain A B e where a: "ri_all_cut G T P u A" and b: "ri_all_cut G T P' v B"
      and sc: "ri_all_sc_route G T A B e (M - {(u,v)})" using ri_all_cut_squareD[OF sq(1) uv] by (elim exE conjE)
    have ca: "ri_all_cut G T (RIPPar P Q) i (RIPPar A Q)"
      unfolding ix append_Cons append_Nil by (rule ri_all_cut_left[OF a rw[THEN conjunct1]])
    have cb: "ri_all_cut G T (RIPPar P' Q') j (RIPPar B Q')"
      unfolding jx append_Cons append_Nil by (rule ri_all_cut_left[OF b rw[THEN conjunct2]])
    have no: "(i,j) \<notin> ?N" unfolding ix jx ri_route_prefix_def by auto
    have eq: "ri_route_prefix [RIBLeft] [RIBLeft] (M - {(u,v)}) \<union> ?N = (?M \<union> ?N) - {(i,j)}"
      using ri_route_delete_union_left[OF no] by (simp only: ri_route_prefix_delete ix jx)
    have res: "ri_all_sc_route G T (RIPPar A Q) (RIPPar B Q') (RIBCPar e d) ((?M \<union> ?N) - {(i,j)})"
      by (fact ri_all_sc_route.SCPar[OF sc r, unfolded eq])
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule ca, rule conjI, rule cb, rule res)
  next
    assume mem: "(i,j) \<in> ?N"
    obtain u v where uv: "(u,v) \<in> N" and ix: "i = [RIBRight] @ u" and jx: "j = [RIBRight] @ v"
      using mem by (elim ri_route_prefix_pair)
    obtain A B e where a: "ri_all_cut G T Q u A" and b: "ri_all_cut G T Q' v B"
      and sc: "ri_all_sc_route G T A B e (N - {(u,v)})" using ri_all_cut_squareD[OF sq(2) uv] by (elim exE conjE)
    have ca: "ri_all_cut G T (RIPPar P Q) i (RIPPar P A)"
      unfolding ix append_Cons append_Nil by (rule ri_all_cut_right[OF a lw[THEN conjunct1]])
    have cb: "ri_all_cut G T (RIPPar P' Q') j (RIPPar P' B)"
      unfolding jx append_Cons append_Nil by (rule ri_all_cut_right[OF b lw[THEN conjunct2]])
    have no: "(i,j) \<notin> ?M" unfolding ix jx ri_route_prefix_def by auto
    have eq: "?M \<union> ri_route_prefix [RIBRight] [RIBRight] (N - {(u,v)}) = (?M \<union> ?N) - {(i,j)}"
      using ri_route_delete_union_right[OF no] by (simp only: ri_route_prefix_delete ix jx)
    have res: "ri_all_sc_route G T (RIPPar P A) (RIPPar P' B) (RIBCPar c e) ((?M \<union> ?N) - {(i,j)})"
      by (fact ri_all_sc_route.SCPar[OF l sc, unfolded eq])
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule ca, rule conjI, rule cb, rule res)
  qed
qed


text \<open>All atomic generators, including the congruences below a
  guarded prefix or replication, have one active root. Erasing the
  selected root on both sides replaces it by zero; no child is exposed.\<close>
lemma ri_all_cut_square_root:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes l: "ri_proc_wf G T P" and r: "ri_proc_wf G T Q"
    and lp: "[] \<in> ri_all_positions P" and rp: "[] \<in> ri_all_positions Q"
  shows "ri_all_cut_square G T P Q (ri_route_id {[]})"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> ri_route_id {[]}"
  have ix: "i = []" and jx: "j = []" using ij unfolding ri_route_id_def by auto
  have lc: "ri_all_cut G T P [] RIPZero" by (rule ri_all_cut_root, fact l, fact lp)
  have rc: "ri_all_cut G T Q [] RIPZero" by (rule ri_all_cut_root, fact r, fact rp)
  have wf: "ri_proc_wf G T RIPZero" by (rule ri_all_cut_typed, fact lc)
  have sc: "ri_all_sc_route G T RIPZero RIPZero (RIBCRef G T RIPZero) (ri_route_id (ri_all_positions (RIPZero :: 'd ri_proc)))"
    by (rule ri_all_sc_route.SCRef, fact wf)
  have route: "ri_route_id (ri_all_positions (RIPZero :: 'd ri_proc)) = ri_route_id {[]} - {([],[])}"
    unfolding ri_all_positions_zero ri_route_id_def by auto
  have result: "ri_all_cut G T P [] RIPZero \<and> ri_all_cut G T Q [] RIPZero \<and>
    ri_all_sc_route G T RIPZero RIPZero (RIBCRef G T RIPZero) (ri_route_id {[]} - {([],[])})"
    by (rule conjI, fact lc, rule conjI, fact rc, fact sc[unfolded route])
  show "\<exists>A B d. ri_all_cut G T P i A \<and> ri_all_cut G T Q j B \<and>
    ri_all_sc_route G T A B d (ri_route_id {[]} - {(i,j)})"
    unfolding ix jx using result by blast
qed


section \<open>Causal All Residual Generators\<close>

(* Source theory: RI_Causal_All_Residual_Generators (v1.1.0). Original body follows. *)


lemma ri_all_cut_square_parunit:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wl: "ri_proc_wf G T (RIPPar P RIPZero)"
    and wr: "ri_proc_wf G T P"
  shows "ri_all_cut_square G T (RIPPar P RIPZero) P ((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_all_positions P))))"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBLeft] [] (ri_route_id (ri_all_positions P)))"
  note left_parts = ri_completion_wf_par_components[OF wl]
  show "\<exists>A B c. ri_all_cut G T (RIPPar P RIPZero) i A \<and> ri_all_cut G T P j B \<and> ri_all_sc_route G T A B c (((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_all_positions P)))) - {(i,j)})"
  proof -
    note mem = ij
    obtain u where pos: "u \<in> ri_all_positions P" and ix: "i = [RIBLeft] @ u" and jx: "j = [] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_all_cut G T P u A" using ri_all_cut_exists[OF left_parts[THEN conjunct1] pos] by (elim exE)
    have cut_r: "ri_all_cut G T P u A" by (rule ri_all_cut_retype[OF cut wr])
    have left_cut_0: "ri_all_cut G T (RIPPar P RIPZero) ([RIBLeft] @ u) (RIPPar A RIPZero)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF cut left_parts[THEN conjunct2]])
    have lcut: "ri_all_cut G T (RIPPar P RIPZero) i (RIPPar A RIPZero)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_all_cut G T P j A" unfolding jx append_Nil by (fact cut_r)
    note wla = ri_all_cut_typed[OF lcut]
    note wra = ri_all_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft] [] (ri_route_id (ri_all_positions A))) = ((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_all_positions P)))) - {(i,j)}"
      unfolding ri_all_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have res: "\<exists>c. ri_all_sc_route G T (RIPPar A RIPZero) A c (((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_all_positions P)))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_all_sc_route.SCParUnit[OF wla wra])
    from res obtain c where rr: "ri_all_sc_route G T (RIPPar A RIPZero) A c (((ri_route_prefix [RIBLeft] [] (ri_route_id (ri_all_positions P)))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed

lemma ri_all_cut_square_parcomm:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wl: "ri_proc_wf G T (RIPPar P Q)"
    and wr: "ri_proc_wf G T (RIPPar Q P)"
  shows "ri_all_cut_square G T (RIPPar P Q) (RIPPar Q P) ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q)))))"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q))))"
  note left_parts = ri_completion_wf_par_components[OF wl]
  note right_parts = ri_completion_wf_par_components[OF wr]
  from ij show "\<exists>A B c. ri_all_cut G T (RIPPar P Q) i A \<and> ri_all_cut G T (RIPPar Q P) j B \<and> ri_all_sc_route G T A B c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q))))) - {(i,j)})"
  proof (elim UnE)
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P)))"
    obtain u where pos: "u \<in> ri_all_positions P" and ix: "i = [RIBLeft] @ u" and jx: "j = [RIBRight] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_all_cut G T P u A" using ri_all_cut_exists[OF left_parts[THEN conjunct1] pos] by (elim exE)
    have cut_r: "ri_all_cut G T P u A" by (rule ri_all_cut_retype[OF cut right_parts[THEN conjunct2]])
    have left_cut_0: "ri_all_cut G T (RIPPar P Q) ([RIBLeft] @ u) (RIPPar A Q)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF cut left_parts[THEN conjunct2]])
    have right_cut_0: "ri_all_cut G T (RIPPar Q P) ([RIBRight] @ u) (RIPPar Q A)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_right[OF cut_r right_parts[THEN conjunct1]])
    have lcut: "ri_all_cut G T (RIPPar P Q) i (RIPPar A Q)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_all_cut G T (RIPPar Q P) j (RIPPar Q A)" unfolding jx by (fact right_cut_0)
    note wla = ri_all_cut_typed[OF lcut]
    note wra = ri_all_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions A))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q)))) = ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q))))) - {(i,j)}"
      unfolding ri_all_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have res: "\<exists>c. ri_all_sc_route G T (RIPPar A Q) (RIPPar Q A) c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_all_sc_route.SCParComm[OF wla wra])
    from res obtain c where rr: "ri_all_sc_route G T (RIPPar A Q) (RIPPar Q A) c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  next
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q)))"
    obtain u where pos: "u \<in> ri_all_positions Q" and ix: "i = [RIBRight] @ u" and jx: "j = [RIBLeft] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_all_cut G T Q u A" using ri_all_cut_exists[OF left_parts[THEN conjunct2] pos] by (elim exE)
    have cut_r: "ri_all_cut G T Q u A" by (rule ri_all_cut_retype[OF cut right_parts[THEN conjunct1]])
    have left_cut_0: "ri_all_cut G T (RIPPar P Q) ([RIBRight] @ u) (RIPPar P A)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_right[OF cut left_parts[THEN conjunct1]])
    have right_cut_0: "ri_all_cut G T (RIPPar Q P) ([RIBLeft] @ u) (RIPPar A P)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF cut_r right_parts[THEN conjunct2]])
    have lcut: "ri_all_cut G T (RIPPar P Q) i (RIPPar P A)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_all_cut G T (RIPPar Q P) j (RIPPar A P)" unfolding jx by (fact right_cut_0)
    note wla = ri_all_cut_typed[OF lcut]
    note wra = ri_all_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions A)))) = ((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q))))) - {(i,j)}"
      unfolding ri_all_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have res: "\<exists>c. ri_all_sc_route G T (RIPPar P A) (RIPPar A P) c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_all_sc_route.SCParComm[OF wla wra])
    from res obtain c where rr: "ri_all_sc_route G T (RIPPar P A) (RIPPar A P) c (((ri_route_prefix [RIBLeft] [RIBRight] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBRight] [RIBLeft] (ri_route_id (ri_all_positions Q))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed

lemma ri_all_cut_square_parassoc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wl: "ri_proc_wf G T (RIPPar (RIPPar P Q) R)"
    and wr: "ri_proc_wf G T (RIPPar P (RIPPar Q R))"
  shows "ri_all_cut_square G T (RIPPar (RIPPar P Q) R) (RIPPar P (RIPPar Q R)) ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R))))))"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))"
  note left_parts = ri_completion_wf_par_components[OF wl]
  note leftL_parts = ri_completion_wf_par_components[OF left_parts[THEN conjunct1]]
  note right_parts = ri_completion_wf_par_components[OF wr]
  note rightR_parts = ri_completion_wf_par_components[OF right_parts[THEN conjunct2]]
  from ij show "\<exists>A B c. ri_all_cut G T (RIPPar (RIPPar P Q) R) i A \<and> ri_all_cut G T (RIPPar P (RIPPar Q R)) j B \<and> ri_all_sc_route G T A B c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)})"
  proof (elim UnE)
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P)))"
    obtain u where pos: "u \<in> ri_all_positions P" and ix: "i = [RIBLeft, RIBLeft] @ u" and jx: "j = [RIBLeft] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_all_cut G T P u A" using ri_all_cut_exists[OF leftL_parts[THEN conjunct1] pos] by (elim exE)
    have cut_r: "ri_all_cut G T P u A" by (rule ri_all_cut_retype[OF cut right_parts[THEN conjunct1]])
    have left_cut_1: "ri_all_cut G T (RIPPar P Q) ([RIBLeft] @ u) (RIPPar A Q)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF cut leftL_parts[THEN conjunct2]])
    have left_cut_0: "ri_all_cut G T (RIPPar (RIPPar P Q) R) ([RIBLeft, RIBLeft] @ u) (RIPPar (RIPPar A Q) R)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF left_cut_1[unfolded append_Cons append_Nil] left_parts[THEN conjunct2]])
    have right_cut_0: "ri_all_cut G T (RIPPar P (RIPPar Q R)) ([RIBLeft] @ u) (RIPPar A (RIPPar Q R))"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF cut_r right_parts[THEN conjunct2]])
    have lcut: "ri_all_cut G T (RIPPar (RIPPar P Q) R) i (RIPPar (RIPPar A Q) R)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_all_cut G T (RIPPar P (RIPPar Q R)) j (RIPPar A (RIPPar Q R))" unfolding jx by (fact right_cut_0)
    note wla = ri_all_cut_typed[OF lcut]
    note wra = ri_all_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions A))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R))))) = ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)}"
      unfolding ri_all_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have res: "\<exists>c. ri_all_sc_route G T (RIPPar (RIPPar A Q) R) (RIPPar A (RIPPar Q R)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_all_sc_route.SCParAssoc[OF wla wra])
    from res obtain c where rr: "ri_all_sc_route G T (RIPPar (RIPPar A Q) R) (RIPPar A (RIPPar Q R)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  next
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q)))"
    obtain u where pos: "u \<in> ri_all_positions Q" and ix: "i = [RIBLeft, RIBRight] @ u" and jx: "j = [RIBRight, RIBLeft] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_all_cut G T Q u A" using ri_all_cut_exists[OF leftL_parts[THEN conjunct2] pos] by (elim exE)
    have cut_r: "ri_all_cut G T Q u A" by (rule ri_all_cut_retype[OF cut rightR_parts[THEN conjunct1]])
    have left_cut_1: "ri_all_cut G T (RIPPar P Q) ([RIBRight] @ u) (RIPPar P A)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_right[OF cut leftL_parts[THEN conjunct1]])
    have left_cut_0: "ri_all_cut G T (RIPPar (RIPPar P Q) R) ([RIBLeft, RIBRight] @ u) (RIPPar (RIPPar P A) R)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF left_cut_1[unfolded append_Cons append_Nil] left_parts[THEN conjunct2]])
    have right_cut_1: "ri_all_cut G T (RIPPar Q R) ([RIBLeft] @ u) (RIPPar A R)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF cut_r rightR_parts[THEN conjunct2]])
    have right_cut_0: "ri_all_cut G T (RIPPar P (RIPPar Q R)) ([RIBRight, RIBLeft] @ u) (RIPPar P (RIPPar A R))"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_right[OF right_cut_1[unfolded append_Cons append_Nil] right_parts[THEN conjunct1]])
    have lcut: "ri_all_cut G T (RIPPar (RIPPar P Q) R) i (RIPPar (RIPPar P A) R)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_all_cut G T (RIPPar P (RIPPar Q R)) j (RIPPar P (RIPPar A R))" unfolding jx by (fact right_cut_0)
    note wla = ri_all_cut_typed[OF lcut]
    note wra = ri_all_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions A))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R))))) = ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)}"
      unfolding ri_all_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have res: "\<exists>c. ri_all_sc_route G T (RIPPar (RIPPar P A) R) (RIPPar P (RIPPar A R)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_all_sc_route.SCParAssoc[OF wla wra])
    from res obtain c where rr: "ri_all_sc_route G T (RIPPar (RIPPar P A) R) (RIPPar P (RIPPar A R)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  next
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))"
    obtain u where pos: "u \<in> ri_all_positions R" and ix: "i = [RIBRight] @ u" and jx: "j = [RIBRight, RIBRight] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_all_cut G T R u A" using ri_all_cut_exists[OF left_parts[THEN conjunct2] pos] by (elim exE)
    have cut_r: "ri_all_cut G T R u A" by (rule ri_all_cut_retype[OF cut rightR_parts[THEN conjunct2]])
    have left_cut_0: "ri_all_cut G T (RIPPar (RIPPar P Q) R) ([RIBRight] @ u) (RIPPar (RIPPar P Q) A)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_right[OF cut left_parts[THEN conjunct1]])
    have right_cut_1: "ri_all_cut G T (RIPPar Q R) ([RIBRight] @ u) (RIPPar Q A)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_right[OF cut_r rightR_parts[THEN conjunct1]])
    have right_cut_0: "ri_all_cut G T (RIPPar P (RIPPar Q R)) ([RIBRight, RIBRight] @ u) (RIPPar P (RIPPar Q A))"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_right[OF right_cut_1[unfolded append_Cons append_Nil] right_parts[THEN conjunct1]])
    have lcut: "ri_all_cut G T (RIPPar (RIPPar P Q) R) i (RIPPar (RIPPar P Q) A)" unfolding ix by (fact left_cut_0)
    have rcut: "ri_all_cut G T (RIPPar P (RIPPar Q R)) j (RIPPar P (RIPPar Q A))" unfolding jx by (fact right_cut_0)
    note wla = ri_all_cut_typed[OF lcut]
    note wra = ri_all_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions A))))) = ((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)}"
      unfolding ri_all_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have res: "\<exists>c. ri_all_sc_route G T (RIPPar (RIPPar P Q) A) (RIPPar P (RIPPar Q A)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_all_sc_route.SCParAssoc[OF wla wra])
    from res obtain c where rr: "ri_all_sc_route G T (RIPPar (RIPPar P Q) A) (RIPPar P (RIPPar Q A)) c (((ri_route_prefix [RIBLeft, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBLeft, RIBRight] [RIBRight, RIBLeft] (ri_route_id (ri_all_positions Q))) \<union> ((ri_route_prefix [RIBRight] [RIBRight, RIBRight] (ri_route_id (ri_all_positions R)))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed

lemma ri_all_cut_square_newcomm:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fa: "a \<notin> dom G"
    and fb: "b \<notin> dom G"
    and ne: "a \<noteq> b"
    and wl: "ri_proc_wf G T (RIPNew a K (RIPNew b L P))"
    and wr: "ri_proc_wf G T (RIPNew b L (RIPNew a K P))"
  shows "ri_all_cut_square G T (RIPNew a K (RIPNew b L P)) (RIPNew b L (RIPNew a K P)) ((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_all_positions P))))"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_all_positions P)))"
  have left_body: "ri_proc_wf (G(a := Some K)) T (RIPNew b L P)" by (rule ri_boundary_wf_new_body[OF wl fa])
  have leftB_fresh: "b \<notin> dom (G(a := Some K))" using fb ne unfolding ri_scope_dom_update by auto
  have leftB_body: "ri_proc_wf ((G(a := Some K))(b := Some L)) T P" by (rule ri_boundary_wf_new_body[OF left_body leftB_fresh])
  have right_body: "ri_proc_wf (G(b := Some L)) T (RIPNew a K P)" by (rule ri_boundary_wf_new_body[OF wr fb])
  have rightB_fresh: "a \<notin> dom (G(b := Some L))" using fa ne unfolding ri_scope_dom_update by auto
  have rightB_body: "ri_proc_wf ((G(b := Some L))(a := Some K)) T P" by (rule ri_boundary_wf_new_body[OF right_body rightB_fresh])
  show "\<exists>A B c. ri_all_cut G T (RIPNew a K (RIPNew b L P)) i A \<and> ri_all_cut G T (RIPNew b L (RIPNew a K P)) j B \<and> ri_all_sc_route G T A B c (((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_all_positions P)))) - {(i,j)})"
  proof -
    note mem = ij
    obtain u where pos: "u \<in> ri_all_positions P" and ix: "i = [RIBBody, RIBBody] @ u" and jx: "j = [RIBBody, RIBBody] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_all_cut ((G(a := Some K))(b := Some L)) T P u A" using ri_all_cut_exists[OF leftB_body pos] by (elim exE)
    have cut_r: "ri_all_cut ((G(b := Some L))(a := Some K)) T P u A" by (rule ri_all_cut_retype[OF cut rightB_body])
    note left_fin_1 = ri_proc_wf_finite[OF left_body]
    have left_cut_1: "ri_all_cut (G(a := Some K)) T (RIPNew b L P) ([RIBBody] @ u) (RIPNew b L A)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_new[OF cut left_fin_1[THEN conjunct1] left_fin_1[THEN conjunct2] leftB_fresh])
    note left_fin_0 = ri_proc_wf_finite[OF wl]
    have left_cut_0: "ri_all_cut G T (RIPNew a K (RIPNew b L P)) ([RIBBody, RIBBody] @ u) (RIPNew a K (RIPNew b L A))"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_new[OF left_cut_1[unfolded append_Cons append_Nil] left_fin_0[THEN conjunct1] left_fin_0[THEN conjunct2] fa])
    note right_fin_1 = ri_proc_wf_finite[OF right_body]
    have right_cut_1: "ri_all_cut (G(b := Some L)) T (RIPNew a K P) ([RIBBody] @ u) (RIPNew a K A)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_new[OF cut_r right_fin_1[THEN conjunct1] right_fin_1[THEN conjunct2] rightB_fresh])
    note right_fin_0 = ri_proc_wf_finite[OF wr]
    have right_cut_0: "ri_all_cut G T (RIPNew b L (RIPNew a K P)) ([RIBBody, RIBBody] @ u) (RIPNew b L (RIPNew a K A))"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_new[OF right_cut_1[unfolded append_Cons append_Nil] right_fin_0[THEN conjunct1] right_fin_0[THEN conjunct2] fb])
    have lcut: "ri_all_cut G T (RIPNew a K (RIPNew b L P)) i (RIPNew a K (RIPNew b L A))" unfolding ix by (fact left_cut_0)
    have rcut: "ri_all_cut G T (RIPNew b L (RIPNew a K P)) j (RIPNew b L (RIPNew a K A))" unfolding jx by (fact right_cut_0)
    note wla = ri_all_cut_typed[OF lcut]
    note wra = ri_all_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_all_positions A))) = ((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_all_positions P)))) - {(i,j)}"
      unfolding ri_all_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have res: "\<exists>c. ri_all_sc_route G T (RIPNew a K (RIPNew b L A)) (RIPNew b L (RIPNew a K A)) c (((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_all_positions P)))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_all_sc_route.SCNewComm[OF fa fb ne wla wra])
    from res obtain c where rr: "ri_all_sc_route G T (RIPNew a K (RIPNew b L A)) (RIPNew b L (RIPNew a K A)) c (((ri_route_prefix [RIBBody, RIBBody] [RIBBody, RIBBody] (ri_route_id (ri_all_positions P)))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed

lemma ri_all_cut_square_extr:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fa: "a \<notin> dom G"
    and fr: "a \<notin> ri_proc_names P"
    and wl: "ri_proc_wf G T (RIPNew a K (RIPPar P Q))"
    and wr: "ri_proc_wf G T (RIPPar P (RIPNew a K Q))"
  shows "ri_all_cut_square G T (RIPNew a K (RIPPar P Q)) (RIPPar P (RIPNew a K Q)) ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q)))))"
proof (rule ri_all_cut_squareI)
  fix i j :: ri_boundary_path
  assume ij: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q))))"
  have left_body: "ri_proc_wf (G(a := Some K)) T (RIPPar P Q)" by (rule ri_boundary_wf_new_body[OF wl fa])
  note leftB_parts = ri_completion_wf_par_components[OF left_body]
  note right_parts = ri_completion_wf_par_components[OF wr]
  have rightR_body: "ri_proc_wf (G(a := Some K)) T Q" by (rule ri_boundary_wf_new_body[OF right_parts[THEN conjunct2] fa])
  from ij show "\<exists>A B c. ri_all_cut G T (RIPNew a K (RIPPar P Q)) i A \<and> ri_all_cut G T (RIPPar P (RIPNew a K Q)) j B \<and> ri_all_sc_route G T A B c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q))))) - {(i,j)})"
  proof (elim UnE)
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P)))"
    obtain u where pos: "u \<in> ri_all_positions P" and ix: "i = [RIBBody, RIBLeft] @ u" and jx: "j = [RIBLeft] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_all_cut (G(a := Some K)) T P u A" using ri_all_cut_exists[OF leftB_parts[THEN conjunct1] pos] by (elim exE)
    have cut_r: "ri_all_cut G T P u A" by (rule ri_all_cut_retype[OF cut right_parts[THEN conjunct1]])
    have left_cut_1: "ri_all_cut (G(a := Some K)) T (RIPPar P Q) ([RIBLeft] @ u) (RIPPar A Q)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF cut leftB_parts[THEN conjunct2]])
    note left_fin_0 = ri_proc_wf_finite[OF wl]
    have left_cut_0: "ri_all_cut G T (RIPNew a K (RIPPar P Q)) ([RIBBody, RIBLeft] @ u) (RIPNew a K (RIPPar A Q))"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_new[OF left_cut_1[unfolded append_Cons append_Nil] left_fin_0[THEN conjunct1] left_fin_0[THEN conjunct2] fa])
    have right_cut_0: "ri_all_cut G T (RIPPar P (RIPNew a K Q)) ([RIBLeft] @ u) (RIPPar A (RIPNew a K Q))"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_left[OF cut_r right_parts[THEN conjunct2]])
    have lcut: "ri_all_cut G T (RIPNew a K (RIPPar P Q)) i (RIPNew a K (RIPPar A Q))" unfolding ix by (fact left_cut_0)
    have rcut: "ri_all_cut G T (RIPPar P (RIPNew a K Q)) j (RIPPar A (RIPNew a K Q))" unfolding jx by (fact right_cut_0)
    note wla = ri_all_cut_typed[OF lcut]
    note wra = ri_all_cut_typed[OF rcut]
    have fr_a: "a \<notin> ri_proc_names A" by (rule ri_all_cut_fresh_name[OF cut fr])
    have route_eq: "(ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions A))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q)))) = ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q))))) - {(i,j)}"
      unfolding ri_all_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have res: "\<exists>c. ri_all_sc_route G T (RIPNew a K (RIPPar A Q)) (RIPPar A (RIPNew a K Q)) c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_all_sc_route.SCExtr[OF fa fr_a wla wra])
    from res obtain c where rr: "ri_all_sc_route G T (RIPNew a K (RIPPar A Q)) (RIPPar A (RIPNew a K Q)) c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  next
    assume mem: "(i,j) \<in> (ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q)))"
    obtain u where pos: "u \<in> ri_all_positions Q" and ix: "i = [RIBBody, RIBRight] @ u" and jx: "j = [RIBRight, RIBBody] @ u"
      using mem by (elim ri_route_prefix_id_pair)
    obtain A where cut: "ri_all_cut (G(a := Some K)) T Q u A" using ri_all_cut_exists[OF leftB_parts[THEN conjunct2] pos] by (elim exE)
    have cut_r: "ri_all_cut (G(a := Some K)) T Q u A" by (rule ri_all_cut_retype[OF cut rightR_body])
    have left_cut_1: "ri_all_cut (G(a := Some K)) T (RIPPar P Q) ([RIBRight] @ u) (RIPPar P A)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_right[OF cut leftB_parts[THEN conjunct1]])
    note left_fin_0 = ri_proc_wf_finite[OF wl]
    have left_cut_0: "ri_all_cut G T (RIPNew a K (RIPPar P Q)) ([RIBBody, RIBRight] @ u) (RIPNew a K (RIPPar P A))"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_new[OF left_cut_1[unfolded append_Cons append_Nil] left_fin_0[THEN conjunct1] left_fin_0[THEN conjunct2] fa])
    note right_fin_1 = ri_proc_wf_finite[OF right_parts[THEN conjunct2]]
    have right_cut_1: "ri_all_cut G T (RIPNew a K Q) ([RIBBody] @ u) (RIPNew a K A)"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_new[OF cut_r right_fin_1[THEN conjunct1] right_fin_1[THEN conjunct2] fa])
    have right_cut_0: "ri_all_cut G T (RIPPar P (RIPNew a K Q)) ([RIBRight, RIBBody] @ u) (RIPPar P (RIPNew a K A))"
      by (simp only: append_Cons append_Nil, rule ri_all_cut_right[OF right_cut_1[unfolded append_Cons append_Nil] right_parts[THEN conjunct1]])
    have lcut: "ri_all_cut G T (RIPNew a K (RIPPar P Q)) i (RIPNew a K (RIPPar P A))" unfolding ix by (fact left_cut_0)
    have rcut: "ri_all_cut G T (RIPPar P (RIPNew a K Q)) j (RIPPar P (RIPNew a K A))" unfolding jx by (fact right_cut_0)
    note wla = ri_all_cut_typed[OF lcut]
    note wra = ri_all_cut_typed[OF rcut]
    have route_eq: "(ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions A)))) = ((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q))))) - {(i,j)}"
      unfolding ri_all_cut_positions[OF cut] ri_route_id_delete ri_route_prefix_delete ix jx
      by (auto simp: ri_route_prefix_def)
    have res: "\<exists>c. ri_all_sc_route G T (RIPNew a K (RIPPar P A)) (RIPPar P (RIPNew a K A)) c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q))))) - {(i,j)})"
      unfolding route_eq[symmetric]
      by (rule exI, rule ri_all_sc_route.SCExtr[OF fa fr wla wra])
    from res obtain c where rr: "ri_all_sc_route G T (RIPNew a K (RIPPar P A)) (RIPPar P (RIPNew a K A)) c (((ri_route_prefix [RIBBody, RIBLeft] [RIBLeft] (ri_route_id (ri_all_positions P))) \<union> ((ri_route_prefix [RIBBody, RIBRight] [RIBRight, RIBBody] (ri_route_id (ri_all_positions Q))))) - {(i,j)})" by (elim exE)
    show ?thesis by (rule exI, rule exI, rule exI, rule conjI, rule lcut, rule conjI, rule rcut, rule rr)
  qed
qed

end
