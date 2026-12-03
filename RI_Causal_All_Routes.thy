theory RI_Causal_All_Routes
imports RI_Causal_All_Cuts
begin

text \<open>Same original nineteen rules, same certificate datatype;
  only the route component now includes all seven active prefix kinds.
  The correspondence theorems below establish conservativity in both
  directions, with the identical certificate retained.\<close>
inductive ri_all_sc_route :: "'d::fs ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_sc_record \<Rightarrow> ri_boundary_route \<Rightarrow> bool" where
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

end
