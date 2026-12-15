theory RI_Causal_Public_NCom_Matching
  imports RI_Causal_Tau_Coverage
begin

section \<open>Causal Name Ports\<close>

(* Source theory: RI_Causal_Name_Ports (v1.1.0). Original body follows. *)

text \<open>Ordered name-output ports: False is subject, True is payload.
The two positions must not be identified, even when their kinds agree.\<close>

inductive ri_nport_public :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> bool \<Rightarrow> ri_name \<Rightarrow> bool" where
  RPOut: "ri_nport_public (RIPNOut a m) [] r (if r then m else a)"
| RPLeft: "ri_nport_public P i r a \<Longrightarrow> ri_nport_public (RIPPar P Q) (RIBLeft # i) r a"
| RPRight: "ri_nport_public Q i r a \<Longrightarrow> ri_nport_public (RIPPar P Q) (RIBRight # i) r a"
| RPNew: "ri_nport_public P i r a \<Longrightarrow> a \<noteq> n \<Longrightarrow> ri_nport_public (RIPNew n K P) (RIBBody # i) r a"

lemma ri_nport_public_names:
  assumes h: "ri_nport_public P i r a"
  shows "a \<in> ri_proc_names P"
  using h
proof (induction rule: ri_nport_public.induct)
  case (RPOut a m r)
  show ?case by (cases r) (simp_all add: ri_names_nout)
next
  case RPLeft
  show ?case unfolding ri_names_par by (rule UnI1, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_names_par by (rule UnI2, fact RPRight.IH)
next
  case RPNew
  show ?case unfolding ri_names_new using RPNew.IH RPNew.hyps(2) by simp
qed

lemma ri_nport_public_absent:
  assumes h: "a \<notin> ri_proc_names P"
  shows "\<not> ri_nport_public P i r a"
proof
  assume q: "ri_nport_public P i r a"
  have mem: "a \<in> ri_proc_names P" by (rule ri_nport_public_names, fact q)
  from h mem show False by (rule notE)
qed

lemma ri_nport_public_perm:
  fixes P :: "'d::fs ri_proc"
  assumes h: "ri_nport_public P i r a"
  shows "ri_nport_public (p \<bullet> P) i r (p \<bullet> a)"
  using h
proof (induction rule: ri_nport_public.induct)
  case (RPOut a m r)
  have h: "ri_nport_public (RIPNOut (p \<bullet> a) (p \<bullet> m) :: 'd ri_proc) [] r
    (if r then p \<bullet> m else p \<bullet> a)" by (rule ri_nport_public.RPOut)
  show ?case unfolding ri_proc.perm_simps permute_pure
    using h by (cases r) simp_all
next
  case RPLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_nport_public.RPLeft, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_nport_public.RPRight, fact RPRight.IH)
next
  case (RPNew P i r a n K)
  have ne: "p \<bullet> a \<noteq> p \<bullet> n" using RPNew.hyps(2) by (simp add: ri_boundary_perm_eq)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_nport_public.RPNew, fact RPNew.IH, fact ne)
qed

lemma ri_nport_public_perm_iff:
  "ri_nport_public (p \<bullet> P) i r (p \<bullet> a) \<longleftrightarrow> ri_nport_public P i r a"
proof (rule iffI)
  assume h: "ri_nport_public (p \<bullet> P) i r (p \<bullet> a)"
  have inverse_public: "ri_nport_public ((-p) \<bullet> (p \<bullet> P)) i r ((-p) \<bullet> (p \<bullet> a))"
    by (rule ri_nport_public_perm[where p="-p"], rule h)
  show "ri_nport_public P i r a"
    by (rule inverse_public[unfolded permute_minus_cancel])
next
  assume h: "ri_nport_public P i r a"
  show "ri_nport_public (p \<bullet> P) i r (p \<bullet> a)"
    by (rule ri_nport_public_perm[where p=p], rule h)
qed

lemma ri_nport_public_new_raw:
  assumes h: "ri_nport_public S i r a"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q j. S = RIPNew b L Q \<and> i = RIBBody # j \<and> ri_nport_public Q j r a \<and> a \<noteq> b)"
  using h
proof (induction rule: ri_nport_public.induct)
  case RPOut show ?case by (simp add: ri_proc.eq_iff)

next
  case RPLeft show ?case by (simp add: ri_proc.eq_iff)
next
  case RPRight show ?case by (simp add: ri_proc.eq_iff)
next
  case (RPNew P i r a n K)
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and>
      ri_nport_public P i r a \<and> a \<noteq> n"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, fact RPNew.hyps(1), fact RPNew.hyps(2))
  show ?case
    using chosen by blast
qed

lemma ri_nport_public_new:
  "ri_nport_public (RIPNew n K P) (RIBBody # i) r a \<longleftrightarrow> ri_nport_public P i r a \<and> a \<noteq> n"
proof
  assume h: "ri_nport_public (RIPNew n K P) (RIBBody # i) r a"
  have free_mem: "a \<in> ri_proc_names (RIPNew n K P)" by (rule ri_nport_public_names, fact h)
  have an: "a \<noteq> n" using free_mem unfolding ri_names_new by simp
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q" by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q j. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # j \<and> ri_nport_public Q j r a \<and> a \<noteq> b"
    by (rule mp, rule ri_nport_public_new_raw, fact h, fact shape)
  from raw obtain b L Q j where eq: "RIPNew n K P = RIPNew b L Q" and ij: "RIBBody # i = RIBBody # j"
    and q: "ri_nport_public Q j r a" and ab: "a \<noteq> b" by (elim exE conjE)
  have ji: "j = i" using ij by simp
  have qq: "ri_nport_public Q i r a" by (fact q[unfolded ji])
  have pp: "ri_nport_public P i r a"
  proof (cases "n = b")
    case True
    have body: "P = Q" using eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    show ?thesis unfolding body by (fact qq)
  next
    case False
    have fr: "atom n \<sharp> RIPNew n K P" by (simp add: fresh_def ri_proc_supp_new)
    have fr': "atom n \<sharp> RIPNew b L Q" by (fact fr[unfolded eq])
    have fq: "atom n \<sharp> Q" using fr' False by (auto simp: fresh_def ri_proc_supp_new)
    let ?p = "(atom b \<rightleftharpoons> atom n)"
    have alpha: "RIPNew b L Q = RIPNew n L (?p \<bullet> Q)" by (rule ri_proc_new_alpha, fact fq)
    have same: "RIPNew n K P = RIPNew n L (?p \<bullet> Q)" by (rule trans, fact eq, fact alpha)
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have name: "?p \<bullet> a = a" by (rule ri_public_name_swap_fixed, fact ab, fact an)
    have moved: "ri_nport_public (?p \<bullet> Q) i r (?p \<bullet> a)" by (rule ri_nport_public_perm, fact qq)
    show ?thesis by (fact moved[unfolded body name])
  qed
  show "ri_nport_public P i r a \<and> a \<noteq> n" by (rule conjI, fact pp, fact an)
next
  assume h: "ri_nport_public P i r a \<and> a \<noteq> n"
  show "ri_nport_public (RIPNew n K P) (RIBBody # i) r a"
    by (rule ri_nport_public.RPNew, fact h[THEN conjunct1], fact h[THEN conjunct2])
qed

lemma ri_nport_public_left [simp]:
  "ri_nport_public (RIPPar P Q) (RIBLeft # i) r a \<longleftrightarrow> ri_nport_public P i r a"
  by (auto elim: ri_nport_public.cases intro: ri_nport_public.RPLeft simp: ri_proc.eq_iff)
lemma ri_nport_public_right [simp]:
  "ri_nport_public (RIPPar P Q) (RIBRight # i) r a \<longleftrightarrow> ri_nport_public Q i r a"
  by (auto elim: ri_nport_public.cases intro: ri_nport_public.RPRight simp: ri_proc.eq_iff)
lemma ri_nport_public_out [simp]:
  "ri_nport_public (RIPNOut b m :: 'd::fs ri_proc) i r a \<longleftrightarrow>
    i = [] \<and> a = (if r then m else b)"
proof (rule iffI)
  assume h: "ri_nport_public (RIPNOut b m :: 'd ri_proc) i r a"
  show "i = [] \<and> a = (if r then m else b)"
    using h by (auto elim: ri_nport_public.cases simp: ri_proc.eq_iff)
next
  assume h: "i = [] \<and> a = (if r then m else b)"
  have ii: "i = []" by (rule conjunct1, fact h)
  have aa: "a = (if r then m else b)" by (rule conjunct2, fact h)
  have base: "ri_nport_public (RIPNOut b m :: 'd ri_proc) [] r (if r then m else b)"
    by (rule ri_nport_public.RPOut)
  show "ri_nport_public (RIPNOut b m :: 'd ri_proc) i r a"
    unfolding ii aa by (rule base)
qed

lemma ri_nport_public_nonout:
  "\<not> ri_nport_public (RIPZero :: 'd::fs ri_proc) i r a"
  "\<not> ri_nport_public (RIPVOut b v :: 'd::fs ri_proc) i r a"
  "\<not> ri_nport_public (RIPNIn b n K P) i r a"
  "\<not> ri_nport_public (RIPVIn e x P) i r a"
  "\<not> ri_nport_public (RIPNGuard c P) i r a"
  "\<not> ri_nport_public (RIPVGuard d P) i r a"
  "\<not> ri_nport_public (RIPRep P) i r a"
  by (auto elim: ri_nport_public.cases simp: ri_proc.eq_iff)

lemma ri_sc_nport_public:
  assumes sc: "ri_all_sc_route G T P Q c M" and pair: "(i,j) \<in> M"
  shows "ri_nport_public P i u a \<longleftrightarrow> ri_nport_public Q j u a"
  using sc pair
proof (induction arbitrary: i j u a rule: ri_all_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems by (simp)
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems obtain b where l: "(i,b) \<in> m1" and rr: "(b,j) \<in> m2"
    by (auto simp only: ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_nport_public P i u a \<longleftrightarrow> ri_nport_public Q b u a"
    by (rule SCTrans.IH(1), fact l)
  have e2: "ri_nport_public Q b u a \<longleftrightarrow> ri_nport_public R j u a"
    by (rule SCTrans.IH(2), fact rr)
  show ?case by (rule trans, fact e1, fact e2)
next
  case SCParUnit
  show ?case using SCParUnit.prems by auto
next
  case SCParComm
  show ?case using SCParComm.prems by auto
next
  case SCParAssoc
  show ?case using SCParAssoc.prems by auto
next
  case SCNewUnit
  show ?case using SCNewUnit.prems by simp
next
  case SCNewComm
  show ?case using SCNewComm.prems by (auto simp: ri_nport_public_new)
next
  case SCExtr
  note no = ri_nport_public_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems by (auto simp: ri_nport_public_new no)
next
  case SCAlgOut
  show ?case by (simp add: ri_nport_public_nonout)
next
  case SCAlgNGuard
  show ?case by (simp add: ri_nport_public_nonout)
next
  case SCAlgVGuard
  show ?case by (simp add: ri_nport_public_nonout)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case by (simp add: ri_nport_public_nonout)
next
  case SCNew
  show ?case using SCNew.prems SCNew.IH by (auto simp: ri_nport_public_new)
next
  case SCNIn
  show ?case by (simp add: ri_nport_public_nonout)
next
  case SCVIn
  show ?case by (simp add: ri_nport_public_nonout)
next
  case SCNGuard
  show ?case by (simp add: ri_nport_public_nonout)
next
  case SCVGuard
  show ?case by (simp add: ri_nport_public_nonout)
qed


section \<open>Causal Name Boundary\<close>

(* Source theory: RI_Causal_Name_Boundary (v1.1.0). Original body follows. *)

lemma ri_leaf_public_plug_iff:
  "ri_leaf_public (ri_act_plug C B) (ri_active_address C @ i) a \<longleftrightarrow>
    ri_leaf_public B i a \<and> a \<notin> ri_boundary_binders C"
proof (induction C)
  case Nil show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH ri_leaf_public_new conj_assoc conj_left_commute conj_commute)
qed

lemma ri_nport_public_plug_iff:
  "ri_nport_public (ri_act_plug C B) (ri_active_address C @ i) u a \<longleftrightarrow>
    ri_nport_public B i u a \<and> a \<notin> ri_boundary_binders C"
proof (induction C)
  case Nil show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH ri_nport_public_new conj_assoc conj_left_commute conj_commute)
qed

lemma ri_leaf_bind_pair:
  assumes l: "ri_leaf_public B i a" and r: "ri_leaf_public B j a"
    and at: "a \<in> ri_boundary_binders C"
  shows "ri_leaf_shared (ri_act_plug C B) (ri_active_address C @ i) (ri_active_address C @ j)"
  using at
proof (induction C)
  case Nil show ?case using Nil.prems by simp
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL P)
    show ?thesis unfolding RIAParL ri_act_plug.simps ri_active_address.simps append_Cons
      by (rule ri_leaf_shared.RSLeft, rule Cons.IH, fact Cons.prems[unfolded RIAParL ri_boundary_binders.simps])
  next
    case (RIAParR P)
    show ?thesis unfolding RIAParR ri_act_plug.simps ri_active_address.simps append_Cons
      by (rule ri_leaf_shared.RSRight, rule Cons.IH, fact Cons.prems[unfolded RIAParR ri_boundary_binders.simps])
  next
    case (RIANew n K)
    show ?thesis
    proof (cases "a \<in> ri_boundary_binders C")
      case True
      show ?thesis unfolding RIANew ri_act_plug.simps ri_active_address.simps append_Cons
        by (rule ri_leaf_shared.RSNew, rule Cons.IH, fact True)
    next
      case False
      have eq: "a = n" using Cons.prems False unfolding RIANew ri_boundary_binders.simps by simp
      have lp: "ri_leaf_public (ri_act_plug C B) (ri_active_address C @ i) n"
        by (rule ri_leaf_public_plug_iff[THEN iffD2], rule conjI, fact l[unfolded eq], fact False[unfolded eq])
      have rp: "ri_leaf_public (ri_act_plug C B) (ri_active_address C @ j) n"
        by (rule ri_leaf_public_plug_iff[THEN iffD2], rule conjI, fact r[unfolded eq], fact False[unfolded eq])
      show ?thesis unfolding RIANew ri_act_plug.simps ri_active_address.simps append_Cons
        by (rule ri_leaf_shared.RSHere, fact lp, fact rp)
    qed
  qed
qed

lemma ri_leaf_shared_second_self:
  assumes sh: "ri_leaf_shared P i j"
  shows "ri_leaf_shared P j j"
  using sh by (induction rule: ri_leaf_shared.induct) (auto intro: ri_leaf_shared.intros)

lemma ri_causal_binders_append:
  "ri_boundary_binders (C @ D) = ri_boundary_binders C \<union> ri_boundary_binders D"
proof (induction C)
  case Nil show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH Un_assoc)
qed

lemma ri_nout_public_no_self:
  fixes C :: "('d::fs ri_proc, 'd ri_kind) ri_act_frame list"
  assumes a: "a \<notin> ri_boundary_binders C" and m: "m \<notin> ri_boundary_binders C"
  shows "\<not> ri_leaf_shared (ri_act_plug C (RIPNOut a m)) (ri_active_address C) (ri_active_address C)"
  using a m
proof (induction C)
  case Nil show ?case by (simp add: ri_leaf_shared_root)
next
  case (Cons f C)
  show ?case
  proof (cases f)
    case (RIAParL P)
    show ?thesis using Cons.IH Cons.prems unfolding RIAParL by simp
  next
    case (RIAParR P)
    show ?thesis using Cons.IH Cons.prems unfolding RIAParR by simp
  next
    case (RIANew n K)
    have tail: "a \<notin> ri_boundary_binders C" "m \<notin> ri_boundary_binders C"
      using Cons.prems unfolding RIANew by simp_all
    have ne: "n \<noteq> a" "n \<noteq> m" using Cons.prems unfolding RIANew by auto
    have inner: "\<not> ri_leaf_shared (ri_act_plug C (RIPNOut a m)) (ri_active_address C) (ri_active_address C)"
      by (rule Cons.IH, fact tail(1), fact tail(2))
    have pub: "\<not> ri_leaf_public (ri_act_plug C (RIPNOut a m)) (ri_active_address C) n"
      proof
      assume h: "ri_leaf_public (ri_act_plug C (RIPNOut a m)) (ri_active_address C) n"
      have addr_eq: "ri_active_address C @ [] = ri_active_address C"
        by simp
      have at: "ri_leaf_public (ri_act_plug C (RIPNOut a m)) (ri_active_address C @ []) n"
        unfolding addr_eq by (rule h)
      have root: "ri_leaf_public (RIPNOut a m :: 'd ri_proc) [] n"
        by (rule conjunct1, rule ri_leaf_public_plug_iff[THEN iffD1], fact at)
      have mem: "n \<in> ri_proc_names (RIPNOut a m :: 'd ri_proc)"
        by (rule ri_leaf_public_names, fact root)
      show False using mem ne unfolding ri_names_nout by simp
    qed
    show ?thesis unfolding RIANew ri_act_plug.simps ri_active_address.simps ri_leaf_shared_new
      using inner pub by simp
  qed
qed

lemma ri_prim_cert_ncom_data:
  assumes prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
  shows "L = RIPPar (RIPNOut a m) (RIPNIn a n K A) \<and> W = B \<and>
    J a = Some RINameKind \<and> J m = Some K \<and> n \<notin> dom J \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
  using prim by (cases rule: ri_prim_cert.cases) auto

text \<open>For an actual crossing N-Com the channel is public. The payload
is classified by the actual context, not by the spelling of a source binder.
Keep both actual route pairs and the original noninjective graph.\<close>
theorem ri_cpar_ncom_boundary:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
  shows "\<exists>c q M. ri_act_wf G T (ri_red_path r) J U \<and>
    ri_prim_cert k J U L W (RIBPNCom a m n K A B) \<and>
    L = RIPPar (RIPNOut a m) (RIPNIn a n K A) \<and> W = B \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B \<and>
    n \<notin> dom J \<and> G a = Some RINameKind \<and>
    a \<notin> ri_boundary_binders (ri_red_path r) \<and>
    ri_all_sc_route G T (RIPPar F P) (ri_act_plug (ri_red_path r) L) c M \<and>
    (RIBLeft # i,ri_active_address (ri_red_path r) @ [RIBLeft]) \<in> M \<and>
    (RIBRight # j,ri_active_address (ri_red_path r) @ [RIBRight]) \<in> M \<and>
    ri_sc_route G T (ri_act_plug (ri_red_path r) W) V q (ri_red_post_route r) \<and>
    ri_nport_public F i False a \<and>
    (if m \<in> ri_boundary_binders (ri_red_path r) then m \<notin> dom G \<and> J m = Some K
     else G m = Some K \<and> ri_nport_public F i True m \<and>
       \<not> ri_leaf_shared (ri_act_plug (ri_red_path r) L)
         (ri_active_address (ri_red_path r) @ [RIBLeft]) (ri_active_address (ri_red_path r) @ [RIBLeft]))"
proof -
  let ?C = "ri_red_path r"
  let ?L = "RIPPar (RIPNOut a m) (RIPNIn a n K A)"
  from ri_red_cert_joint_normalize_fixed_leaf[OF red leaf] obtain c q where
    ctx: "ri_act_wf G T ?C J U" and prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
    and pre: "ri_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c (ri_red_pre_route r)"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and routes: "\<forall>t. ri_prefix_route t c = ri_red_prefix_pre t r" by (elim exE conjE)
  from ri_all_sc_route_lift[OF pre] obtain M where route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c M" by (elim exE)
  note data = ri_prim_cert_ncom_data[OF prim]
  have le: "L = ?L" by (fact data[THEN conjunct1])
  have we: "W = B" using data by blast
  have ja: "J a = Some RINameKind" and jm: "J m = Some K" and nf: "n \<notin> dom J"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B" using data by blast+
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have op: "(RIBLeft # i,ri_active_address ?C @ [RIBLeft]) \<in> ri_red_prefix_pre RITagNOut r"
    by (fact ri_record_prefix_slot_pair(1)[OF red leaf os, unfolded sender])
  have ip: "(RIBRight # j,ri_active_address ?C @ [RIBRight]) \<in> ri_red_prefix_pre RITagNIn r"
    by (fact ri_record_prefix_slot_pair(1)[OF red leaf ins, unfolded receiver])
  have ro: "ri_prefix_route RITagNOut c = ri_red_prefix_pre RITagNOut r" by (rule routes[THEN spec])
  have ri: "ri_prefix_route RITagNIn c = ri_red_prefix_pre RITagNIn r" by (rule routes[THEN spec])
  have l: "(RIBLeft # i,ri_active_address ?C @ [RIBLeft]) \<in> M"
    by (rule subsetD, rule ri_all_sc_route_contains[OF route], fact op[folded ro])
  have rr: "(RIBRight # j,ri_active_address ?C @ [RIBRight]) \<in> M"
    by (rule subsetD, rule ri_all_sc_route_contains[OF route], fact ip[folded ri])
  have pubL: "ri_leaf_public L [RIBLeft] a" unfolding le
    by (simp add: ri_leaf_public_root ri_names_nout)
  have pubR: "ri_leaf_public L [RIBRight] a" unfolding le
    by (simp add: ri_leaf_public_root ri_names_nin)
  have absent: "a \<notin> ri_boundary_binders ?C"
  proof
    assume at: "a \<in> ri_boundary_binders ?C"
    have shared: "ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBRight])"
      by (rule ri_leaf_bind_pair, fact pubL, fact pubR, fact at)
    have no: "\<not> ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBRight])"
      by (rule ri_causal_leaf_cross_owner_exclusion, fact route, fact l, fact rr)
    show False by (rule notE[OF no shared])
  qed
  have ga: "G a = Some RINameKind"
    by (rule trans, rule sym, rule ri_boundary_context_decl[where a=a], fact ctx, fact absent, fact ja)
  have src: "ri_nport_public (RIPPar F P) (RIBLeft # i) False a"
  proof (rule ri_sc_nport_public[OF route l, THEN iffD2])
    show "ri_nport_public (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) False a"
      unfolding ri_nport_public_plug_iff le using absent by simp
  qed
  have out: "ri_nport_public F i False a" using src by simp
  have obj: "if m \<in> ri_boundary_binders ?C then m \<notin> dom G \<and> J m = Some K
    else G m = Some K \<and> ri_nport_public F i True m \<and>
      \<not> ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBLeft])"
  proof (cases "m \<in> ri_boundary_binders ?C")
    case True
    have dis: "dom G \<inter> ri_boundary_binders ?C = {}" by (rule ri_prefix_context_binders_disjoint, fact ctx)
    have private_at: "m \<notin> dom G" using True dis by blast
    show ?thesis using True private_at jm by simp
  next
    case False
    have gm: "G m = Some K" by (rule trans, rule sym, rule ri_boundary_context_decl[where a=m], fact ctx, fact False, fact jm)
    have srcm: "ri_nport_public (RIPPar F P) (RIBLeft # i) True m"
    proof (rule ri_sc_nport_public[OF route l, THEN iffD2])
      show "ri_nport_public (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) True m"
        unfolding ri_nport_public_plug_iff le using False by simp
    qed
    have om: "ri_nport_public F i True m" using srcm by simp
    have ab: "a \<notin> ri_boundary_binders (?C @ [RIAParL (RIPNIn a n K A)])"
      using absent by (simp add: ri_causal_binders_append)
    have mb: "m \<notin> ri_boundary_binders (?C @ [RIAParL (RIPNIn a n K A)])"
      using False by (simp add: ri_causal_binders_append)
    have raw_no: "\<not> ri_leaf_shared
      (ri_act_plug (?C @ [RIAParL (RIPNIn a n K A)]) (RIPNOut a m))
      (ri_active_address (?C @ [RIAParL (RIPNIn a n K A)]))
      (ri_active_address (?C @ [RIAParL (RIPNIn a n K A)]))"
      by (rule ri_nout_public_no_self, fact ab, fact mb)
    have no: "\<not> ri_leaf_shared (ri_act_plug ?C L) (ri_active_address ?C @ [RIBLeft]) (ri_active_address ?C @ [RIBLeft])"
      unfolding le using raw_no by (simp add: ri_act_plug_append ri_boundary_address_append)
    show ?thesis using False gm om no by simp
  qed
  show ?thesis by (rule exI[where x=c], rule exI[where x=q], rule exI[where x=M],
    rule conjI, fact ctx, rule conjI, fact prim, rule conjI, fact le, rule conjI, fact we,
    rule conjI, fact graph, rule conjI, fact nf, rule conjI, fact ga, rule conjI, fact absent,
    rule conjI, fact route, rule conjI, fact l, rule conjI, fact rr, rule conjI, fact post,
    rule conjI, fact out, fact obj)
qed


section \<open>Causal Name Cut\<close>

(* Source theory: RI_Causal_Name_Cut (v1.1.0). Original body follows. *)

lemma ri_causal_nout_root:
  assumes root: "[] \<in> ri_prefix_positions RITagNOut B"
  shows "\<exists>a m. B = RIPNOut a m"
proof -
  have pos: "ri_prefix_position RITagNOut B []" using root unfolding ri_prefix_positions_def by simp
  from pos show ?thesis by (cases rule: ri_prefix_position.cases) auto
qed

text \<open>Extrude a fully public name-output at a typed selected hole.
The residual is literally the same context filled with zero.\<close>
lemma ri_causal_nout_context_expose:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ctx: "ri_act_wf G T C H U" and w: "ri_proc_wf H U (RIPNOut a m)"
    and aa: "a \<notin> ri_boundary_binders C" and mm: "m \<notin> ri_boundary_binders C"
  shows "ri_sc G T (ri_act_plug C (RIPNOut a m)) (RIPPar (RIPNOut a m) (ri_act_plug C RIPZero))"
  using ctx w aa mm
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact AHole.prems(1))
next
  case (ALeft G T C H U Q)
  have sc: "ri_sc G T (ri_act_plug C (RIPNOut a m)) (RIPPar (RIPNOut a m) (ri_act_plug C RIPZero))"
    by (rule ALeft.IH, fact ALeft.prems(1), fact ALeft.prems(2)[unfolded ri_boundary_binders.simps], fact ALeft.prems(3)[unfolded ri_boundary_binders.simps])
  show ?case unfolding ri_act_plug.simps by (rule ri_nout_exposure_par, fact sc, fact ALeft.hyps(2))
next
  case (ARight G T Q C H U)
  have sc: "ri_sc G T (ri_act_plug C (RIPNOut a m)) (RIPPar (RIPNOut a m) (ri_act_plug C RIPZero))"
    by (rule ARight.IH, fact ARight.prems(1), fact ARight.prems(2)[unfolded ri_boundary_binders.simps], fact ARight.prems(3)[unfolded ri_boundary_binders.simps])
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF sc]]
  have first: "ri_sc G T (RIPPar Q (ri_act_plug C (RIPNOut a m))) (RIPPar (ri_act_plug C (RIPNOut a m)) Q)"
    by (rule ri_sc_par_comm_wf, fact ARight.hyps(1), rule ri_sc_source, fact sc)
  have mid: "ri_sc G T (RIPPar (ri_act_plug C (RIPNOut a m)) Q) (RIPPar (RIPNOut a m) (RIPPar (ri_act_plug C RIPZero) Q))"
    by (rule ri_nout_exposure_par, fact sc, fact ARight.hyps(1))
  have last: "ri_sc G T (RIPPar (RIPNOut a m) (RIPPar (ri_act_plug C RIPZero) Q)) (RIPPar (RIPNOut a m) (RIPPar Q (ri_act_plug C RIPZero)))"
    by (rule ri_sc_par_right, fact parts[THEN conjunct1], rule ri_sc_par_comm_wf, fact parts[THEN conjunct2], fact ARight.hyps(1))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_sc.SCTrans, fact first, rule ri_sc.SCTrans, fact mid, fact last)
next
  case (ANew G T n K C H U)
  have absent: "a \<notin> ri_boundary_binders C" "m \<notin> ri_boundary_binders C"
    using ANew.prems(2,3) by simp_all
  have ne: "n \<noteq> a" "n \<noteq> m" using ANew.prems(2,3) by auto
  have sc: "ri_sc (G(n := Some K)) T (ri_act_plug C (RIPNOut a m)) (RIPPar (RIPNOut a m) (ri_act_plug C RIPZero))"
    by (rule ANew.IH, fact ANew.prems(1), fact absent(1), fact absent(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_nout_exposure_res, fact sc, fact ANew.hyps(3), fact ne(1), fact ne(2), fact ANew.hyps(1), fact ANew.hyps(2))
qed

lemma ri_causal_selected_nout_cut:
  assumes wf: "ri_proc_wf G T F" and at: "i \<in> ri_prefix_positions RITagNOut F"
    and ca: "ri_nport_public F i False a" and cm: "ri_nport_public F i True m"
  shows "\<exists>F0. ri_all_cut G T F i F0 \<and> ri_sc G T F (RIPPar (RIPNOut a m) F0)"
proof -
  from ri_prefix_exposed_total[OF wf at] obtain C J U B where ctx: "ri_act_wf G T C J U" and w: "ri_proc_wf J U B"
    and root: "[] \<in> ri_prefix_positions RITagNOut B" and f: "F = ri_act_plug C B" and ix: "i = ri_active_address C"
    unfolding ri_prefix_exposed_at_def by (elim exE conjE)
  from ri_causal_nout_root[OF root] obtain a0 m0 where be: "B = RIPNOut a0 m0" by (elim exE)
  have addr_eq: "ri_active_address C @ [] = ri_active_address C"
    by simp
  have pp: "ri_nport_public (ri_act_plug C B) (ri_active_address C @ []) False a"
    unfolding addr_eq by (rule ca[unfolded f ix])
  have pm: "ri_nport_public (ri_act_plug C B) (ri_active_address C @ []) True m"
    unfolding addr_eq by (rule cm[unfolded f ix])
  have aa: "ri_nport_public B [] False a \<and> a \<notin> ri_boundary_binders C"
    by (rule ri_nport_public_plug_iff[THEN iffD1], fact pp)
  have mm: "ri_nport_public B [] True m \<and> m \<notin> ri_boundary_binders C"
    by (rule ri_nport_public_plug_iff[THEN iffD1], fact pm)
  have ae: "a = a0" using aa unfolding be by simp
  have me: "m = m0" using mm unfolding be by simp
  have b: "B = RIPNOut a m" unfolding ae me by (fact be)
  let ?F0 = "ri_act_plug C RIPZero"
  have cut: "ri_all_cut G T F i ?F0" unfolding ri_all_cut_def
    by (rule exI[where x=C], rule exI[where x=J], rule exI[where x=U], rule exI[where x=B],
      rule conjI, fact ctx, rule conjI, fact w, rule conjI, simp add: b,
      rule conjI, fact f, rule conjI, fact ix, rule refl)
  have sc: "ri_sc G T F (RIPPar (RIPNOut a m) ?F0)"
    unfolding f b by (rule ri_causal_nout_context_expose, fact ctx, fact w[unfolded b], fact aa[THEN conjunct2], fact mm[THEN conjunct2])
  show ?thesis by (rule exI[where x="?F0"], rule conjI, fact cut, fact sc)
qed


section \<open>Causal Public Transfer\<close>

(* Source theory: RI_Causal_Public_Transfer (v1.1.0). Original body follows. *)

text \<open>Move precisely one public sender from the left colour into the
right colour. We retain the full redex as the anchor for the uniform
factorization, even though the sender has already been erased for
receiver localization. Thus a received name need not have been free in
the input prefix itself. No private owner may be split by this move.\<close>
lemma ri_causal_recolour_sender:
  assumes route: "ri_all_sc_route G T (RIPPar F P) X c M"
    and pair: "(RIBLeft # i,j) \<in> M"
    and no: "\<not> ri_leaf_shared X j j"
    and residual: "ri_all_sc_route G T (RIPPar F0 P) X0 d (M - {(RIBLeft # i,j)})"
    and cut: "ri_all_cut G T X j X0"
    and dx: "distinct xs" and sx: "set xs = ri_colour_side RIBLeft (M - {(RIBLeft # i,j)})"
    and dy: "distinct ys" and sy: "set ys = ri_colour_side RIBRight (M - {(RIBLeft # i,j)})"
  shows "ri_colour_ok X xs (j # ys)"
proof -
  let ?N = "M - {(RIBLeft # i,j)}"
  note bij = ri_all_sc_route_bij[OF route]
  note parts = ri_route_bij_parts[OF bij]
  have no_j: "j \<notin> Range ?N"
  proof
    assume at: "j \<in> Range ?N"
    from at obtain h where h: "(h,j) \<in> ?N" by (elim RangeE)
    have hh: "(h,j) \<in> M" using h by simp
    have eq: "h = RIBLeft # i"
      by (rule ri_route_functional_at[OF parts(4)], rule converseI, fact hh, rule converseI, fact pair)
    show False using h unfolding eq by simp
  qed
  have not_x: "j \<notin> set xs" using no_j unfolding sx ri_colour_side_def by blast
  have not_y: "j \<notin> set ys" using no_j unfolding sy ri_colour_side_def by blast
  have dis0: "set xs \<inter> set ys = {}" unfolding sx sy
    by (rule ri_colour_side_partition(1), fact residual)
  have union0: "set xs \<union> set ys = ri_all_positions X0" unfolding sx sy
    by (rule ri_colour_side_partition(2), fact residual)
  have pos: "j \<in> ri_all_positions X" by (rule ri_all_cut_selected, fact cut)
  have union: "set xs \<union> set (j # ys) = ri_all_positions X"
    using union0[unfolded ri_all_cut_positions[OF cut]] pos by auto
  have sep: "\<forall>u\<in>set xs. \<forall>v\<in>set (j # ys). \<not> ri_leaf_shared X u v"
  proof (intro ballI)
    fix u v assume u: "u \<in> set xs" and v: "v \<in> set (j # ys)"
    show "\<not> ri_leaf_shared X u v"
    proof (cases "v = j")
      case True
      show ?thesis
      proof
        assume h: "ri_leaf_shared X u v"
        have bad: "ri_leaf_shared X j j" by (rule ri_leaf_shared_second_self, fact h[unfolded True])
        show False by (rule notE[OF no bad])
      qed
    next
      case False
      have vy: "v \<in> set ys" using v False by simp
      from u obtain a where a: "(RIBLeft # a,u) \<in> ?N" unfolding sx ri_colour_side_def by blast
      from vy obtain b where b: "(RIBRight # b,v) \<in> ?N" unfolding sy ri_colour_side_def by blast
      have am: "(RIBLeft # a,u) \<in> M" using a by simp
      have bm: "(RIBRight # b,v) \<in> M" using b by simp
      show ?thesis by (rule ri_causal_leaf_cross_owner_exclusion, fact route, fact am, fact bm)
    qed
  qed
  have dy': "distinct (j # ys)" using dy not_y by simp
  have dis: "set xs \<inter> set (j # ys) = {}" using dis0 not_x by auto
  show ?thesis unfolding ri_colour_ok_def
    by (rule conjI, fact dx, rule conjI, fact dy', rule conjI, fact dis, rule conjI, fact union, fact sep)
qed

text \<open>Uniform terminal recombination after transferring an actual
public sender. The residual context D was selected on the cut redex L0.
Use the original full redex L as the name bound in the factorization.
The sender is cut FIRST when constructing the fixed left projection.\<close>
theorem ri_causal_public_transfer_recombine:
  assumes route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug C L) c M"
    and ctx: "ri_act_wf G T C J U" and lw: "ri_proc_wf J U L"
    and pair: "(RIBLeft # i,j) \<in> M"
    and no: "\<not> ri_leaf_shared (ri_act_plug C L) j j"
    and cut: "ri_all_cut G T (ri_act_plug C L) j (ri_act_plug C L0)"
    and residual: "ri_all_sc_route G T (RIPPar F0 P) (ri_act_plug C L0) d (M - {(RIBLeft # i,j)})"
    and dis: "distinct ps" and sp: "set ps = ri_all_positions F0"
    and out: "set (map (ri_route_at (M - {(RIBLeft # i,j)}) \<circ> Cons RIBLeft) ps) \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
    and ww: "ri_proc_wf J U W" and ns: "ri_proc_names W \<subseteq> ri_proc_names L"
    and wc: "ri_all_cuts G T (ri_act_plug C W) (map (ri_route_at (M - {(RIBLeft # i,j)}) \<circ> Cons RIBLeft) ps) (ri_act_plug D W)"
  shows "ri_sc G T (RIPPar F0 (ri_act_plug D W)) (ri_act_plug C W)"
proof -
  let ?N = "M - {(RIBLeft # i,j)}"
  let ?xs = "map (ri_route_at ?N \<circ> Cons RIBLeft) ps"
  note dx = ri_colour_left_list(1)[OF residual dis sp]
  note sx = ri_colour_left_list(2)[OF residual dis sp]
  have wf0: "ri_proc_wf G T (ri_act_plug C L0)" by (rule ri_all_cut_typed, fact cut)
  have fin: "finite (ri_all_positions (ri_act_plug C L0))" by (rule ri_all_positions_finite, fact wf0)
  have sub: "ri_colour_side RIBRight ?N \<subseteq> ri_all_positions (ri_act_plug C L0)"
    using ri_colour_side_partition(2)[OF residual] by blast
  have fr: "finite (ri_colour_side RIBRight ?N)" by (rule finite_subset, fact sub, fact fin)
  from ri_all_finite_list[OF fr] obtain ys where dy: "distinct ys" and sy: "set ys = ri_colour_side RIBRight ?N" by (elim exE conjE)
  have ok: "ri_colour_ok (ri_act_plug C L) ?xs (j # ys)"
    by (rule ri_causal_recolour_sender, fact route, fact pair, fact no, fact residual, fact cut, fact dx, fact sx, fact dy, fact sy)
  from ri_colour_context_factor[OF ctx lw ok out] obtain S E where f: "ri_colour_context G T C J U L ?xs (j # ys) S E" by (elim exE)
  note facts = f[unfolded ri_colour_context_def]
  note ec = facts[THEN conjunct1]
  note cf = facts[THEN conjunct2, THEN conjunct2, THEN conjunct1, unfolded ri_colour_fact_def]
  note cuts = facts[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = facts[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  from ri_all_cuts_cons_inv[OF cf[THEN conjunct1]] obtain X0 where first: "ri_all_cut G T (ri_act_plug C L) j X0"
    and tail: "ri_all_cuts G T X0 ys S" by (elim exE conjE)
  have eq0: "X0 = ri_act_plug C L0" by (rule ri_all_cut_unique, fact first, fact cut)
  have fs: "ri_sc G T F0 S" by (rule ri_colour_right_erase, fact residual, fact dy, fact sy, fact tail[unfolded eq0])
  have ew: "ri_all_cuts G T (ri_act_plug C W) ?xs (ri_act_plug E W)"
    by (rule mp, rule cuts[THEN spec], fact ww)
  have eq: "ri_act_plug D W = ri_act_plug E W" by (rule ri_all_cuts_unique, fact wc, fact ew)
  have wf: "ri_proc_wf G T (ri_act_plug E W)" by (rule ri_act_plug_wf, fact ec, fact ww)
  have l: "ri_sc G T (RIPPar F0 (ri_act_plug E W)) (RIPPar S (ri_act_plug E W))"
    by (rule ri_sc_par_left, fact fs, fact wf)
  have r: "ri_sc G T (ri_act_plug C W) (RIPPar S (ri_act_plug E W))"
    by (rule mp, rule mp, rule uniform[THEN spec], fact ww, fact ns)
  show ?thesis unfolding eq by (rule ri_sc.SCTrans, fact l, rule ri_sc.SCSym, fact r)
qed


section \<open>Causal Public NCom\<close>

(* Source theory: RI_Causal_Public_NCom (v1.1.0). Original body follows. *)

text \<open>Actual crossing communication with a public payload. The
sender is removed using its original address; the receiver is localized
on the exact residual certificate. Terminal recombination is anchored
at the original full primitive, which contains the transmitted name.\<close>
theorem ri_cpar_public_ncom_local:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and known_payload: "m \<in> dom G"
  shows "\<exists>F0 D. G a = Some RINameKind \<and> G m = Some K \<and>
    ri_all_cut G T F i F0 \<and> ri_sc G T F (RIPPar (RIPNOut a m) F0) \<and>
    ri_act_wf G T D J U \<and> n \<notin> dom J \<and>
    ri_sc G T P (ri_act_plug D (RIPNIn a n K A)) \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B \<and>
    ri_sc G T (RIPPar F0 (ri_act_plug D B)) V"
proof -
  let ?C = "ri_red_path r"
  let ?O = "RIPNOut a m :: 'd ri_proc"
  let ?I = "RIPNIn a n K A"
  let ?L0 = "RIPPar RIPZero ?I"
  let ?s = "ri_active_address ?C @ [RIBLeft]"
  let ?t = "ri_active_address ?C @ [RIBRight]"
  from ri_cpar_ncom_boundary[OF red leaf sender receiver] obtain c q M where
    ctx: "ri_act_wf G T ?C J U" and prim: "ri_prim_cert k J U L W (RIBPNCom a m n K A B)"
    and le: "L = RIPPar ?O ?I" and we: "W = B"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
    and nf: "n \<notin> dom J" and ga: "G a = Some RINameKind"
    and absent: "a \<notin> ri_boundary_binders ?C"
    and route: "ri_all_sc_route G T (RIPPar F P) (ri_act_plug ?C L) c M"
    and lp: "(RIBLeft # i,?s) \<in> M" and rp: "(RIBRight # j,?t) \<in> M"
    and post: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and ca: "ri_nport_public F i False a"
    and payload: "if m \<in> ri_boundary_binders ?C then m \<notin> dom G \<and> J m = Some K
     else G m = Some K \<and> ri_nport_public F i True m \<and>
       \<not> ri_leaf_shared (ri_act_plug ?C L) ?s ?s" by (elim exE conjE)
  have gm: "G m = Some K" and cm: "ri_nport_public F i True m"
    and no: "\<not> ri_leaf_shared (ri_act_plug ?C L) ?s ?s" using payload known_payload by (auto split: if_splits)
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have at0: "RIBLeft # i \<in> ri_prefix_positions RITagNOut (RIPPar F P)"
    by (fact ri_record_prefix_slot_pair(3)[OF red leaf os, unfolded sender])
  have at: "i \<in> ri_prefix_positions RITagNOut F"
    using at0 unfolding ri_prefix_positions_par ri_path_prefix_def by auto
  note source = ri_sc_source[OF ri_all_sc_route_forget[OF route]]
  note wf = ri_completion_wf_par_components[OF source]
  from ri_causal_selected_nout_cut[OF wf[THEN conjunct1] at ca cm] obtain F0 where
    cutF: "ri_all_cut G T F i F0" and expose: "ri_sc G T F (RIPPar ?O F0)" by (elim exE conjE)
  have left_cut: "ri_all_cut G T (RIPPar F P) (RIBLeft # i) (RIPPar F0 P)"
    by (rule ri_all_cut_left, fact cutF, fact wf[THEN conjunct2])
  note primitive = ri_prim_cert_forget[OF prim]
  note typed = ri_prim_typed[OF primitive]
  have lw: "ri_proc_wf J U L" by (fact typed[THEN conjunct1])
  have ww: "ri_proc_wf J U W" by (fact typed[THEN conjunct2])
  note components = ri_completion_wf_par_components[OF lw[unfolded le]]
  note ow = components[THEN conjunct1]
  note iw = components[THEN conjunct2]
  note fin = ri_act_hole_finite[OF ctx]
  have inner: "ri_act_wf J U [RIAParL ?I] J U"
    by (rule ri_act_wf.ALeft, rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact iw)
  have extended: "ri_act_wf G T (?C @ [RIAParL ?I]) J U" by (rule ri_act_append, fact ctx, fact inner)
  have eL: "ri_act_plug ?C L = ri_act_plug (?C @ [RIAParL ?I]) ?O"
    unfolding le ri_act_plug_append by simp
  have es: "?s = ri_active_address (?C @ [RIAParL ?I])"
    unfolding ri_boundary_address_append by simp
  have e0: "ri_act_plug ?C ?L0 = ri_act_plug (?C @ [RIAParL ?I]) RIPZero"
    unfolding ri_act_plug_append by simp
  have right_cut: "ri_all_cut G T (ri_act_plug ?C L) ?s (ri_act_plug ?C ?L0)"
    unfolding ri_all_cut_def
    by (rule exI[where x="?C @ [RIAParL ?I]"], rule exI[where x=J], rule exI[where x=U],
      rule exI[where x="?O"], rule conjI, fact extended, rule conjI, fact ow,
      rule conjI, simp, rule conjI, fact eL, rule conjI, fact es, fact e0)
  let ?N = "M - {(RIBLeft # i,?s)}"
  from ri_all_sc_route_cut_residual[OF route lp left_cut right_cut] obtain d where
    residual: "ri_all_sc_route G T (RIPPar F0 P) (ri_act_plug ?C ?L0) d ?N" by (elim exE)
  have keep: "(RIBRight # j,?t) \<in> ?N" using rp by simp
  have holepos: "ri_path_prefix (ri_active_address ?C) (ri_all_positions ?L0) = {?t}"
    by (simp add: ri_all_positions_par ri_path_prefix_def)
  have origins: "\<forall>h\<in>ri_path_prefix (ri_active_address ?C) (ri_all_positions ?L0).
    \<exists>u. (RIBRight # u,h) \<in> ?N"
    unfolding holepos using keep by blast
  have zero: "ri_proc_wf J U RIPZero" by (rule ri_proc_wf.WFZero, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have l0w: "ri_proc_wf J U ?L0" by (rule ri_proc_wf.WFPar, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact zero, fact iw)
  from ri_all_spectator_localize[OF residual ctx l0w origins] obtain D ps where
    dc: "ri_act_wf G T D J U" and addr: "ri_active_address D = ri_active_address ?C"
    and dis: "distinct ps" and sp: "set ps = ri_all_positions F0"
    and local_sc: "ri_sc G T P (ri_act_plug D ?L0)"
    and cuts: "\<forall>B. ri_proc_wf J U B \<longrightarrow>
      ri_all_cuts G T (ri_act_plug ?C B) (map (ri_route_at ?N \<circ> Cons RIBLeft) ps) (ri_act_plug D B)"
    by (elim exE conjE)
  note sx = ri_colour_left_list(2)[OF residual dis sp]
  note partition = ri_colour_side_partition[OF residual]
  have t_right: "?t \<in> ri_colour_side RIBRight ?N" unfolding ri_colour_side_def using keep by blast
  have outside: "set (map (ri_route_at ?N \<circ> Cons RIBLeft) ps) \<subseteq> ri_all_positions (ri_act_plug ?C RIPZero)"
    unfolding sx using partition t_right
    unfolding ri_all_plug_positions[where C="?C" and B="?L0"] holepos by blast
  have wc: "ri_all_cuts G T (ri_act_plug ?C W) (map (ri_route_at ?N \<circ> Cons RIBLeft) ps) (ri_act_plug D W)"
    by (rule mp, rule cuts[THEN spec], fact ww)
  have ns: "ri_proc_names W \<subseteq> ri_proc_names L" by (rule ri_causal_prim_names_subset, fact primitive)
  have recombine: "ri_sc G T (RIPPar F0 (ri_act_plug D W)) (ri_act_plug ?C W)"
    by (rule ri_causal_public_transfer_recombine, fact route, fact ctx, fact lw, fact lp, fact no,
      fact right_cut, fact residual, fact dis, fact sp, fact outside, fact ww, fact ns, fact wc)
  have terminal_W: "ri_sc G T (RIPPar F0 (ri_act_plug D W)) V"
    by (rule ri_sc.SCTrans, fact recombine, rule ri_sc_route_forget, fact post)
  have terminal: "ri_sc G T (RIPPar F0 (ri_act_plug D B)) V"
    by (rule terminal_W[unfolded we])
  have localI: "ri_sc G T P (ri_act_plug D ?I)"
    by (rule ri_sc.SCTrans, fact local_sc, rule ri_act_plug_sc, fact dc, rule ri_sc.SCSym, rule ri_colour_left_unit, fact iw)
  have result: "G a = Some RINameKind \<and> G m = Some K \<and>
    ri_all_cut G T F i F0 \<and> ri_sc G T F (RIPPar ?O F0) \<and>
    ri_act_wf G T D J U \<and> n \<notin> dom J \<and> ri_sc G T P (ri_act_plug D ?I) \<and>
    ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B \<and>
    ri_sc G T (RIPPar F0 (ri_act_plug D B)) V"
    by (rule conjI, fact ga, rule conjI, fact gm, rule conjI, fact cutF, rule conjI, fact expose,
      rule conjI, fact dc, rule conjI, fact nf, rule conjI, fact localI, rule conjI, fact graph, fact terminal)
  show ?thesis by (rule exI[where x=F0], rule exI[where x=D], fact result)
qed


section \<open>Causal Name Replay\<close>

(* Source theory: RI_Causal_Name_Replay (v1.1.0). Original body follows. *)

lemma ri_causal_name_replay_one:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (RIPNOut a m) S)"
    and field: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (RIPNOut a m) Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?O = "RIPNOut a m :: 'd ri_proc"
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF exposed]]
  have wo: "ri_proc_wf ?G T ?O" by (fact parts[THEN conjunct1])
  have co: "ri_config_rep G H T c ?O" by (rule ri_causal_rep_from_wf, fact cp, fact wo)
  obtain K where chan: "?G a = Some RINameKind" and obj: "?G m = Some K"
    using wo by (cases rule: ri_proc_wf.cases) (auto simp: ri_proc.eq_iff)
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] chan] obtain u where
    real: "ri_realize_ref c u = a" and decl: "ri_ref_kind G H u = Some RINameKind" by (elim exE conjE)
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] obj] obtain w where
    real_m: "ri_realize_ref c w = m" and decl_m: "ri_ref_kind G H w = Some K" by (elim exE conjE)
  let ?l = "RISNNOut u w"
  have ok: "ri_nb_ok G H T ?l" unfolding ri_nb_ok.simps
    using decl decl_m unfolding ri_refs_declared by simp
  have label: "ri_sem_output_label ?l" by simp
  have raw_out: "ri_lts k ?G T P (RIANOut a m) S" by (rule ri_nout_exposure_lts, fact exposed)
  have raw_label: "ri_lts k ?G T P (ri_nb_realize c ?l) S" by (simp only: ri_nb_realize.simps real real_m, fact raw_out)
  have attack0: "ri_nb_class_step k G H T (ri_config_class G H T c P) ?l
    (ri_config_class G H (ri_nb_target G H T ?l) c S)"
    by (rule ri_nb_class_step_intro, fact cp, fact ok, fact raw_label)
  have attack: "ri_nb_class_step k G H T (ri_config_class G H T c P) ?l (ri_config_class G H T c S)"
    by (fact attack0[unfolded ri_nb_target.simps])
  from field label attack obtain Z where weak: "ri_sem_weak_out k G H T (ri_config_class G H T c Q) ?l Z"
    and rel: "R G H T (ri_config_class G H T c S) Z" unfolding ri_nwss_out_at_def by blast
  from ri_sem_weak_out_rep[OF cq label ok, THEN iffD1, OF weak] obtain A B Q' where
    pre: "ri_red_star k ?G T Q A" and visible0: "ri_lts k ?G T A (ri_nb_realize c ?l) B"
    and post: "ri_red_star k ?G T B Q'" and eq: "Z = ri_config_class G H T c Q'" by (elim exE conjE)
  have visible: "ri_lts k ?G T A (RIANOut a m) B" by (fact visible0[unfolded ri_nb_realize.simps real real_m])
  have ca: "ri_config_rep G H T c A" by (rule ri_cpar_star_rep, fact cq, fact pre)
  have expose: "ri_sc ?G T A (RIPPar ?O B)" by (rule ri_lts_nout_exposure, fact visible)
  have cb: "ri_config_rep G H T c B"
    by (rule ri_causal_rep_from_wf, fact ca, rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, fact expose)
  have cq': "ri_config_rep G H T c Q'" by (rule ri_cpar_star_rep, fact cb, fact post)
  have eq_a: "ri_config_class G H T c A = ri_config_class G H T c (RIPPar ?O B)"
    by (rule ri_cpar_sc_class, fact ca, fact expose)
  have p0: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c A)"
    by (rule ri_sem_tau_star_raw_reverse, fact cq, fact pre)
  have p1: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar ?O B))
    (ri_config_class G H T c (RIPPar ?O Q'))"
    by (rule ri_sem_tau_star_raw_reverse, rule ri_cpar_rep, fact co, fact cb,
        rule ri_cpar_red_star_right, fact wo, fact post)
  have run: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?O Q'))"
    by (rule ri_sem_tau_star_trans, fact p0[unfolded eq_a], fact p1)
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact rel[unfolded eq], fact run)
qed


section \<open>Causal Name Receive Context\<close>

(* Source theory: RI_Causal_Name_Receive_Context (v1.1.0). Original body follows. *)

lemma ri_causal_receive_passive:
  assumes wf: "ri_proc_wf G T P" and nf: "n \<notin> dom G" and gm: "G m = Some K"
  shows "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P P"
proof -
  note fin = ri_proc_wf_finite[OF wf]
  have pair_at: "ri_subst_pair (G(n := Some K)) T G T (id(n := m)) RI_X"
    by (rule ri_name_completion_pair, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact nf, fact gm)
  have ext_at: "ri_ctx_extends G (G(n := Some K))" by (rule ri_ctx_fresh_extend, fact nf)
  have agree_at: "ri_maps_agree G T id RI_X (id(n := m)) RI_X" using nf unfolding ri_maps_agree_def by (auto simp: fun_upd_apply)
  show ?thesis
    by (rule ri_proc_subst_context_extension, rule ri_proc_subst_identity, fact wf, fact pair_at, fact ext_at,
        simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, simp add: ri_ctx_extends_def, fact agree_at)
qed

text \<open>Transport the original receive graph through the localized active
context. In particular, the graph is not replaced by a fresh totality
witness. The name map can identify n with an existing name m.\<close>
lemma ri_causal_receive_context:
  assumes ctx: "ri_act_wf G T C J U" and nf: "n \<notin> dom J" and gm: "G m = Some K"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
  shows "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X (ri_act_plug C A) (ri_act_plug C B)"
  using ctx nf gm graph
proof (induction rule: ri_act_wf.induct)
  case AHole show ?case unfolding ri_act_plug.simps by (fact AHole.prems(3))
next
  case (ALeft G T C J U P)
  have inner: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ALeft.IH, fact ALeft.prems(1), fact ALeft.prems(2), fact ALeft.prems(3))
  have nf0: "n \<notin> dom G" using ri_prefix_context_dom[OF ALeft.hyps(1)] ALeft.prems(1) by blast
  have passive_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P P"
    by (rule ri_causal_receive_passive, fact ALeft.hyps(2), fact nf0, fact ALeft.prems(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact inner, fact inner, fact passive_graph)
next
  case (ARight G T P C J U)
  have inner: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ARight.IH, fact ARight.prems(1), fact ARight.prems(2), fact ARight.prems(3))
  have nf0: "n \<notin> dom G" using ri_prefix_context_dom[OF ARight.hyps(2)] ARight.prems(1) by blast
  have passive_graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X P P"
    by (rule ri_causal_receive_passive, fact ARight.hyps(1), fact nf0, fact ARight.prems(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_subst.PSPar, rule ri_proc_subst_pair, fact inner, fact passive_graph, fact inner)
next
  case (ANew G T r L C J U)
  let ?E = "G(r := Some L)"
  have nf_big: "n \<notin> dom ?E" using ri_prefix_context_dom[OF ANew.hyps(4)] ANew.prems(1) by blast
  have nf0: "n \<notin> dom G" and rn: "r \<noteq> n" using nf_big unfolding ri_scope_dom_update by auto
  have gm_big: "?E m = Some K" by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact ANew.hyps(3), fact ANew.prems(2))
  have inner: "ri_proc_subst (?E(n := Some K)) T ?E T (id(n := m)) RI_X (ri_act_plug C A) (ri_act_plug C B)"
    by (rule ANew.IH, fact ANew.prems(1), fact gm_big, fact ANew.prems(3))
  have env_eq: "?E(n := Some K) = (G(n := Some K))(r := Some L)" by (rule ri_sc_update_comm, fact rn)
  have map_eq: "((id(n := m))(r := r)) = id(n := m)"
    by (rule ext, simp add: fun_upd_apply rn)
  have rf_big: "r \<notin> dom (G(n := Some K))" using rn ANew.hyps(3) unfolding ri_scope_dom_update by simp
  have pair_at: "ri_subst_pair (G(n := Some K)) T G T (id(n := m)) RI_X"
    by (rule ri_name_completion_pair, fact ANew.hyps(1), fact ANew.hyps(2), fact nf0, fact ANew.prems(2))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_proc_subst.PSNew, fact pair_at, fact rf_big, fact ANew.hyps(3), unfold map_eq, fact inner[unfolded env_eq])
qed

lemma ri_causal_nin_context:
  assumes ctx: "ri_act_wf G T C J U" and nf: "n \<notin> dom J" and ga: "G a = Some RINameKind"
    and aw: "ri_proc_wf (J(n := Some K)) U A"
  shows "ri_lts k G T (ri_act_plug C (RIPNIn a n K A)) (RIANIn a n K) (ri_act_plug C A)"
  using ctx nf ga aw
proof (induction rule: ri_act_wf.induct)
  case (AHole G T)
  have src: "ri_proc_wf G T (RIPNIn a n K A)"
    by (rule ri_proc_wf.WFNIn, fact AHole.hyps(1), fact AHole.hyps(2), fact AHole.prems(2), fact AHole.prems(1), fact AHole.prems(3))
  have form: "ri_lts_ok G T (RIPNIn a n K A) (RIANIn a n K) A"
    unfolding ri_lts_ok_def ri_action_wf.simps ri_action_nctx.simps ri_action_vctx.simps
    by (rule conjI, fact src, rule conjI, rule conjI, fact AHole.prems(2), fact AHole.prems(1), fact AHole.prems(3))
  show ?case unfolding ri_act_plug.simps
    by (rule ri_lts.LNIn, fact AHole.prems(2), fact AHole.prems(1), fact form)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps
    by (rule ri_nin_rebuild_par, rule ALeft.IH, fact ALeft.prems(1), fact ALeft.prems(2), fact ALeft.prems(3), fact ALeft.hyps(2))
next
  case (ARight G T P C J U)
  let ?I = "ri_act_plug C (RIPNIn a n K A)"
  let ?A = "ri_act_plug C A"
  have inner: "ri_lts k G T ?I (RIANIn a n K) ?A"
    by (rule ARight.IH, fact ARight.prems(1), fact ARight.prems(2), fact ARight.prems(3))
  have st: "ri_lts k G T (RIPPar ?I P) (RIANIn a n K) (RIPPar ?A P)"
    by (rule ri_nin_rebuild_par, fact inner, fact ARight.hyps(1))
  have pre: "ri_sc G T (RIPPar P ?I) (RIPPar ?I P)"
    by (rule ri_sc_par_comm_wf, fact ARight.hyps(1), rule ri_lts_source, fact inner)
  have nf0: "n \<notin> dom G" using ri_prefix_context_dom[OF ARight.hyps(2)] ARight.prems(1) by blast
  have ap: "ri_proc_wf (G(n := Some K)) T ?A"
    by (fact ri_lts_subject[OF inner, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have pp: "ri_proc_wf (G(n := Some K)) T P" by (rule ri_owner_weaken_one, fact ARight.hyps(1), fact nf0)
  have post: "ri_sc (G(n := Some K)) T (RIPPar ?A P) (RIPPar P ?A)"
    by (rule ri_sc_par_comm_wf, fact ap, fact pp)
  show ?case unfolding ri_act_plug.simps by (rule ri_nin_rebuild_cong, fact pre, fact st, fact post)
next
  case (ANew G T r L C J U)
  have nf_big: "n \<notin> dom (G(r := Some L))" using ri_prefix_context_dom[OF ANew.hyps(4)] ANew.prems(1) by blast
  have nf0: "n \<notin> dom G" and rn: "r \<noteq> n" using nf_big unfolding ri_scope_dom_update by auto
  have ga_big: "(G(r := Some L)) a = Some RINameKind"
    by (rule ri_ctx_extends_at, rule ri_ctx_fresh_extend, fact ANew.hyps(3), fact ANew.prems(2))
  have lab: "ri_action_wf G T (RIANIn a n K)" unfolding ri_action_wf.simps
    by (rule conjI, fact ANew.prems(2), fact nf0)
  show ?case unfolding ri_act_plug.simps
    by (rule ri_nin_rebuild_res, fact ANew.hyps(3), fact lab, fact rn,
      rule ANew.IH, fact ANew.prems(1), fact ga_big, fact ANew.prems(3))
qed

lemma ri_cpar_public_ncom_input:
  assumes red: "ri_red_cert k G T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and known_payload: "m \<in> dom G"
  shows "\<exists>S X Y. G a = Some RINameKind \<and> G m = Some K \<and>
    ri_all_cut G T F i S \<and> ri_sc G T F (RIPPar (RIPNOut a m) S) \<and>
    ri_lts k G T P (RIANIn a n K) X \<and>
    ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y \<and>
    ri_sc G T (RIPPar S Y) V"
proof -
  from ri_cpar_public_ncom_local[OF red leaf sender receiver known_payload] obtain S D where
    ga: "G a = Some RINameKind" and gm: "G m = Some K" and cut: "ri_all_cut G T F i S"
    and exp_at: "ri_sc G T F (RIPPar (RIPNOut a m) S)" and ctx: "ri_act_wf G T D J U"
    and nf: "n \<notin> dom J" and pre: "ri_sc G T P (ri_act_plug D (RIPNIn a n K A))"
    and graph: "ri_proc_subst (J(n := Some K)) U J U (id(n := m)) RI_X A B"
    and terminal: "ri_sc G T (RIPPar S (ri_act_plug D B)) V" by (elim exE conjE)
  have edge: "ri_lts k G T (ri_act_plug D (RIPNIn a n K A)) (RIANIn a n K) (ri_act_plug D A)"
    by (rule ri_causal_nin_context, fact ctx, fact nf, fact ga, rule ri_proc_subst_source, fact graph)
  have step: "ri_lts k G T P (RIANIn a n K) (ri_act_plug D A)"
    by (rule ri_nin_rebuild_cong, fact pre, fact edge, rule ri_sc.SCRef,
      fact ri_lts_subject[OF edge, unfolded ri_action_nctx.simps ri_action_vctx.simps])
  have full: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X (ri_act_plug D A) (ri_act_plug D B)"
    by (rule ri_causal_receive_context, fact ctx, fact nf, fact gm, fact graph)
  show ?thesis by (rule exI[where x=S], rule exI[where x="ri_act_plug D A"], rule exI[where x="ri_act_plug D B"],
      rule conjI, fact ga, rule conjI, fact gm, rule conjI, fact cut, rule conjI, fact exp_at,
      rule conjI, fact step, rule conjI, fact full, fact terminal)
qed


section \<open>Causal Public NCom Matching\<close>

(* Source theory: RI_Causal_Public_NCom_Matching (v1.1.0). Original body follows. *)

lemma ri_cpar_spectator_name_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes field: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
    and cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (RIPNOut a m) S)"
    and gm: "ri_chart_env G H c m = Some K"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) B"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T
      (ri_chart_env G H c) T (id(n := m)) RI_X B Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V"
  shows "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q)
      (ri_config_class G H T c (RIPPar (RIPNOut a m) Q')) \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar Y Q')) \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))"
proof -
  let ?G = "ri_chart_env G H c"
  let ?K = "RIPNOut a m :: 'd ri_proc"
  have ex: "\<exists>Q'. ri_config_rep G H T c Q' \<and>
    R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q') \<and>
    ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (rule ri_causal_name_replay_one, fact cp, fact cq, fact exposed, fact field)
  from ex obtain Q' where cq': "ri_config_rep G H T c Q'"
    and rel': "R G H T (ri_config_class G H T c S) (ri_config_class G H T c Q')"
    and replay: "ri_sem_tau_star k G H T (ri_config_class G H T c Q) (ri_config_class G H T c (RIPPar ?K Q'))"
    by (elim exE conjE)
  note parts = ri_completion_wf_par_components[OF ri_sc_target[OF exposed]]
  have wk: "ri_proc_wf ?G T ?K" by (fact parts[THEN conjunct1])
  have ws: "ri_proc_wf ?G T S" by (fact parts[THEN conjunct2])
  have wf: "ri_proc_wf ?G T F" by (rule ri_config_rep_proc, fact cf)
  have wq: "ri_proc_wf ?G T Q'" by (rule ri_config_rep_proc, fact cq')
  have ck: "ri_config_rep G H T c ?K" by (rule ri_causal_rep_from_wf, fact cp, fact wk)
  have cs: "ri_config_rep G H T c S" by (rule ri_causal_rep_from_wf, fact cp, fact ws)
  have replay_lift: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPPar F (RIPPar ?K Q')))"
    by (rule ri_causal_sem_star_par, fact cf, fact cq, rule ri_cpar_rep, fact ck, fact cq', fact replay)
  have sc: "ri_sc ?G T (RIPPar F (RIPPar ?K Q')) (RIPPar (RIPPar ?K F) Q')"
    by (rule ri_sc.SCTrans, rule ri_sc_par_swap_heads, fact wf, fact wk, fact wq,
        rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact wk, fact wf, fact wq)
  have source_eq: "ri_config_class G H T c (RIPPar F (RIPPar ?K Q')) =
    ri_config_class G H T c (RIPPar (RIPPar ?K F) Q')"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cf, rule ri_cpar_rep, fact ck, fact cq', fact sc)
  have recv: "ri_red k ?G T (RIPPar ?K F) Y"
    by (rule ri_lts_nin_full_red, fact step, fact gm, fact graph)
  have cy: "ri_config_rep G H T c Y" by (rule ri_cpar_red_rep, rule ri_cpar_rep, fact ck, fact cf, fact recv)
  have raw: "ri_red k ?G T (RIPPar (RIPPar ?K F) Q') (RIPPar Y Q')"
    by (rule ri_red.ActLeft, fact recv, fact wq)
  have final_step: "ri_sem_tau k G H T (ri_config_class G H T c (RIPPar (RIPPar ?K F) Q'))
    (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_sem_tau_rep[THEN iffD2], rule ri_cpar_rep, rule ri_cpar_rep, fact ck, fact cf, fact cq',
        rule exI[where x="RIPPar Y Q'"], rule conjI, fact raw, rule refl)
  have defender: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
    (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_sem_tau_star_trans, fact replay_lift[unfolded source_eq], rule ri_sem_tau_star_one, fact final_step)
  have end_sc: "ri_sc ?G T (RIPPar Y S) V"
    by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, rule ri_config_rep_proc, fact cy, fact ws, fact terminal)
  have end_eq: "ri_config_class G H T c (RIPPar Y S) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cy, fact cs, fact end_sc)
  have rel_end: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar Y S)) (ri_config_class G H T c (RIPPar Y Q'))"
    by (rule ri_cpar_imageI, fact cy, fact cs, fact cq', fact rel')
  show ?thesis by (rule exI[where x=Q'], rule conjI, fact cq', rule conjI, fact rel', rule conjI, fact replay,
      rule conjI, fact defender, fact rel_end[unfolded end_eq])
qed

text \<open>Known-input challenge with the actual localized receive graph.
The fixed residual Y is identified by the existing known-receive uniqueness
law, not by an independent choice of a matching attack endpoint.\<close>
lemma ri_cpar_actual_known_name_match:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (RIPNOut a m) S)"
    and ga: "ri_chart_env G H c a = Some RINameKind" and gm: "ri_chart_env G H c m = Some K"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V"
    and field: "ri_nwss_nin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  let ?G = "ri_chart_env G H c"
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] ga] obtain u where
    ua: "ri_realize_ref c u = a" and uk: "ri_ref_kind G H u = Some RINameKind" by (elim exE conjE)
  from ri_causal_chart_decl_inverse[OF ri_config_rep_chart[OF cp] gm] obtain w where
    wm: "ri_realize_ref c w = m" and wk: "ri_ref_kind G H w = Some K" by (elim exE conjE)
  have um: "u \<in> ri_refs G H" unfolding ri_refs_declared using uk by simp
  let ?X = "ri_config_class (G(n := Some K)) H T c X"
  let ?C = "ri_name_res_class G H T K n ?X"
  note opened = ri_nin_raw_open_at[OF cp step]
  have input: "ri_nin_res_step k G H T (ri_config_class G H T c P) u K ?C"
    by (rule ri_nin_res_step_rep[OF cp um, THEN iffD2], rule exI[where x=n], rule exI[where x=X],
      rule conjI, fact step[folded ua], rule refl)
  have raw: "ri_known_receive_raw G H T n K w c X Y" unfolding ri_known_receive_raw_def wm by (fact graph)
  have recv0: "ri_known_receive G H T n K w ?X (ri_config_class G H T c Y)"
    by (rule ri_known_receiveI, fact opened(2), fact wk, fact opened(1), fact raw)
  have carrier: "?C \<in> ri_name_res_carrier G H T K"
    by (rule ri_name_res_carrier_intro, fact opened(2), rule ri_config_class_member, fact opened(1))
  have recv: "ri_known_receive_res G H T K w ?C (ri_config_class G H T c Y)"
    unfolding ri_known_receive_res_def
    by (rule conjI, fact carrier, rule exI[where x=n], rule exI[where x="?X"], rule conjI, fact opened(3), fact recv0)
  have cs: "ri_config_rep G H T c S"
    by (rule ri_causal_rep_from_wf, fact cf, rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, fact exposed)
  have cy: "ri_config_rep G H T c Y" by (rule ri_causal_rep_from_wf, fact cp, rule ri_proc_subst_target, fact graph)
  from ri_cpar_mixed_known_input[OF cf cp cq cs exposed[folded ua wm] input wk recv field] obtain P' Q' where
    eq: "ri_config_class G H T c Y = ri_config_class G H T c P'"
    and attack: "ri_red k ?G T (RIPPar F P) (RIPPar S P')"
    and defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q))
      (ri_config_class G H T c (RIPPar S Q'))"
    and rel: "ri_cpar_image R G H T (ri_config_class G H T c (RIPPar S P')) (ri_config_class G H T c (RIPPar S Q'))" by (elim exE conjE)
  have cp': "ri_config_rep G H T c P'"
    by (rule ri_causal_rep_from_wf, fact cp, rule ri_completion_wf_par_components[THEN conjunct2], rule ri_red_subject, fact attack)
  have e: "ri_config_class G H T c (RIPPar S Y) = ri_config_class G H T c (RIPPar S P')"
    by (rule ri_cpar_representative, fact cy, fact cs, fact cp', fact eq)
  have terminal_eq: "ri_config_class G H T c (RIPPar S Y) = ri_config_class G H T c V"
    by (rule ri_cpar_sc_class, rule ri_cpar_rep, fact cs, fact cy, fact terminal)
  have end_eq: "ri_config_class G H T c V = ri_config_class G H T c (RIPPar S P')"
    by (rule trans[OF terminal_eq[symmetric] e])
  have final_rel: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar S Q'))"
    unfolding end_eq by (fact rel)
  show ?thesis by (rule exI, rule conjI, fact defend, fact final_rel)
qed

theorem ri_cpar_record_public_ncom_right_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and known_payload: "m \<in> dom (ri_chart_env G H c)"
    and field: "ri_nwss_nin_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_public_ncom_input[OF red leaf sender receiver known_payload] obtain S X Y where
    ga: "ri_chart_env G H c a = Some RINameKind" and gm: "ri_chart_env G H c m = Some K"
    and exposed: "ri_sc (ri_chart_env G H c) T F (RIPPar (RIPNOut a m) S)"
    and step: "ri_lts k (ri_chart_env G H c) T P (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V" by (elim exE conjE)
  show ?thesis by (rule ri_cpar_actual_known_name_match, fact cf, fact cp, fact cq, fact exposed,
    fact ga, fact gm, fact step, fact graph, fact terminal, fact field)
qed

theorem ri_cpar_record_public_ncom_left_match:
  assumes cf: "ri_config_rep G H T c F" and cp: "ri_config_rep G H T c P" and cq: "ri_config_rep G H T c Q"
    and red: "ri_red_cert k (ri_chart_env G H c) T (RIPPar F P) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n K A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBRight # i"
    and receiver: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
    and known_payload: "m \<in> dom (ri_chart_env G H c)"
    and field: "ri_nwss_out_at k R G H T (ri_config_class G H T c P) (ri_config_class G H T c Q)"
  shows "\<exists>Z. ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) Z \<and>
    ri_cpar_image R G H T (ri_config_class G H T c V) Z"
proof -
  from ri_cpar_swap_record[OF red leaf] obtain r' where
    swapped: "ri_red_cert k (ri_chart_env G H c) T (RIPPar P F) V r'"
    and eq: "ri_red_leaf r' = ri_red_leaf r"
    and sides: "\<forall>t l h. (t,l) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B)) \<longrightarrow>
      (ri_record_prefix_origin r t l = RIBLeft # h \<longrightarrow> ri_record_prefix_origin r' t l = RIBRight # h) \<and>
      (ri_record_prefix_origin r t l = RIBRight # h \<longrightarrow> ri_record_prefix_origin r' t l = RIBLeft # h)" by (elim exE conjE)
  have leaf': "ri_red_leaf r' = (J,U,L,W,RIBPNCom a m n K A B)" unfolding eq by (fact leaf)
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots (RIBPNCom a m n K A B))" by simp
  have send': "ri_record_prefix_origin r' RITagNOut [RIBLeft] = RIBLeft # i"
    using sides os sender by blast
  have recv': "ri_record_prefix_origin r' RITagNIn [RIBRight] = RIBRight # j"
    using sides ins receiver by blast
  from ri_cpar_public_ncom_input[OF swapped leaf' send' recv' known_payload] obtain S X Y where
    gm: "ri_chart_env G H c m = Some K"
    and exposed: "ri_sc (ri_chart_env G H c) T P (RIPPar (RIPNOut a m) S)"
    and step: "ri_lts k (ri_chart_env G H c) T F (RIANIn a n K) X"
    and graph: "ri_proc_subst ((ri_chart_env G H c)(n := Some K)) T (ri_chart_env G H c) T (id(n := m)) RI_X X Y"
    and terminal: "ri_sc (ri_chart_env G H c) T (RIPPar S Y) V" by (elim exE conjE)
  from ri_cpar_spectator_name_match[OF field cf cp cq exposed gm step graph terminal] obtain Q' where
    defend: "ri_sem_tau_star k G H T (ri_config_class G H T c (RIPPar F Q)) (ri_config_class G H T c (RIPPar Y Q'))"
    and rel: "ri_cpar_image R G H T (ri_config_class G H T c V) (ri_config_class G H T c (RIPPar Y Q'))" by (elim exE conjE)
  show ?thesis by (rule exI, rule conjI, fact defend, fact rel)
qed

end
