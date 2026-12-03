theory RI_Causal_Name_Ports
  imports RI_Causal_Tau_Coverage
begin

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

end
