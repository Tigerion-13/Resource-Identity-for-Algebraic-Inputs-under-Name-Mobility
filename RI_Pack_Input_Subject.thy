theory RI_Pack_Input_Subject
  imports RI_Pack_Actual_Discharge
begin

text \<open>Public subject and declared received kind of a selected name-input
occurrence. The continuation may contain other names; their presence
is not evidence of the actual input subject.\<close>

inductive ri_nin_port :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> 'd ri_kind \<Rightarrow> ri_name \<Rightarrow> bool" where
  RPIn: "ri_nin_port (RIPNIn a n r P) [] r a"
| RPLeft: "ri_nin_port P i r a \<Longrightarrow> ri_nin_port (RIPPar P Q) (RIBLeft # i) r a"
| RPRight: "ri_nin_port Q i r a \<Longrightarrow> ri_nin_port (RIPPar P Q) (RIBRight # i) r a"
| RPNew: "ri_nin_port P i r a \<Longrightarrow> a \<noteq> n \<Longrightarrow> ri_nin_port (RIPNew n K P) (RIBBody # i) r a"

lemma ri_nin_port_names:
  assumes h: "ri_nin_port P i r a"
  shows "a \<in> ri_proc_names P"
  using h
proof (induction rule: ri_nin_port.induct)
  case RPIn
  show ?case by (simp add: ri_names_nin)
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

lemma ri_nin_port_absent:
  assumes h: "a \<notin> ri_proc_names P"
  shows "\<not> ri_nin_port P i r a"
proof
  assume q: "ri_nin_port P i r a"
  have mem: "a \<in> ri_proc_names P" by (rule ri_nin_port_names, fact q)
  from h mem show False by (rule notE)
qed

lemma ri_nin_port_perm:
  fixes P :: "'d::fs ri_proc"
  assumes h: "ri_nin_port P i r a"
  shows "ri_nin_port (p \<bullet> P) i r (p \<bullet> a)"
  using h
proof (induction rule: ri_nin_port.induct)
  case RPIn
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_nin_port.RPIn)
next
  case RPLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_nin_port.RPLeft, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_nin_port.RPRight, fact RPRight.IH)
next
  case (RPNew P i r a n K)
  have ne: "p \<bullet> a \<noteq> p \<bullet> n" using RPNew.hyps(2) by (simp add: ri_boundary_perm_eq)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_nin_port.RPNew, fact RPNew.IH, fact ne)
qed

lemma ri_nin_port_perm_iff:
  "ri_nin_port (p \<bullet> P) i r (p \<bullet> a) \<longleftrightarrow> ri_nin_port P i r a"
proof (rule iffI)
  assume h: "ri_nin_port (p \<bullet> P) i r (p \<bullet> a)"
  have inverse_public: "ri_nin_port ((-p) \<bullet> (p \<bullet> P)) i r ((-p) \<bullet> (p \<bullet> a))"
    by (rule ri_nin_port_perm[where p="-p"], rule h)
  show "ri_nin_port P i r a"
    by (rule inverse_public[unfolded permute_minus_cancel])
next
  assume h: "ri_nin_port P i r a"
  show "ri_nin_port (p \<bullet> P) i r (p \<bullet> a)"
    by (rule ri_nin_port_perm[where p=p], rule h)
qed

lemma ri_nin_port_new_raw:
  assumes h: "ri_nin_port S i r a"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q j. S = RIPNew b L Q \<and> i = RIBBody # j \<and> ri_nin_port Q j r a \<and> a \<noteq> b)"
  using h
proof (induction rule: ri_nin_port.induct)
  case RPIn show ?case by (simp add: ri_proc.eq_iff)

next
  case RPLeft show ?case by (simp add: ri_proc.eq_iff)
next
  case RPRight show ?case by (simp add: ri_proc.eq_iff)
next
  case (RPNew P i r a n K)
  have chosen: "RIPNew n K P = RIPNew n K P \<and>
      RIBBody # i = RIBBody # i \<and>
      ri_nin_port P i r a \<and> a \<noteq> n"
    by (rule conjI, rule refl, rule conjI, rule refl,
        rule conjI, fact RPNew.hyps(1), fact RPNew.hyps(2))
  show ?case
    using chosen by blast
qed

lemma ri_nin_port_new:
  "ri_nin_port (RIPNew n K P) (RIBBody # i) r a \<longleftrightarrow> ri_nin_port P i r a \<and> a \<noteq> n"
proof
  assume h: "ri_nin_port (RIPNew n K P) (RIBBody # i) r a"
  have free_mem: "a \<in> ri_proc_names (RIPNew n K P)" by (rule ri_nin_port_names, fact h)
  have an: "a \<noteq> n" using free_mem unfolding ri_names_new by simp
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q" by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q j. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # j \<and> ri_nin_port Q j r a \<and> a \<noteq> b"
    by (rule mp, rule ri_nin_port_new_raw, fact h, fact shape)
  from raw obtain b L Q j where eq: "RIPNew n K P = RIPNew b L Q" and ij: "RIBBody # i = RIBBody # j"
    and q: "ri_nin_port Q j r a" and ab: "a \<noteq> b" by (elim exE conjE)
  have ji: "j = i" using ij by simp
  have qq: "ri_nin_port Q i r a" by (fact q[unfolded ji])
  have pp: "ri_nin_port P i r a"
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
    have moved: "ri_nin_port (?p \<bullet> Q) i r (?p \<bullet> a)" by (rule ri_nin_port_perm, fact qq)
    show ?thesis by (fact moved[unfolded body name])
  qed
  show "ri_nin_port P i r a \<and> a \<noteq> n" by (rule conjI, fact pp, fact an)
next
  assume h: "ri_nin_port P i r a \<and> a \<noteq> n"
  show "ri_nin_port (RIPNew n K P) (RIBBody # i) r a"
    by (rule ri_nin_port.RPNew, fact h[THEN conjunct1], fact h[THEN conjunct2])
qed

lemma ri_nin_port_left [simp]:
  "ri_nin_port (RIPPar P Q) (RIBLeft # i) r a \<longleftrightarrow> ri_nin_port P i r a"
  by (auto elim: ri_nin_port.cases intro: ri_nin_port.RPLeft simp: ri_proc.eq_iff)
lemma ri_nin_port_right [simp]:
  "ri_nin_port (RIPPar P Q) (RIBRight # i) r a \<longleftrightarrow> ri_nin_port Q i r a"
  by (auto elim: ri_nin_port.cases intro: ri_nin_port.RPRight simp: ri_proc.eq_iff)
lemma ri_nin_port_root [simp]:
  "ri_nin_port (RIPNIn b n K P :: 'd::fs ri_proc) i r a \<longleftrightarrow>
    i = [] \<and> r = K \<and> a = b"
proof (rule iffI)
  assume h: "ri_nin_port (RIPNIn b n K P :: 'd ri_proc) i r a"
  show "i = [] \<and> r = K \<and> a = b"
    using h by (auto elim: ri_nin_port.cases simp: ri_proc.eq_iff)
next
  assume h: "i = [] \<and> r = K \<and> a = b"
  have ii: "i = []" and rr: "r = K" and aa: "a = b" using h by blast+
  show "ri_nin_port (RIPNIn b n K P :: 'd ri_proc) i r a"
    unfolding ii rr aa by (rule ri_nin_port.RPIn)
qed

lemma ri_nin_port_nonin:
  "\<not> ri_nin_port (RIPZero :: 'd::fs ri_proc) i r a"
  "\<not> ri_nin_port (RIPVOut b v :: 'd::fs ri_proc) i r a"
  "\<not> ri_nin_port (RIPNOut b n :: 'd::fs ri_proc) i r a"
  "\<not> ri_nin_port (RIPVIn e x P) i r a"
  "\<not> ri_nin_port (RIPNGuard c P) i r a"
  "\<not> ri_nin_port (RIPVGuard d P) i r a"
  "\<not> ri_nin_port (RIPRep P) i r a"
  by (auto elim: ri_nin_port.cases simp: ri_proc.eq_iff)

lemma ri_sc_nin_port:
  assumes sc: "ri_all_sc_route G T P Q c M" and pair: "(i,j) \<in> M"
  shows "ri_nin_port P i u a \<longleftrightarrow> ri_nin_port Q j u a"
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
  have e1: "ri_nin_port P i u a \<longleftrightarrow> ri_nin_port Q b u a"
    by (rule SCTrans.IH(1), fact l)
  have e2: "ri_nin_port Q b u a \<longleftrightarrow> ri_nin_port R j u a"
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
  show ?case using SCNewComm.prems by (auto simp: ri_nin_port_new)
next
  case SCExtr
  note no = ri_nin_port_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems by (auto simp: ri_nin_port_new no)
next
  case SCAlgOut
  show ?case by (simp add: ri_nin_port_nonin)
next
  case SCAlgNGuard
  show ?case by (simp add: ri_nin_port_nonin)
next
  case SCAlgVGuard
  show ?case by (simp add: ri_nin_port_nonin)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case by (simp add: ri_nin_port_nonin)
next
  case SCNew
  show ?case using SCNew.prems SCNew.IH by (auto simp: ri_nin_port_new)
next
  case SCNIn
  show ?case using SCNIn.prems by simp
next
  case SCVIn
  show ?case by (simp add: ri_nin_port_nonin)
next
  case SCNGuard
  show ?case by (simp add: ri_nin_port_nonin)
next
  case SCVGuard
  show ?case by (simp add: ri_nin_port_nonin)
qed

lemma ri_nin_port_plug_iff:
  "ri_nin_port (ri_act_plug C B) (ri_active_address C @ i) K a \<longleftrightarrow>
    ri_nin_port B i K a \<and> a \<notin> ri_boundary_binders C"
proof (induction C)
  case Nil show ?case by simp
next
  case (Cons f C)
  show ?case by (cases f) (simp_all add: Cons.IH ri_nin_port_new conj_assoc conj_left_commute conj_commute)
qed

end
