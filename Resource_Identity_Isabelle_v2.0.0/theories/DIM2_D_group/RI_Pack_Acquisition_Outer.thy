theory RI_Pack_Acquisition_Outer
  imports RI_Pack_Actual_Discharge
begin

section \<open>Pack Input Subject\<close>

(* Source theory: RI_Pack_Input_Subject (v1.1.0). Original body follows. *)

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


section \<open>Pack Acquisition Selection\<close>

(* Source theory: RI_Pack_Acquisition_Selection (v1.1.0). Original body follows. *)

text \<open>The two ports of a trigger are read at the same occurrence.
  In particular a payload cannot be taken from a different trigger.\<close>
lemma ri_pack_output_pair:
  assumes sub: "ri_nport_public (ri_pack_outputs c t hs :: 'd::fs ri_proc) i False a"
    and obj: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) i True m"
  shows "\<exists>h\<in>set hs. a = t h \<and> m = c h"
  using sub obj
proof (induction hs arbitrary: i)
  case Nil show ?case using Nil.prems by (simp add: ri_nport_public_nonout)
next
  case (Cons h hs)
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Head = "RIPNOut (t h) (c h) :: 'd ri_proc"
  have s: "ri_nport_public (RIPPar ?Head ?F) i False a"
    by (fact Cons.prems(1)[unfolded ri_pack_outputs.simps])
  have o: "ri_nport_public (RIPPar ?Head ?F) i True m"
    by (fact Cons.prems(2)[unfolded ri_pack_outputs.simps])
  from ri_nport_par_cases[OF s] show ?case
  proof (elim disjE exE conjE)
    fix j assume ix: "i = RIBLeft # j" and hsub: "ri_nport_public ?Head j False a"
    have hobj: "ri_nport_public ?Head j True m" using o unfolding ix by simp
    have aa: "a = t h" and mm: "m = c h" using hsub hobj by simp_all
    show ?thesis using aa mm by auto
  next
    fix j assume ix: "i = RIBRight # j" and ssub: "ri_nport_public ?F j False a"
    have sobj: "ri_nport_public ?F j True m" using o unfolding ix by simp
    from Cons.IH[OF ssub sobj] obtain r where hm: "r \<in> set hs" and a: "a = t r" and m: "m = c r" by (elim bexE conjE)
    show ?thesis using hm a m by auto
  qed
qed

lemma ri_pack_output_no_private:
  assumes port: "ri_nport_public (ri_pack_outputs c t hs :: 'd::fs ri_proc) i False a"
  shows "\<not> ri_leaf_shared (ri_pack_outputs c t hs :: 'd ri_proc) i i"
  using port
proof (induction hs arbitrary: i)
  case Nil show ?case using Nil.prems by (simp add: ri_nport_public_nonout)
next
  case (Cons h hs)
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Head = "RIPNOut (t h) (c h) :: 'd ri_proc"
  have s: "ri_nport_public (RIPPar ?Head ?F) i False a"
    by (fact Cons.prems[unfolded ri_pack_outputs.simps])
  from ri_nport_par_cases[OF s] show ?case
  proof (elim disjE exE conjE)
    fix j assume ix: "i = RIBLeft # j" and port: "ri_nport_public ?Head j False a"
    have no: "\<not> ri_leaf_shared ?Head j j" by (rule ri_leaf_shared_root, simp)
    show ?thesis unfolding ri_pack_outputs.simps ix by (simp only: ri_leaf_shared_left, fact no)
  next
    fix j assume ix: "i = RIBRight # j" and port: "ri_nport_public ?F j False a"
    have no: "\<not> ri_leaf_shared ?F j j" by (rule Cons.IH, fact port)
    show ?thesis unfolding ri_pack_outputs.simps ix by (simp only: ri_leaf_shared_right, fact no)
  qed
qed

text \<open>Cutting the prescribed trigger occurrence removes precisely its
  list entry (up to the original typed parallel unit). This is not
  cancellation from parallel structural equivalence.\<close>
lemma ri_pack_output_selected_cut:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (ri_pack_outputs c t hs)"
    and dist: "distinct hs" and inj: "inj_on t (set hs)"
    and hm: "h \<in> set hs"
    and port: "ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) i False (t h)"
  shows "\<exists>F0. ri_all_cut G T (ri_pack_outputs c t hs) i F0 \<and>
    ri_sc G T F0 (ri_pack_outputs c t (remove1 h hs))"
  using wf dist inj hm port
proof (induction hs arbitrary: i)
  case Nil show ?case using Nil.prems(4) by simp
next
  case (Cons r hs)
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Head = "RIPNOut (t r) (c r) :: 'd ri_proc"
  note parts = ri_completion_wf_par_components[OF Cons.prems(1)[unfolded ri_pack_outputs.simps]]
  have ow: "ri_proc_wf G T ?Head" by (fact parts[THEN conjunct1])
  have fw: "ri_proc_wf G T ?F" by (fact parts[THEN conjunct2])
  have s: "ri_nport_public (RIPPar ?Head ?F) i False (t h)"
    by (fact Cons.prems(5)[unfolded ri_pack_outputs.simps])
  from ri_nport_par_cases[OF s] show ?case
  proof (elim disjE exE conjE)
    fix j assume ix: "i = RIBLeft # j" and p: "ri_nport_public ?Head j False (t h)"
    have jj: "j = []" and eq: "t h = t r" using p by simp_all
    have rm: "r \<in> set (r # hs)" by simp
    have hr: "h = r" by (rule inj_onD, fact Cons.prems(3), fact eq, fact Cons.prems(4), fact rm)
    have c0: "ri_all_cut G T ?Head [] RIPZero" by (rule ri_all_cut_root, fact ow, simp)
    have cut: "ri_all_cut G T (RIPPar ?Head ?F) (RIBLeft # []) (RIPPar RIPZero ?F)"
      by (rule ri_all_cut_left, fact c0, fact fw)
    have zw: "ri_proc_wf G T (RIPZero :: 'd ri_proc)" by (rule ri_all_cut_typed, fact c0)
    have sc: "ri_sc G T (RIPPar RIPZero ?F) ?F"
      by (rule ri_sc.SCTrans, rule ri_sc_par_comm_wf, fact zw, fact fw, rule ri_sc_par_unit, fact fw)
    have cfull: "ri_all_cut G T (ri_pack_outputs c t (r # hs)) i (RIPPar RIPZero ?F)"
      unfolding ri_pack_outputs.simps ix jj by (fact cut)
    have eqtail: "remove1 h (r # hs) = hs" using hr by simp
    show ?thesis unfolding eqtail by (rule exI[where x="RIPPar RIPZero ?F"], rule conjI, fact cfull, fact sc)
  next
    fix j assume ix: "i = RIBRight # j" and p: "ri_nport_public ?F j False (t h)"
    have mem: "t h \<in> t ` set hs" by (rule ri_pack_outputs_subject, fact p)
    from mem obtain q where qm: "q \<in> set hs" and eq0: "t h = t q" by (elim imageE)
    have eq: "t q = t h" by (rule eq0[symmetric])
    have qbig: "q \<in> set (r # hs)" using qm by simp
    have qh: "q = h" by (rule inj_onD, fact Cons.prems(3), fact eq, fact qbig, fact Cons.prems(4))
    have ht: "h \<in> set hs" by (fact qm[unfolded qh])
    have dt: "distinct hs" and nr: "r \<notin> set hs" using Cons.prems(2) by simp_all
    have ne: "r \<noteq> h" using nr ht by auto
    have it: "inj_on t (set hs)" using Cons.prems(3) unfolding inj_on_def by auto
    from Cons.IH[OF fw dt it ht p] obtain F0 where cut: "ri_all_cut G T ?F j F0"
      and sc: "ri_sc G T F0 (ri_pack_outputs c t (remove1 h hs))" by (elim exE conjE)
    have full: "ri_all_cut G T (ri_pack_outputs c t (r # hs)) i (RIPPar ?Head F0)"
      unfolding ri_pack_outputs.simps ix by (rule ri_all_cut_right, fact cut, fact ow)
    have tail: "remove1 h (r # hs) = r # remove1 h hs" using ne by simp
    have terminal: "ri_sc G T (RIPPar ?Head F0) (ri_pack_outputs c t (remove1 h (r # hs)))"
      unfolding tail ri_pack_outputs.simps by (rule ri_sc_par_right, fact ow, fact sc)
    show ?thesis by (rule exI[where x="RIPPar ?Head F0"], rule conjI, fact full, fact terminal)
  qed
qed

text \<open>Actual crossing communication into a pending observer. The
  prescribed trigger is recovered from the original pre-SC route, not
  selected by a fresh exposure of a similar output.\<close>
lemma ri_pack_pending_cross_selection:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n D A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and fresh: "t h \<notin> ri_proc_names P" and inj: "inj_on t (set hs)" and hm: "h \<in> set hs"
  shows "a = t h \<and> m = c h \<and> D = K \<and> G m = Some K \<and>
    (\<exists>l. i = RIBLeft # l \<and> ri_nport_public (ri_pack_outputs c t hs :: 'd ri_proc) l False a)"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K Body"
  let ?C = "ri_red_path r"
  let ?s = "ri_active_address ?C @ [RIBLeft]"
  let ?d = "ri_active_address ?C @ [RIBRight]"
  from ri_cpar_ncom_boundary[OF red leaf sender recv] obtain d0 q M where
    le: "L = RIPPar (RIPNOut a m) (RIPNIn a n D A)"
    and af: "a \<notin> ri_boundary_binders ?C"
    and route: "ri_all_sc_route G T (RIPPar (RIPPar ?F P) ?Z) (ri_act_plug ?C L) d0 M"
    and sp: "(RIBLeft # i,?s) \<in> M" and rp: "(RIBRight # j,?d) \<in> M"
    and post_route: "ri_sc_route G T (ri_act_plug ?C W) V q (ri_red_post_route r)"
    and out: "ri_nport_public (RIPPar ?F P) i False a"
    and obj: "if m \<in> ri_boundary_binders ?C then m \<notin> dom G \<and> J m = Some D
      else G m = Some D \<and> ri_nport_public (RIPPar ?F P) i True m \<and>
        \<not> ri_leaf_shared (ri_act_plug ?C L) ?s ?s" by (elim exE conjE)
  have loc: "ri_nin_port L [RIBRight] D a" unfolding le by simp
  have dest: "ri_nin_port (ri_act_plug ?C L) ?d D a"
    by (rule ri_nin_port_plug_iff[THEN iffD2], rule conjI, fact loc, fact af)
  have source_at: "ri_nin_port (RIPPar (RIPPar ?F P) ?Z) (RIBRight # j) D a"
    by (rule ri_sc_nin_port[OF route rp, THEN iffD2], fact dest)
  have ap: "a = t h" and dk: "D = K" using source_at by simp_all
  have left: "\<exists>l. i = RIBLeft # l \<and> ri_nport_public ?F l False a"
  proof -
    from ri_nport_par_cases[OF out] show ?thesis
    proof (elim disjE exE conjE)
      fix l assume ix: "i = RIBLeft # l" and p: "ri_nport_public ?F l False a"
      show ?thesis by (rule exI[where x=l], rule conjI, fact ix, fact p)
    next
      fix l assume ix: "i = RIBRight # l" and p: "ri_nport_public P l False a"
      have bad: "t h \<in> ri_proc_names P" by (rule ri_nport_public_names, fact p[unfolded ap])
      show ?thesis by (rule FalseE, rule notE[OF fresh bad])
    qed
  qed
  from left obtain l where ix: "i = RIBLeft # l" and sub: "ri_nport_public ?F l False a" by (elim exE conjE)
  have no: "\<not> ri_leaf_shared ?F l l" by (rule ri_pack_output_no_private, fact sub)
  have no_source: "\<not> ri_leaf_shared (RIPPar (RIPPar ?F P) ?Z) (RIBLeft # i) (RIBLeft # i)"
    unfolding ix by (simp only: ri_leaf_shared_left, fact no)
  have mf: "m \<notin> ri_boundary_binders ?C"
  proof
    assume hit: "m \<in> ri_boundary_binders ?C"
    have root: "ri_leaf_public L [RIBLeft] m" unfolding le by (simp add: ri_leaf_public_root ri_names_nout)
    have sh: "ri_leaf_shared (ri_act_plug ?C L) ?s ?s" by (rule ri_leaf_bind_pair, fact root, fact root, fact hit)
    have sh0: "ri_leaf_shared (RIPPar (RIPPar ?F P) ?Z) (RIBLeft # i) (RIBLeft # i)"
      by (rule ri_sc_leaf_shared[OF route sp sp, THEN iffD2], fact sh)
    show False by (rule notE[OF no_source sh0])
  qed
  have both: "G m = Some D \<and> ri_nport_public (RIPPar ?F P) i True m \<and> \<not> ri_leaf_shared (ri_act_plug ?C L) ?s ?s"
    using obj mf by simp
  have pay: "ri_nport_public ?F l True m" using both unfolding ix by simp
  from ri_pack_output_pair[OF sub pay] obtain z where zm: "z \<in> set hs" and tz: "a = t z" and cz: "m = c z" by (elim bexE conjE)
  have eq: "t z = t h" by (rule trans, rule tz[symmetric], fact ap)
  have zh: "z = h" by (rule inj_onD, fact inj, fact eq, fact zm, fact hm)
  have mm: "m = c h" by (fact cz[unfolded zh])
  have gm: "G m = Some K" by (fact both[THEN conjunct1, unfolded dk])
  show ?thesis by (rule conjI, fact ap, rule conjI, fact mm, rule conjI, fact dk, rule conjI, fact gm, fact left)
qed

text \<open>Retain the actual receiver residual and substitution graph.
  The sender cut is proved equal to the specific trigger cut. The input
  binder of the LTS residual need not be the printed pending binder.\<close>
theorem ri_pack_pending_cross_actual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red_cert k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,RIBPNCom a m n D A B)"
    and sender: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    and fresh: "t h \<notin> ri_proc_names P" and inj: "inj_on t (set hs)" and hm: "h \<in> set hs" and dist: "distinct hs"
  shows "a = t h \<and> m = c h \<and> D = K \<and>
    (\<exists>X Y. ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V)"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K Body"
  note selection = ri_pack_pending_cross_selection[OF red leaf sender recv fresh inj hm]
  have aa: "a = t h" and mm: "m = c h" and dk: "D = K" and gm: "G m = Some K" using selection by blast+
  from selection obtain l where ix: "i = RIBLeft # l" and port: "ri_nport_public ?F l False a" by blast
  have mem: "m \<in> dom G" by (rule domI, fact gm)
  from ri_cpar_public_ncom_input[OF red leaf sender recv mem] obtain S X Y where
    cut: "ri_all_cut G T (RIPPar ?F P) i S"
    and st: "ri_lts k G T ?Z (RIANIn a n D) X"
    and graph: "ri_proc_subst (G(n := Some D)) T G T (id(n := m)) RI_X X Y"
    and post: "ri_sc G T (RIPPar S Y) V" by (elim exE conjE)
  note parts = ri_completion_wf_par_components[OF ri_all_cut_source[OF cut]]
  from ri_pack_output_selected_cut[OF parts[THEN conjunct1] dist inj hm port[unfolded aa]] obtain F0 where
    fc: "ri_all_cut G T ?F l F0" and fs: "ri_sc G T F0 (ri_pack_outputs c t (remove1 h hs))" by (elim exE conjE)
  have cut0: "ri_all_cut G T (RIPPar ?F P) i (RIPPar F0 P)"
    unfolding ix by (rule ri_all_cut_left, fact fc, fact parts[THEN conjunct2])
  have ss: "S = RIPPar F0 P" by (rule ri_all_cut_unique, fact cut, fact cut0)
  have left_at: "ri_sc G T (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) S"
    unfolding ss by (rule ri_sc_par_left, rule ri_sc.SCSym, fact fs, fact parts[THEN conjunct2])
  have terminal: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V"
    by (rule ri_sc.SCTrans, rule ri_sc_par_left, fact left_at, rule ri_proc_subst_target, fact graph, fact post)
  have package: "ri_lts k G T ?Z (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V"
    by (rule conjI, fact st[unfolded aa dk], rule conjI, fact graph[unfolded dk mm], fact terminal)
  show ?thesis by (rule conjI, fact aa, rule conjI, fact mm, rule conjI, fact dk, rule exI[where x=X], rule exI[where x=Y], fact package)
qed


section \<open>Pack Acquisition Phases\<close>

(* Source theory: RI_Pack_Acquisition_Phases (v1.1.0). Original body follows. *)

lemma ri_pack_pending_slot_left:
  assumes red: "ri_red_cert k G T (RIPPar F (RIPNIn a b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and slot: "(tag,i) \<in> set (ri_primitive_slots p)" and ne: "tag \<noteq> RITagNIn"
  shows "\<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
proof -
  have pos: "ri_record_prefix_origin r tag i \<in> ri_prefix_positions tag (RIPPar F (RIPNIn a b K Body))"
    by (rule ri_record_prefix_slot_pair(3), fact red, fact leaf, fact slot)
  have empty: "ri_prefix_positions tag (RIPNIn a b K Body) = {}"
    using ne by (simp add: ri_prefix_positions_nin)
  from ri_cpar_slot_side[OF red leaf slot] show ?thesis
  proof (elim disjE)
    assume ex: "\<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
    show ?thesis by (fact ex)
  next
    assume ex: "\<exists>j. ri_record_prefix_origin r tag i = RIBRight # j"
    from ex obtain j where at: "ri_record_prefix_origin r tag i = RIBRight # j" by (elim exE)
    have False
      using pos unfolding at ri_prefix_positions_par empty ri_path_prefix_def
      by auto
    then show ?thesis by (rule FalseE)
  qed
qed

lemma ri_pack_pending_record_cases:
  assumes red: "ri_red_cert k G T (RIPPar F (RIPNIn a b K Body)) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
  shows "(\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j) \<or>
    (\<exists>u m n D A B i j. p = RIBPNCom u m n D A B \<and>
      ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j)"
proof (cases "\<exists>u m n D A B. p = RIBPNCom u m n D A B")
  case False
  have every: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
  proof (intro ballI)
    fix z assume mem: "z \<in> set (ri_primitive_slots p)"
    obtain tag i where z: "z = (tag,i)" by (cases z) auto
    have slot: "(tag,i) \<in> set (ri_primitive_slots p)" by (fact mem[unfolded z])
    have ne: "tag \<noteq> RITagNIn" using False slot by (cases p) auto
    have ex: "\<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
      by (rule ri_pack_pending_slot_left, fact red, fact leaf, fact slot, fact ne)
    show "(case z of (tag,i) \<Rightarrow> \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j)" using ex unfolding z by simp
  qed
  show ?thesis by (rule disjI1, fact every)
next
  case True
  from True obtain u m n D A B where pe: "p = RIBPNCom u m n D A B" by (elim exE)
  have os: "(RITagNOut,[RIBLeft]) \<in> set (ri_primitive_slots p)" unfolding pe by simp
  have ins: "(RITagNIn,[RIBRight]) \<in> set (ri_primitive_slots p)" unfolding pe by simp
  have ne: "RITagNOut \<noteq> RITagNIn" by simp
  from ri_pack_pending_slot_left[OF red leaf os ne] obtain i where send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
    by (elim exE)
  from ri_cpar_slot_side[OF red leaf ins] show ?thesis
  proof (elim disjE exE)
    fix j assume rc: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBLeft # j"
    have every: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
      unfolding pe using send rc by simp
    show ?thesis by (rule disjI1, fact every)
  next
    fix j assume rc: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    show ?thesis by (rule disjI2, rule exI[where x=u], rule exI[where x=m], rule exI[where x=n],
      rule exI[where x=D], rule exI[where x=A], rule exI[where x=B], rule exI[where x=i], rule exI[where x=j],
      rule conjI, fact pe, rule conjI, fact send, fact rc)
  qed
qed

lemma ri_pack_pending_internal:
  assumes red: "ri_red_cert k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z) V r"
    and leaf: "ri_red_leaf r = (J,U,L,W,p)"
    and left: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}"
  shows "\<exists>A. ri_red k G T P A \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) Z) V"
proof -
  from ri_cpar_swap_record[OF red leaf] obtain r0 where r0: "ri_red_cert k G T (RIPPar Z (RIPPar (ri_pack_outputs c t hs) P)) V r0"
    and le: "ri_red_leaf r0 = ri_red_leaf r"
    and origins: "\<forall>t i j. (t,i) \<in> set (ri_primitive_slots p) \<longrightarrow>
      (ri_record_prefix_origin r t i = RIBLeft # j \<longrightarrow> ri_record_prefix_origin r0 t i = RIBRight # j) \<and>
      (ri_record_prefix_origin r t i = RIBRight # j \<longrightarrow> ri_record_prefix_origin r0 t i = RIBLeft # j)" by (elim exE conjE)
  have l0: "ri_red_leaf r0 = (J,U,L,W,p)" by (rule trans, fact le, fact leaf)
  have right: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r0 tag i = RIBRight # j"
  proof (intro ballI)
    fix z assume mem: "z \<in> set (ri_primitive_slots p)"
    obtain tag i where eq: "z = (tag,i)" by (cases z) auto
    have slot: "(tag,i) \<in> set (ri_primitive_slots p)" by (fact mem[unfolded eq])
    from left slot obtain j where old: "ri_record_prefix_origin r tag i = RIBLeft # j" by auto
    have new: "ri_record_prefix_origin r0 tag i = RIBRight # j" using origins slot old by blast
    show "(case z of (tag,i) \<Rightarrow> \<exists>j. ri_record_prefix_origin r0 tag i = RIBRight # j)" unfolding eq using new by auto
  qed
  from ri_cpar_actual_internal_right[OF r0 l0 right] obtain C B where ctx: "ri_act_wf G T C J U"
    and body: "ri_red k G T (RIPPar (ri_pack_outputs c t hs) P) B"
    and post: "ri_sc G T (RIPPar Z B) V" by (elim exE conjE)
  from ri_pack_outputs_red_reflect[OF body fresh] obtain A where step_at: "ri_red k G T P A"
    and terminal: "ri_sc G T (RIPPar (ri_pack_outputs c t hs) A) B" by (elim exE conjE)
  have zw: "ri_proc_wf G T Z" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_source, fact post)
  have first: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) Z) (RIPPar Z (RIPPar (ri_pack_outputs c t hs) A))"
    by (rule ri_sc_par_comm_wf, rule ri_sc_source, fact terminal, fact zw)
  have middle: "ri_sc G T (RIPPar Z (RIPPar (ri_pack_outputs c t hs) A)) (RIPPar Z B)"
    by (rule ri_sc_par_right, fact zw, fact terminal)
  have last: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) Z) V"
    by (rule ri_sc.SCTrans, fact first, rule ri_sc.SCTrans, fact middle, fact post)
  show ?thesis by (rule exI[where x=A], rule conjI, fact step_at, fact last)
qed

text \<open>Exhaustive one-step reflection while a single handle reader is
  pending. The acquisition alternative retains the actual input LTS
  residual and its receive graph, not a guessed observer derivative.\<close>
theorem ri_pack_pending_step:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes red: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body)) V"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}" and inj: "inj_on t (set hs)" and hm: "h \<in> set hs" and dist: "distinct hs"
  shows "(\<exists>A. ri_red k G T P A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) V) \<or>
    (\<exists>n X Y. ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V)"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K Body"
  have tf: "t h \<notin> ri_proc_names P" using fresh hm by blast
  from ri_red_cert_iff[THEN iffD1, OF red] obtain r where cert: "ri_red_cert k G T (RIPPar (RIPPar ?F P) ?Z) V r" by (elim exE)
  from ri_red_cert_normalize[OF cert] obtain J U L W p d q where leaf: "ri_red_leaf r = (J,U,L,W,p)"
    unfolding ri_red_routed_exposure_def by blast
  from ri_pack_pending_record_cases[OF cert leaf] show ?thesis
  proof (elim disjE)
    assume left: "\<forall>(tag,i)\<in>set (ri_primitive_slots p). \<exists>j. ri_record_prefix_origin r tag i = RIBLeft # j"
    show ?thesis by (rule disjI1, rule ri_pack_pending_internal, fact cert, fact leaf, fact left, fact fresh)
  next
    assume cross: "\<exists>u m n D A B i j. p = RIBPNCom u m n D A B \<and>
      ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i \<and>
      ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j"
    from cross obtain u m n D A B i j where pe: "p = RIBPNCom u m n D A B"
      and send: "ri_record_prefix_origin r RITagNOut [RIBLeft] = RIBLeft # i"
      and recv: "ri_record_prefix_origin r RITagNIn [RIBRight] = RIBRight # j" by (elim exE conjE)
    have lf: "ri_red_leaf r = (J,U,L,W,RIBPNCom u m n D A B)" by (fact leaf[unfolded pe])
    from ri_pack_pending_cross_actual[OF cert lf send recv tf inj hm dist] obtain X Y where
      st: "ri_lts k G T ?Z (RIANIn (t h) n K) X"
      and graph: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
      and sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) P) Y) V" by blast
    show ?thesis by (rule disjI2, rule exI[where x=n], rule exI[where x=X], rule exI[where x=Y],
        rule conjI, fact st, rule conjI, fact graph, fact sc)
  qed
qed

text \<open>First acquisition along an arbitrary finite opened path. Before
  that edge all steps are reflected to the original body. A suffix is
  deliberately retained, since it can contain genuine body steps.\<close>
theorem ri_pack_pending_star_cases:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes wf: "ri_proc_wf G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body))"
    and fresh: "t ` set hs \<inter> ri_proc_names P = {}" and inj: "inj_on t (set hs)" and hm: "h \<in> set hs" and dist: "distinct hs"
    and path: "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) (RIPNIn (t h) b K Body)) V"
  shows "(\<exists>A. ri_red_star k G T P A \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) V) \<or>
    (\<exists>A n X Y B. ri_red_star k G T P A \<and>
      ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) B \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) B \<and>
      ri_red_star k G T B V)"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule disjI1, rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, rule ri_sc.SCRef, fact wf)
next
  case (step W V)
  from step.IH show ?case
  proof (elim disjE)
    assume pending: "\<exists>A. ri_red_star k G T P A \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) W"
    from pending obtain A where run: "ri_red_star k G T P A" and sc: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) W" by (elim exE conjE)
    have edge: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) V"
      by (rule ri_red.RedCong, fact sc, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
    have names: "ri_proc_names A \<subseteq> ri_proc_names P" by (rule ri_red_star_names_subset, fact run)
    have af: "t ` set hs \<inter> ri_proc_names A = {}" using names fresh by blast
    have step_cases:
      "(\<exists>A0. ri_red k G T A A0 \<and>
        ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A0) (RIPNIn (t h) b K Body)) V) \<or>
       (\<exists>n X Y. ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
        ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
        ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) V)"
      by (rule ri_pack_pending_step[where k=k and G=G and T=T and c=c and t=t
            and hs=hs and P=A and h=h and b=b and K=K and Body=Body and V=V],
          fact edge, fact af, fact inj, fact hm, fact dist)
    from step_cases show ?thesis
    proof (elim disjE)
      assume ex: "\<exists>A0. ri_red k G T A A0 \<and> ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A0) (RIPNIn (t h) b K Body)) V"
      from ex obtain A0 where e: "ri_red k G T A A0" and t0: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A0) (RIPNIn (t h) b K Body)) V" by (elim exE conjE)
      have path0: "ri_red_star k G T P A0" by (rule rtranclp.rtrancl_into_rtrancl, fact run, fact e)
      show ?thesis by (rule disjI1, rule exI[where x=A0], rule conjI, fact path0, fact t0)
    next
      assume ex: "\<exists>n X Y. ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
        ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
        ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) V"
      from ex obtain n X Y where e: "ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X"
        and g: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
        and term_at: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) V" by (elim exE conjE)
      show ?thesis by (rule disjI2, rule exI[where x=A], rule exI[where x=n], rule exI[where x=X], rule exI[where x=Y], rule exI[where x=V],
        rule conjI, fact run, rule conjI, fact e, rule conjI, fact g, rule conjI, fact edge, rule conjI, fact term_at, rule rtranclp.rtrancl_refl)
    qed
  next
    assume acquired: "\<exists>A n X Y B. ri_red_star k G T P A \<and>
      ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X \<and>
      ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y \<and>
      ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) B \<and>
      ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) B \<and> ri_red_star k G T B W"
    from acquired obtain A n X Y B where run: "ri_red_star k G T P A"
      and e: "ri_lts k G T (RIPNIn (t h) b K Body) (RIANIn (t h) n K) X"
      and g: "ri_proc_subst (G(n := Some K)) T G T (id(n := c h)) RI_X X Y"
      and acquire_at: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) A) (RIPNIn (t h) b K Body)) B"
      and term_at: "ri_sc G T (RIPPar (RIPPar (ri_pack_outputs c t (remove1 h hs)) A) Y) B"
      and suffix: "ri_red_star k G T B W" by (elim exE conjE)
    have suffix0: "ri_red_star k G T B V" by (rule rtranclp.rtrancl_into_rtrancl, fact suffix, fact step.hyps(2))
    show ?thesis by (rule disjI2, rule exI[where x=A], rule exI[where x=n], rule exI[where x=X], rule exI[where x=Y], rule exI[where x=B],
      rule conjI, fact run, rule conjI, fact e, rule conjI, fact g, rule conjI, fact acquire_at, rule conjI, fact term_at, fact suffix0)
  qed
qed


section \<open>Pack Acquisition Replay\<close>

(* Source theory: RI_Pack_Acquisition_Replay (v1.1.0). Original body follows. *)

lemma ri_pack_acquire_shuffle:
  assumes a: "ri_proc_wf G T A" and b: "ri_proc_wf G T B"
    and p: "ri_proc_wf G T P" and z: "ri_proc_wf G T Z"
  shows "ri_sc G T (RIPPar (RIPPar (RIPPar A B) P) Z)
    (RIPPar (RIPPar A Z) (RIPPar B P))"
proof -
  note fin = ri_proc_wf_finite[OF p]
  have bp: "ri_proc_wf G T (RIPPar B P)"
    by (rule ri_proc_wf.WFPar, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact b, fact p)
  have l: "ri_sc G T (RIPPar (RIPPar (RIPPar A B) P) Z)
    (RIPPar (RIPPar A (RIPPar B P)) Z)"
    by (rule ri_sc_par_left, rule ri_sc_par_assoc_wf, fact a, fact b, fact p, fact z)
  have m: "ri_sc G T (RIPPar (RIPPar A (RIPPar B P)) Z)
    (RIPPar A (RIPPar (RIPPar B P) Z))"
    by (rule ri_sc_par_assoc_wf, fact a, fact bp, fact z)
  have n: "ri_sc G T (RIPPar A (RIPPar (RIPPar B P) Z))
    (RIPPar A (RIPPar Z (RIPPar B P)))"
    by (rule ri_sc_par_right, fact a, rule ri_sc_par_comm_wf, fact bp, fact z)
  have last: "ri_sc G T (RIPPar A (RIPPar Z (RIPPar B P)))
    (RIPPar (RIPPar A Z) (RIPPar B P))"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact a, fact z, fact bp)
  show ?thesis by (rule ri_sc.SCTrans, fact l, rule ri_sc.SCTrans, fact m,
      rule ri_sc.SCTrans, fact n, fact last)
qed

lemma ri_pack_acquire_restore_graph:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ch: "G a = Some RINameKind" and nf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X Body A"
  shows "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X
    (RIPPar (RIPNOut a b) Body) (RIPPar (RIPNOut a m) A)"
proof -
  have am: "a \<in> dom G" by (rule domI, fact ch)
  have ne: "a \<noteq> b" using am nf by blast
  have ca: "(G(b := Some K)) a = Some RINameKind" using ne ch by simp
  have cb: "(G(b := Some K)) b = Some K" by simp
  note pair = ri_proc_subst_pair[OF graph]
  have raw: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X
    (RIPNOut a b) (RIPNOut ((id(b := m)) a) ((id(b := m)) b))"
    by (rule ri_proc_subst.PSNOut, fact pair, fact ca, fact cb)
  have fa: "(id(b := m)) a = a" using ne by simp
  have fb: "(id(b := m)) b = m" by simp
  have restore: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X (RIPNOut a b) (RIPNOut a m)"
    by (fact raw[unfolded fa fb])
  show ?thesis by (rule ri_proc_subst.PSPar, fact pair, fact restore, fact graph)
qed

text \<open>The chosen reader restores the consumed trigger in the very same
  N-Com. This is an exact forward edge, not a weak matching assertion.\<close>
theorem ri_pack_acquire_restore_open:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and hm: "h \<in> set hs" and gm: "G (c h) = Some K" and nf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body A"
  shows "ri_red k G T
    (RIPPar (RIPPar (ri_pack_outputs c t hs) P)
      (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)))
    (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A)"
proof -
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Head = "RIPNOut (t h) (c h) :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)"
  have ch: "G (t h) = Some RINameKind" using rows hm by blast
  have restored: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X
      (RIPPar (RIPNOut (t h) b) Body) (RIPPar ?Head A)"
    by (rule ri_pack_acquire_restore_graph, fact ch, fact nf, fact graph)
  have local_edge: "ri_red k G T (RIPPar ?Head ?Z) (RIPPar ?Head A)"
    by (rule ri_red.Prim, rule ri_prim.NCom, fact ch, fact gm, fact nf, fact restored)
  note parts = ri_completion_wf_par_components[OF ri_red_source[OF local_edge]]
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  note fin = ri_proc_wf_finite[OF pw]
  from split_list[OF hm] obtain xs ys where shape: "hs = xs @ h # ys" by (elim exE)
  let ?S = "ri_pack_outputs c t (xs @ ys) :: 'd ri_proc"
  have pull0: "ri_sc G T (ri_pack_outputs c t (xs @ h # ys)) (RIPPar ?Head ?S)"
    by (rule ri_pack_outputs_pull, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact rows[unfolded shape])
  have pull: "ri_sc G T ?F (RIPPar ?Head ?S)" by (fact pull0[folded shape])
  have sw: "ri_proc_wf G T ?S" by (rule ri_completion_wf_par_components[THEN conjunct2], rule ri_sc_target, fact pull)
  have spw: "ri_proc_wf G T (RIPPar ?S P)"
    by (rule ri_proc_wf.WFPar, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact sw, fact pw)
  have pre: "ri_sc G T (RIPPar (RIPPar ?F P) ?Z) (RIPPar (RIPPar ?Head ?Z) (RIPPar ?S P))"
    by (rule ri_sc.SCTrans, rule ri_sc_par_left, rule ri_sc_par_left, fact pull, fact pw,
        fact parts[THEN conjunct2], rule ri_pack_acquire_shuffle, fact parts[THEN conjunct1], fact sw, fact pw, fact parts[THEN conjunct2])
  have edge: "ri_red k G T (RIPPar (RIPPar ?Head ?Z) (RIPPar ?S P)) (RIPPar (RIPPar ?Head A) (RIPPar ?S P))"
    by (rule ri_red.ActLeft, fact local_edge, fact spw)
  have post: "ri_sc G T (RIPPar (RIPPar ?Head A) (RIPPar ?S P)) (RIPPar (RIPPar ?F P) A)"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule ri_pack_acquire_shuffle,
      fact parts[THEN conjunct1], fact sw, fact pw, fact aw,
      rule ri_sc_par_left, rule ri_sc_par_left, rule ri_sc.SCSym, fact pull, fact pw, fact aw)
  show ?thesis by (rule ri_red.RedCong, fact pre, fact edge, fact post)
qed

inductive ri_pack_acquire_plan :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_chart \<Rightarrow> ri_chart \<Rightarrow>
    ri_handle list \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  Done: "ri_proc_wf G T A \<Longrightarrow> ri_pack_acquire_plan G T c t [] A A"
| Take: "G (c h) = Some K \<Longrightarrow> b \<notin> dom G \<Longrightarrow>
    ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body B \<Longrightarrow>
    ri_pack_acquire_plan G T c t rs B A \<Longrightarrow>
    ri_pack_acquire_plan G T c t (h # rs) (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)) A"

text \<open>A finite acquisition plan restores the full original packet at
  every stage; repeated use of a handle is allowed. The plan records the
  actual capture-avoiding substitution at each stage.\<close>
theorem ri_pack_acquire_plan_run:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes plan: "ri_pack_acquire_plan G T c t rs Z A"
    and pw: "ri_proc_wf G T P"
    and rows: "\<forall>j\<in>set hs. G (t j) = Some RINameKind \<and> G (c j) \<noteq> None"
    and sub: "set rs \<subseteq> set hs"
  shows "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z)
    (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A)"
  using plan sub
proof (induction rs arbitrary: Z)
  case Nil
  have eq: "Z = A" using Nil.prems(1) by (cases rule: ri_pack_acquire_plan.cases) auto
  show ?case unfolding eq by (rule rtranclp.rtrancl_refl)
next
  case (Cons h rs)
  from Cons.prems(1) obtain K b Body B where gm: "G (c h) = Some K"
    and nf: "b \<notin> dom G"
    and graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := c h)) RI_X Body B"
    and plan0: "ri_pack_acquire_plan G T c t rs B A"
    and eq: "Z = RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)"
    by (cases rule: ri_pack_acquire_plan.cases) auto
  have hm: "h \<in> set hs" using Cons.prems(2) by simp
  have sub0: "set rs \<subseteq> set hs" using Cons.prems(2) by simp
  have step_at: "ri_red k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z)
      (RIPPar (RIPPar (ri_pack_outputs c t hs) P) B)"
    unfolding eq by (rule ri_pack_acquire_restore_open, fact pw, fact rows, fact hm, fact gm, fact nf, fact graph)
  have rest: "ri_red_star k G T (RIPPar (RIPPar (ri_pack_outputs c t hs) P) B)
    (RIPPar (RIPPar (ri_pack_outputs c t hs) P) A)"
    by (rule Cons.IH, fact plan0, fact sub0)
  show ?case by (rule rtranclp_trans, rule r_into_rtranclp, fact step_at, fact rest)
qed


section \<open>Pack Acquisition Outer\<close>

(* Source theory: RI_Pack_Acquisition_Outer (v1.1.0). Original body follows. *)

text \<open>Reflection from an arbitrary SC presentation of a sealed body.
  The reflexive case preserves the initial SC, not an artificial step.\<close>
lemma ri_pack_restrict_star_reflect_from_sc:
  fixes J :: "'d::{fs,ab_group_add} ri_nctx"
  assumes fj: "finite (dom J)" and ft: "finite (dom T)"
    and dist: "distinct hs" and inj: "inj_on c (set hs)"
    and dis: "c ` set hs \<inter> dom J = {}" and decl: "\<forall>h\<in>set hs. H h \<noteq> None"
    and pre: "ri_sc J T (ri_pack_restrict H c hs P) S"
    and path: "ri_red_star k J T S V"
  shows "\<exists>A. ri_red_star k (ri_pack_open_env J H c hs) T P A \<and>
    ri_sc J T (ri_pack_restrict H c hs A) V"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (rule exI[where x=P], rule conjI, rule rtranclp.rtrancl_refl, fact pre)
next
  case (step W V)
  from step.IH obtain A where run: "ri_red_star k (ri_pack_open_env J H c hs) T P A"
    and sc: "ri_sc J T (ri_pack_restrict H c hs A) W" by (elim exE conjE)
  have edge: "ri_red k J T (ri_pack_restrict H c hs A) V"
    by (rule ri_red.RedCong, fact sc, fact step.hyps(2), rule ri_sc.SCRef, rule ri_red_subject, fact step.hyps(2))
  from ri_pack_restrict_red_reflect[OF fj ft dist inj dis decl edge] obtain B where
    e: "ri_red k (ri_pack_open_env J H c hs) T A B"
    and sc0: "ri_sc J T (ri_pack_restrict H c hs B) V" by (elim exE conjE)
  show ?case by (rule exI[where x=B], rule conjI, rule rtranclp.rtrancl_into_rtrancl, fact run, fact e, fact sc0)
qed

lemma ri_pack_pending_outer_sc:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and zw: "ri_proc_wf (ri_pack_env G H t) T Z"
  shows "ri_sc (ri_pack_env G H t) T (RIPPar Z (ri_pack_process H c t hs P))
    (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z))"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  note layout = ri_pack_open_layout[OF cp tok dist sets]
  have fw: "ri_proc_wf ?L T ?F" by (rule ri_pack_outputs_wf, fact layout(6), fact layout(2), fact layout(8))
  have fp: "ri_proc_wf ?L T (RIPPar ?F P)"
    by (rule ri_proc_wf.WFPar, fact layout(6), fact layout(2), fact fw, fact layout(9))
  have pre: "ri_sc ?J T (RIPPar Z (ri_pack_process H c t hs P))
    (ri_pack_restrict H c hs (RIPPar Z (RIPPar ?F P)))"
    unfolding ri_pack_process_def
    by (rule ri_pack_restrict_public_par, fact layout(1), fact layout(2), fact dist,
        fact layout(3), fact layout(4), fact layout(5), fact zw, fact fp)
  have ext: "ri_ctx_extends ?J ?L"
    unfolding ri_ctx_extends_def
  proof (intro allI impI)
    fix a K assume old: "?J a = Some K"
    have mem: "a \<in> dom ?J" by (rule domI, fact old)
    have outside: "a \<notin> c ` set hs" using mem layout(4) by blast
    have eq: "?L a = ?J a" by (rule ri_pack_open_outside, fact outside)
    show "?L a = Some K" by (rule trans, fact eq, fact old)
  qed
  have tex: "ri_ctx_extends T T" unfolding ri_ctx_extends_def by simp
  have zo: "ri_proc_wf ?L T Z" by (rule ri_proc_wf_weaken, fact zw, fact layout(6), fact layout(2), fact ext, fact tex)
  have comm: "ri_sc ?L T (RIPPar Z (RIPPar ?F P)) (RIPPar (RIPPar ?F P) Z)"
    by (rule ri_sc_par_comm_wf, fact zo, fact fp)
  have last: "ri_sc ?J T (ri_pack_restrict H c hs (RIPPar Z (RIPPar ?F P)))
    (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) Z))"
    by (rule ri_pack_restrict_sc, fact layout(1), fact layout(2), fact dist, fact layout(3), fact layout(4), fact layout(5), fact comm)
  show ?thesis by (rule ri_sc.SCTrans, fact pre, fact last)
qed

text \<open>An actual outer observer path can be opened with the original
  enumeration and the original chart. Its exact outer terminal is retained.\<close>
theorem ri_pack_pending_outer_path:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H"
    and zw: "ri_proc_wf (ri_pack_env G H t) T Z"
    and path: "ri_red_star k (ri_pack_env G H t) T (RIPPar Z (ri_pack_process H c t hs P)) V"
  shows "\<exists>A. ri_red_star k (ri_pack_open_env (ri_pack_env G H t) H c hs) T
      (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z) A \<and>
    ri_sc (ri_pack_env G H t) T (ri_pack_restrict H c hs A) V"
proof -
  note layout = ri_pack_open_layout[OF cp tok dist sets]
  have pre: "ri_sc (ri_pack_env G H t) T
    (ri_pack_restrict H c hs (RIPPar (RIPPar (ri_pack_outputs c t hs) P) Z))
    (RIPPar Z (ri_pack_process H c t hs P))"
    by (rule ri_sc.SCSym, rule ri_pack_pending_outer_sc, fact cp, fact tok, fact dist, fact sets, fact zw)
  show ?thesis by (rule ri_pack_restrict_star_reflect_from_sc,
    fact layout(1), fact layout(2), fact dist, fact layout(3), fact layout(4), fact layout(5), fact pre, fact path)
qed

text \<open>Closing the exact one-step replay through the original Pack.
  No assumption of EWBC or of a completed Pack9 is made.\<close>
theorem ri_pack_acquire_restore_closed:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes cp: "ri_config_rep G H T c P" and tok: "ri_pack_trigger_ok G H c P Q t"
    and dist: "distinct hs" and sets: "set hs = dom H" and hk: "H h = Some K"
    and zw: "ri_proc_wf (ri_pack_env G H t) T
      (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body))"
    and nf: "b \<notin> dom (ri_pack_open_env (ri_pack_env G H t) H c hs)"
    and graph: "ri_proc_subst
      ((ri_pack_open_env (ri_pack_env G H t) H c hs)(b := Some K)) T
      (ri_pack_open_env (ri_pack_env G H t) H c hs) T (id(b := c h)) RI_X Body A"
  shows "ri_red k (ri_pack_env G H t) T
    (RIPPar (RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)) (ri_pack_process H c t hs P))
    (ri_pack_process H c t hs (RIPPar P A))"
proof -
  let ?J = "ri_pack_env G H t"
  let ?L = "ri_pack_open_env ?J H c hs"
  let ?F = "ri_pack_outputs c t hs :: 'd ri_proc"
  let ?Z = "RIPNIn (t h) b K (RIPPar (RIPNOut (t h) b) Body)"
  note layout = ri_pack_open_layout[OF cp tok dist sets]
  have hh: "h \<in> dom H" by (rule domI, fact hk)
  have hm: "h \<in> set hs" by (fact hh[folded sets])
  have gm: "?L (c h) = Some K"
    by (rule trans, rule ri_pack_open_at, fact dist, fact layout(3), fact hm, fact hk)
  have edge: "ri_red k ?L T (RIPPar (RIPPar ?F P) ?Z) (RIPPar (RIPPar ?F P) A)"
    by (rule ri_pack_acquire_restore_open, fact layout(9), fact layout(8), fact hm, fact gm, fact nf, fact graph)
  have pre: "ri_sc ?J T (RIPPar ?Z (ri_pack_process H c t hs P))
    (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) ?Z))"
    by (rule ri_pack_pending_outer_sc, fact cp, fact tok, fact dist, fact sets, fact zw)
  have closed: "ri_red k ?J T (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) ?Z))
    (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) A))"
    by (rule ri_pack_restrict_red_forward, fact layout(1), fact layout(2), fact dist,
        fact layout(3), fact layout(4), fact layout(5), fact edge)
  have fw: "ri_proc_wf ?L T ?F" by (rule ri_pack_outputs_wf, fact layout(6), fact layout(2), fact layout(8))
  have aw: "ri_proc_wf ?L T A" by (rule ri_proc_subst_target, fact graph)
  have assoc: "ri_sc ?L T (RIPPar (RIPPar ?F P) A) (RIPPar ?F (RIPPar P A))"
    by (rule ri_sc_par_assoc_wf, fact fw, fact layout(9), fact aw)
  have post: "ri_sc ?J T (ri_pack_restrict H c hs (RIPPar (RIPPar ?F P) A))
    (ri_pack_process H c t hs (RIPPar P A))"
    unfolding ri_pack_process_def
    by (rule ri_pack_restrict_sc, fact layout(1), fact layout(2), fact dist,
        fact layout(3), fact layout(4), fact layout(5), fact assoc)
  show ?thesis by (rule ri_red.RedCong, fact pre, fact closed, fact post)
qed

end
