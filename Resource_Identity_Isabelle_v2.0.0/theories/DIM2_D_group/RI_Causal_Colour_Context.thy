theory RI_Causal_Colour_Context
  imports RI_Causal_Leaf_Owners
begin

section \<open>Causal Leaf Owner Routes\<close>

(* Source theory: RI_Causal_Leaf_Owner_Routes (v1.1.0). Original body follows. *)

lemma ri_sc_leaf_public:
  assumes sc: "ri_all_sc_route G T P Q c M" and pair: "(i,j) \<in> M"
  shows "ri_leaf_public P i a \<longleftrightarrow> ri_leaf_public Q j a"
  using sc pair
proof (induction arbitrary: i j a rule: ri_all_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems by (simp)
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems obtain b where l: "(i,b) \<in> m1" and rr: "(b,j) \<in> m2"
    by (auto simp only: ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_leaf_public P i a \<longleftrightarrow> ri_leaf_public Q b a"
    by (rule SCTrans.IH(1), fact l)
  have e2: "ri_leaf_public Q b a \<longleftrightarrow> ri_leaf_public R j a"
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
  show ?case using SCNewComm.prems by (auto simp: ri_leaf_public_new)
next
  case SCExtr
  note no = ri_leaf_public_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems by (auto simp: ri_leaf_public_new no)
next
  case SCAlgOut
  show ?case using SCAlgOut.prems
    by (simp add: ri_leaf_public_root ri_names_vout)
next
  case SCAlgNGuard
  show ?case using SCAlgNGuard.prems SCAlgNGuard.hyps(1)
    by (auto simp: ri_leaf_public_root ri_names_ng ri_ncond_eq_def)
next
  case SCAlgVGuard
  show ?case using SCAlgVGuard.prems
    by (simp add: ri_leaf_public_root ri_names_vg)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case (SCRep G T P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCRep.hyps)
  show ?case using SCRep.prems by (simp add: ri_leaf_public_root ri_names_rep names)
next
  case SCNew
  show ?case using SCNew.prems SCNew.IH by (auto simp: ri_leaf_public_new)
next
  case (SCNIn G T a n K P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCNIn.hyps(5))
  show ?case using SCNIn.prems by (simp add: ri_leaf_public_root ri_names_nin names)
next
  case (SCVIn G T e D x P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCVIn.hyps(5))
  show ?case using SCVIn.prems by (simp add: ri_leaf_public_root ri_names_vin names)
next
  case (SCNGuard G T c P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCNGuard.hyps(4))
  show ?case using SCNGuard.prems by (simp add: ri_leaf_public_root ri_names_ng names)
next
  case (SCVGuard G T c P Q c1 m1)
  have names: "ri_proc_names P = ri_proc_names Q"
    by (rule ri_sc_names, rule ri_all_sc_route_forget, fact SCVGuard.hyps(4))
  show ?case using SCVGuard.prems by (simp add: ri_leaf_public_root ri_names_vg names)
qed

text \<open>The SAME certificate preserves sharing of an active private owner between two leaves, including their continuations. This is a bilateral invariant;
  it is stronger than preserving the number of live owners. NewComm
  exchanges the two disjuncts for binding at the adjacent frames. Extr
  uses the original freshness premise to exclude cross-branch binding.
  No congruence or owner extraction is selected independently.\<close>
theorem ri_sc_leaf_shared:
  assumes sc: "ri_all_sc_route G T P Q c M"
    and first: "(i,j) \<in> M"
    and second: "(l,m) \<in> M"
  shows "ri_leaf_shared P i l \<longleftrightarrow> ri_leaf_shared Q j m"
  using sc first second
proof (induction arbitrary: i j l m rule: ri_all_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems by simp
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems(1) obtain b where l1: "(i,b) \<in> m1" and r1: "(b,j) \<in> m2"
    by (auto simp only: ri_route_comp_def mem_Collect_eq prod.inject)
  from SCTrans.prems(2) obtain h where l2: "(l,h) \<in> m1" and r2: "(h,m) \<in> m2"
    by (auto simp only: ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_leaf_shared P i l \<longleftrightarrow> ri_leaf_shared Q b h"
    by (rule SCTrans.IH(1), fact l1, fact l2)
  have e2: "ri_leaf_shared Q b h \<longleftrightarrow> ri_leaf_shared R j m"
    by (rule SCTrans.IH(2), fact r1, fact r2)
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
  show ?case using SCNewComm.prems
    by (auto simp: ri_leaf_shared_new ri_leaf_public_new)
next
  case SCExtr
  note no = ri_leaf_public_absent[OF SCExtr.hyps(2)]
  show ?case using SCExtr.prems
    by (auto simp: ri_leaf_shared_new ri_leaf_public_new no)
next
  case SCAlgOut
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCAlgNGuard
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCAlgVGuard
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCNew
  note pub = ri_sc_leaf_public[OF SCNew.hyps(4)]
  show ?case using SCNew.prems SCNew.IH pub
    by (auto simp: ri_leaf_shared_new)
next
  case SCNIn
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCVIn
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCNGuard
  show ?case by (simp add: ri_leaf_shared_root)
next
  case SCVGuard
  show ?case by (simp add: ri_leaf_shared_root)
qed


lemma ri_causal_leaf_cross_owner_exclusion:
  assumes sc: "ri_all_sc_route G T (RIPPar F P) Q c M"
    and left_at: "(RIBLeft # i,j) \<in> M"
    and right_at: "(RIBRight # l,m) \<in> M"
  shows "\<not> ri_leaf_shared Q j m"
proof -
  have eq: "ri_leaf_shared (RIPPar F P) (RIBLeft # i) (RIBRight # l) \<longleftrightarrow>
      ri_leaf_shared Q j m"
    by (rule ri_sc_leaf_shared, fact sc, fact left_at, fact right_at)
  show ?thesis using eq by simp
qed


section \<open>Causal Colour Cuts\<close>

(* Source theory: RI_Causal_Colour_Cuts (v1.1.0). Original body follows. *)

text \<open>Ordered projections of a cut list. No permutation or choice
of a new cut schedule is required at a binary node.\<close>
definition ri_colour_paths :: "ri_boundary_edge \<Rightarrow> ri_boundary_path list \<Rightarrow> ri_boundary_path list" where
  "ri_colour_paths e ps = map tl (filter (\<lambda>i. \<exists>j. i = e # j) ps)"

lemma ri_colour_paths_Nil [simp]: "ri_colour_paths e [] = []"
  by (simp add: ri_colour_paths_def)
lemma ri_colour_paths_Cons [simp]:
  "ri_colour_paths e ((f # i) # ps) = (if e = f then i # ri_colour_paths e ps else ri_colour_paths e ps)"
  by (simp add: ri_colour_paths_def)
lemma ri_colour_paths_set:
  "set (ri_colour_paths e ps) = {i. e # i \<in> set ps}"
  unfolding ri_colour_paths_def set_map set_filter
proof (rule equalityI)
  show "tl ` {p \<in> set ps. \<exists>j. p = e # j} \<subseteq> {i. e # i \<in> set ps}"
    by auto
  show "{i. e # i \<in> set ps} \<subseteq> tl ` {p \<in> set ps. \<exists>j. p = e # j}"
  proof (rule subsetI)
    fix i assume h: "i \<in> {i. e # i \<in> set ps}"
    have mem: "e # i \<in> set ps" using h by simp
    have chosen: "e # i \<in> {p \<in> set ps. \<exists>j. p = e # j}"
      using mem by blast
    have tail_eq: "i = tl (e # i)" by simp
    show "i \<in> tl ` {p \<in> set ps. \<exists>j. p = e # j}"
      by (rule image_eqI[where x="e # i"], fact tail_eq, fact chosen)
  qed
qed
lemma ri_colour_paths_distinct:
  assumes "distinct ps"
  shows "distinct (ri_colour_paths e ps)"
proof -
  let ?ps = "filter (\<lambda>i. \<exists>j. i = e # j) ps"
  have d: "distinct ?ps" using assms by simp
  have inj: "inj_on tl (set ?ps)" unfolding inj_on_def by auto
  show ?thesis unfolding ri_colour_paths_def by (subst distinct_map, rule conjI, fact d, fact inj)
qed

lemma ri_colour_par_cuts:
  assumes shape: "\<forall>i\<in>set ps. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    and lc: "ri_all_cuts G T P (ri_colour_paths RIBLeft ps) A"
    and rc: "ri_all_cuts G T Q (ri_colour_paths RIBRight ps) B"
  shows "ri_all_cuts G T (RIPPar P Q) ps (RIPPar A B)"
  using shape lc rc
proof (induction ps arbitrary: P Q)
  case Nil
  have l: "ri_all_cuts G T P [] A" using Nil.prems(2) by simp
  have r: "ri_all_cuts G T Q [] B" using Nil.prems(3) by simp
  have p: "P = A" by (rule ri_all_cuts_nil_inv, fact l)
  have q: "Q = B" by (rule ri_all_cuts_nil_inv, fact r)
  note pw = ri_all_cuts_typed[OF l]
  note qw = ri_all_cuts_typed[OF r]
  note fin = ri_proc_wf_finite[OF pw]
  show ?case unfolding p q by (rule ri_all_cuts.BCNil, rule ri_proc_wf.WFPar,
    fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact pw, fact qw)
next
  case (Cons i ps)
  have tail: "\<forall>j\<in>set ps. (\<exists>u. j = RIBLeft # u) \<or> (\<exists>u. j = RIBRight # u)"
    using Cons.prems(1) by simp
  have shape: "(\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    using Cons.prems(1) by simp
  from shape show ?case
  proof (rule disjE)
    assume ex: "\<exists>j. i = RIBLeft # j"
    from ex obtain j where ix: "i = RIBLeft # j" by (elim exE)
    have left: "ri_all_cuts G T P (j # ri_colour_paths RIBLeft ps) A" using Cons.prems(2) unfolding ix by simp
    have right: "ri_all_cuts G T Q (ri_colour_paths RIBRight ps) B" using Cons.prems(3) unfolding ix by simp
    from ri_all_cuts_cons_inv[OF left] obtain P' where cut: "ri_all_cut G T P j P'"
      and rest: "ri_all_cuts G T P' (ri_colour_paths RIBLeft ps) A" by (elim exE conjE)
    have first: "ri_all_cut G T (RIPPar P Q) i (RIPPar P' Q)"
      unfolding ix by (rule ri_all_cut_left, fact cut, rule ri_all_cuts_source, fact right)
    have rem: "ri_all_cuts G T (RIPPar P' Q) ps (RIPPar A B)"
      by (rule Cons.IH, fact tail, fact rest, fact right)
    show ?thesis by (rule ri_all_cuts.BCCons, fact first, fact rem)
  next
    assume ex: "\<exists>j. i = RIBRight # j"
    from ex obtain j where ix: "i = RIBRight # j" by (elim exE)
    have left: "ri_all_cuts G T P (ri_colour_paths RIBLeft ps) A" using Cons.prems(2) unfolding ix by simp
    have right: "ri_all_cuts G T Q (j # ri_colour_paths RIBRight ps) B" using Cons.prems(3) unfolding ix by simp
    from ri_all_cuts_cons_inv[OF right] obtain Q' where cut: "ri_all_cut G T Q j Q'"
      and rest: "ri_all_cuts G T Q' (ri_colour_paths RIBRight ps) B" by (elim exE conjE)
    have first: "ri_all_cut G T (RIPPar P Q) i (RIPPar P Q')"
      unfolding ix by (rule ri_all_cut_right, fact cut, rule ri_all_cuts_source, fact left)
    have rem: "ri_all_cuts G T (RIPPar P Q') ps (RIPPar A B)"
      by (rule Cons.IH, fact tail, fact left, fact rest)
    show ?thesis by (rule ri_all_cuts.BCCons, fact first, fact rem)
  qed
qed

lemma ri_colour_new_cuts:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and shape: "\<forall>i\<in>set ps. \<exists>j. i = RIBBody # j"
    and cut: "ri_all_cuts (G(n := Some K)) T P (ri_colour_paths RIBBody ps) A"
  shows "ri_all_cuts G T (RIPNew n K P) ps (RIPNew n K A)"
  using shape cut
proof (induction ps arbitrary: P)
  case Nil
  have c: "ri_all_cuts (G(n := Some K)) T P [] A"
    using Nil.prems(2) by (simp only: ri_colour_paths_Nil fun_upd_def)
  have eq: "P = A" by (rule ri_all_cuts_nil_inv, fact c)
  show ?case unfolding eq by (rule ri_all_cuts.BCNil, rule ri_proc_wf.WFNew,
    fact fg, fact ft, fact fr, rule ri_all_cuts_typed, fact c)
next
  case (Cons i ps)
  from Cons.prems(1) obtain j where ix: "i = RIBBody # j" by auto
  have path_eq: "ri_colour_paths RIBBody (i # ps) = j # ri_colour_paths RIBBody ps"
    unfolding ix by simp
  have c: "ri_all_cuts (G(n := Some K)) T P (j # ri_colour_paths RIBBody ps) A"
    using Cons.prems(2) by (simp only: path_eq fun_upd_def)
  from ri_all_cuts_cons_inv[OF c] obtain P' where first: "ri_all_cut (G(n := Some K)) T P j P'"
    and rest: "ri_all_cuts (G(n := Some K)) T P' (ri_colour_paths RIBBody ps) A" by (elim exE conjE)
  have lifted: "ri_all_cut G T (RIPNew n K P) i (RIPNew n K P')"
    unfolding ix by (rule ri_all_cut_new, fact first, fact fg, fact ft, fact fr)
  have tail: "\<forall>i\<in>set ps. \<exists>j. i = RIBBody # j" using Cons.prems(1) by simp
  have rem: "ri_all_cuts G T (RIPNew n K P') ps (RIPNew n K A)"
    by (rule Cons.IH, fact tail, fact rest)
  show ?case by (rule ri_all_cuts.BCCons, fact lifted, fact rem)
qed


section \<open>Causal Colour Factor\<close>

(* Source theory: RI_Causal_Colour_Factor (v1.1.0). Original body follows. *)

definition ri_colour_ok where
  "ri_colour_ok P xs ys \<longleftrightarrow>
    distinct xs \<and> distinct ys \<and> set xs \<inter> set ys = {} \<and>
    set xs \<union> set ys = ri_all_positions P \<and>
    (\<forall>i\<in>set xs. \<forall>j\<in>set ys. \<not> ri_leaf_shared P i j)"

text \<open>Each projection retains precisely one colour. In addition to
its exact ordered cut, it records every free name of the surviving leaves
at the current world. This last conjunct is essential at a restriction.\<close>
definition ri_colour_fact where
  "ri_colour_fact G T P xs ys A B \<longleftrightarrow>
    ri_all_cuts G T P ys A \<and> ri_all_cuts G T P xs B \<and>
    ri_sc G T P (RIPPar A B) \<and>
    (\<forall>a. a \<in> ri_proc_names A \<longleftrightarrow> (\<exists>i\<in>set xs. ri_leaf_public P i a)) \<and>
    (\<forall>a. a \<in> ri_proc_names B \<longleftrightarrow> (\<exists>i\<in>set ys. ri_leaf_public P i a))"

lemma ri_colour_par_wf:
  assumes p: "ri_proc_wf G T P" and q: "ri_proc_wf G T Q"
  shows "ri_proc_wf G T (RIPPar P Q)"
proof -
  note fin = ri_proc_wf_finite[OF p]
  show ?thesis by (rule ri_proc_wf.WFPar, fact fin[THEN conjunct1], fact fin[THEN conjunct2], fact p, fact q)
qed

lemma ri_colour_zero_wf:
  assumes p: "ri_proc_wf G T P"
  shows "ri_proc_wf G T RIPZero"
proof -
  note fin = ri_proc_wf_finite[OF p]
  show ?thesis by (rule ri_proc_wf.WFZero, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
qed

lemma ri_colour_left_unit:
  assumes w: "ri_proc_wf G T P"
  shows "ri_sc G T P (RIPPar RIPZero P)"
proof -
  have s1: "ri_sc G T P (RIPPar P RIPZero)" by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact w)
  have s2: "ri_sc G T (RIPPar P RIPZero) (RIPPar RIPZero P)"
    by (rule ri_sc_par_comm_wf, fact w, rule ri_colour_zero_wf, fact w)
  show ?thesis by (rule ri_sc.SCTrans, fact s1, fact s2)
qed

lemma ri_colour_singleton_list:
  assumes d: "distinct xs" and sub: "set xs \<subseteq> {a}"
  shows "xs = [] \<or> xs = [a]"
proof (cases xs)
  case Nil
  then show ?thesis by simp
next
  case (Cons b bs)
  have eq: "b = a" using sub unfolding Cons by auto
  have tail_sub: "set bs \<subseteq> {a}" using sub unfolding Cons by auto
  have absent: "b \<notin> set bs" using d unfolding Cons by simp
  have absent_a: "a \<notin> set bs" by (fact absent[unfolded eq])
  have empty_set: "set bs = {}"
  proof (rule equalityI)
    show "set bs \<subseteq> {}"
    proof (rule subsetI)
      fix u assume mem: "u \<in> set bs"
      have "u \<in> {a}" by (rule subsetD, fact tail_sub, fact mem)
      hence same: "u = a" by simp
      have bad: "a \<in> set bs" by (fact mem[unfolded same])
      from absent_a bad show "u \<in> {}" by contradiction
    qed
    show "{} \<subseteq> set bs" by simp
  qed
  have empty_tail: "bs = []" using empty_set by simp
  show ?thesis unfolding Cons eq empty_tail by simp
qed

lemma ri_colour_root_lists:
  assumes h: "ri_colour_ok P xs ys" and root: "[] \<in> ri_all_positions P"
  shows "(xs = [[]] \<and> ys = []) \<or> (xs = [] \<and> ys = [[]])"
proof -
  have sets: "set xs \<union> set ys = {[]}" using h unfolding ri_colour_ok_def ri_all_positions_root[OF root] by blast
  have dis: "set xs \<inter> set ys = {}" using h unfolding ri_colour_ok_def by blast
  have dx: "distinct xs" and dy: "distinct ys" using h unfolding ri_colour_ok_def by blast+
  have sx: "set xs \<subseteq> {[]}" using sets by blast
  have sy: "set ys \<subseteq> {[]}" using sets by blast
  have x: "xs = [] \<or> xs = [[]]" by (rule ri_colour_singleton_list, fact dx, fact sx)
  have y: "ys = [] \<or> ys = [[]]" by (rule ri_colour_singleton_list, fact dy, fact sy)
  show ?thesis using sets dis x y by auto
qed

lemma ri_colour_root_fact:
  assumes w: "ri_proc_wf G T P" and root: "[] \<in> ri_all_positions P" and ok: "ri_colour_ok P xs ys"
  shows "\<exists>A B. ri_colour_fact G T P xs ys A B"
proof -
  have z: "ri_proc_wf G T RIPZero" by (rule ri_colour_zero_wf, fact w)
  have self: "ri_all_cuts G T P [] P" by (rule ri_all_cuts.BCNil, fact w)
  have erase: "ri_all_cuts G T P [[]] RIPZero"
    by (rule ri_all_cuts.BCCons, rule ri_all_cut_root, fact w, fact root, rule ri_all_cuts.BCNil, fact z)
  from ri_colour_root_lists[OF ok root] show ?thesis
  proof (rule disjE)
    assume h: "xs = [[]] \<and> ys = []"
    have sc: "ri_sc G T P (RIPPar P RIPZero)" by (rule ri_sc.SCSym, rule ri_sc_par_unit, fact w)
    have f: "ri_colour_fact G T P xs ys P RIPZero"
      unfolding ri_colour_fact_def h[THEN conjunct1] h[THEN conjunct2]
      using self erase sc by (simp add: ri_leaf_public_root[OF root] ri_names_zero)
    show ?thesis by (rule exI[where x=P], rule exI[where x=RIPZero], fact f)
  next
    assume h: "xs = [] \<and> ys = [[]]"
    have sc: "ri_sc G T P (RIPPar RIPZero P)" by (rule ri_colour_left_unit, fact w)
    have f: "ri_colour_fact G T P xs ys RIPZero P"
      unfolding ri_colour_fact_def h[THEN conjunct1] h[THEN conjunct2]
      using self erase sc by (simp add: ri_leaf_public_root[OF root] ri_names_zero)
    show ?thesis by (rule exI[where x=RIPZero], rule exI[where x=P], fact f)
  qed
qed

text \<open>Project a colour partition along one fixed address edge. The
coverage and the owner-lifting obligations are independent.\<close>
lemma ri_colour_project_ok:
  assumes h: "ri_colour_ok S xs ys"
    and pos: "\<And>i. e # i \<in> ri_all_positions S \<longleftrightarrow> i \<in> ri_all_positions P"
    and lift: "\<And>i j. ri_leaf_shared P i j \<Longrightarrow> ri_leaf_shared S (e # i) (e # j)"
  shows "ri_colour_ok P (ri_colour_paths e xs) (ri_colour_paths e ys)"
proof -
  note f = h[unfolded ri_colour_ok_def]
  note dx = f[THEN conjunct1]
  note dy = f[THEN conjunct2, THEN conjunct1]
  note dis = f[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cov = f[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note sep = f[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  let ?xs = "ri_colour_paths e xs"
  let ?ys = "ri_colour_paths e ys"
  have d1: "distinct ?xs" by (rule ri_colour_paths_distinct, fact dx)
  have d2: "distinct ?ys" by (rule ri_colour_paths_distinct, fact dy)
  have dis1: "set ?xs \<inter> set ?ys = {}"
  proof (rule equalityI)
    show "set ?xs \<inter> set ?ys \<subseteq> {}"
    proof (rule subsetI)
      fix i assume mem: "i \<in> set ?xs \<inter> set ?ys"
      have im: "e # i \<in> set xs \<inter> set ys"
        using mem by (simp only: ri_colour_paths_set mem_Collect_eq Int_iff)
      show "i \<in> {}" using im[unfolded dis] by simp
    qed
    show "{} \<subseteq> set ?xs \<inter> set ?ys" by simp
  qed
  have cov1: "set ?xs \<union> set ?ys = ri_all_positions P"
  proof (rule set_eqI)
    fix i
    have first: "(i \<in> set ?xs \<union> set ?ys) = (e # i \<in> set xs \<union> set ys)"
      by (simp only: ri_colour_paths_set mem_Collect_eq Un_iff)
    show "(i \<in> set ?xs \<union> set ?ys) = (i \<in> ri_all_positions P)"
      by (simp only: first cov pos)
  qed
  have sep1: "\<forall>i\<in>set ?xs. \<forall>j\<in>set ?ys. \<not> ri_leaf_shared P i j"
  proof (intro ballI notI)
    fix i j
    assume i: "i \<in> set ?xs" and j: "j \<in> set ?ys" and sh: "ri_leaf_shared P i j"
    have ix: "e # i \<in> set xs" using i by (simp only: ri_colour_paths_set mem_Collect_eq)
    have jy: "e # j \<in> set ys" using j by (simp only: ri_colour_paths_set mem_Collect_eq)
    have row: "\<forall>j\<in>set ys. \<not> ri_leaf_shared S (e # i) j"
      by (rule bspec, fact sep, fact ix)
    have bad: "\<not> ri_leaf_shared S (e # i) (e # j)" by (rule bspec, fact row, fact jy)
    have good: "ri_leaf_shared S (e # i) (e # j)" by (rule lift, fact sh)
    show False by (rule notE[OF bad good])
  qed
  show ?thesis unfolding ri_colour_ok_def
    by (rule conjI, fact d1, rule conjI, fact d2, rule conjI, fact dis1, rule conjI, fact cov1, fact sep1)
qed

lemma ri_colour_par_ok:
  assumes h: "ri_colour_ok (RIPPar P Q) xs ys"
  shows "ri_colour_ok P (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys)"
    and "ri_colour_ok Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys)"
proof -
  have lp: "\<And>i. RIBLeft # i \<in> ri_all_positions (RIPPar P Q) \<longleftrightarrow> i \<in> ri_all_positions P"
    unfolding ri_all_positions_par ri_path_prefix_def by (simp add: image_iff)
  have rp: "\<And>i. RIBRight # i \<in> ri_all_positions (RIPPar P Q) \<longleftrightarrow> i \<in> ri_all_positions Q"
    unfolding ri_all_positions_par ri_path_prefix_def by (simp add: image_iff)
  show "ri_colour_ok P (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys)"
    by (rule ri_colour_project_ok, fact h, rule lp, rule ri_leaf_shared.RSLeft, assumption)
  show "ri_colour_ok Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys)"
    by (rule ri_colour_project_ok, fact h, rule rp, rule ri_leaf_shared.RSRight, assumption)
qed

lemma ri_colour_new_ok:
  assumes h: "ri_colour_ok (RIPNew n K P) xs ys"
  shows "ri_colour_ok P (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys)"
proof -
  have bp: "\<And>i. RIBBody # i \<in> ri_all_positions (RIPNew n K P) \<longleftrightarrow> i \<in> ri_all_positions P"
    unfolding ri_all_positions_new ri_path_prefix_def by (simp add: image_iff)
  show ?thesis by (rule ri_colour_project_ok, fact h, rule bp, rule ri_leaf_shared.RSNew, assumption)
qed

lemma ri_colour_par_shuffle:
  assumes a: "ri_proc_wf G T A" and b: "ri_proc_wf G T B"
    and c: "ri_proc_wf G T C" and d: "ri_proc_wf G T D"
  shows "ri_sc G T (RIPPar (RIPPar A B) (RIPPar C D)) (RIPPar (RIPPar A C) (RIPPar B D))"
proof -
  have cd: "ri_proc_wf G T (RIPPar C D)" by (rule ri_colour_par_wf, fact c, fact d)
  have bd: "ri_proc_wf G T (RIPPar B D)" by (rule ri_colour_par_wf, fact b, fact d)
  have s1: "ri_sc G T (RIPPar (RIPPar A B) (RIPPar C D)) (RIPPar A (RIPPar B (RIPPar C D)))"
    by (rule ri_sc_par_assoc_wf, fact a, fact b, fact cd)
  have s2: "ri_sc G T (RIPPar A (RIPPar B (RIPPar C D))) (RIPPar A (RIPPar C (RIPPar B D)))"
    by (rule ri_sc_par_right, fact a, rule ri_sc_par_swap_heads, fact b, fact c, fact d)
  have s3: "ri_sc G T (RIPPar A (RIPPar C (RIPPar B D))) (RIPPar (RIPPar A C) (RIPPar B D))"
    by (rule ri_sc.SCSym, rule ri_sc_par_assoc_wf, fact a, fact c, fact bd)
  show ?thesis by (rule ri_sc.SCTrans, fact s1, rule ri_sc.SCTrans, fact s2, fact s3)
qed

lemma ri_colour_new_split:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and wa: "ri_proc_wf (G(n := Some K)) T A" and wb: "ri_proc_wf (G(n := Some K)) T B"
    and sep: "n \<notin> ri_proc_names A \<or> n \<notin> ri_proc_names B"
  shows "ri_sc G T (RIPNew n K (RIPPar A B)) (RIPPar (RIPNew n K A) (RIPNew n K B))"
proof -
  have na: "ri_proc_wf G T (RIPNew n K A)" by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact fr, fact wa)
  have nb: "ri_proc_wf G T (RIPNew n K B)" by (rule ri_proc_wf.WFNew, fact fg, fact ft, fact fr, fact wb)
  from sep show ?thesis
  proof (rule disjE)
    assume unused: "n \<notin> ri_proc_names A"
    have a0: "ri_proc_wf G T A" by (rule ri_proc_wf_drop_name, fact wa, fact fr, fact unused)
    have s1: "ri_sc G T (RIPNew n K (RIPPar A B)) (RIPPar A (RIPNew n K B))"
      by (rule ri_sc_extrusion, fact fr, fact unused, fact wa, fact wb)
    have s2: "ri_sc G T (RIPPar A (RIPNew n K B)) (RIPPar (RIPNew n K A) (RIPNew n K B))"
      by (rule ri_sc_par_left, rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact a0, fact fr, fact nb)
    show ?thesis by (rule ri_sc.SCTrans, fact s1, fact s2)
  next
    assume unused: "n \<notin> ri_proc_names B"
    have b0: "ri_proc_wf G T B" by (rule ri_proc_wf_drop_name, fact wb, fact fr, fact unused)
    have s1: "ri_sc G T (RIPNew n K (RIPPar A B)) (RIPNew n K (RIPPar B A))"
      by (rule ri_sc.SCNew, fact fg, fact ft, fact fr, rule ri_sc_par_comm_wf, fact wa, fact wb)
    have s2: "ri_sc G T (RIPNew n K (RIPPar B A)) (RIPPar B (RIPNew n K A))"
      by (rule ri_sc_extrusion, fact fr, fact unused, fact wb, fact wa)
    have s3: "ri_sc G T (RIPPar B (RIPNew n K A)) (RIPPar (RIPNew n K B) (RIPNew n K A))"
      by (rule ri_sc_par_left, rule ri_sc.SCSym, rule ri_sc_vacuous_new, fact b0, fact fr, fact na)
    have s4: "ri_sc G T (RIPPar (RIPNew n K B) (RIPNew n K A)) (RIPPar (RIPNew n K A) (RIPNew n K B))"
      by (rule ri_sc_par_comm_wf, fact nb, fact na)
    show ?thesis by (rule ri_sc.SCTrans, fact s1, rule ri_sc.SCTrans, fact s2, rule ri_sc.SCTrans, fact s3, fact s4)
  qed
qed


lemma ri_colour_par_public_exists:
  assumes shape: "\<forall>i\<in>set ps. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
  shows "(\<exists>i\<in>set ps. ri_leaf_public (RIPPar P Q) i a) \<longleftrightarrow>
    ((\<exists>i\<in>set (ri_colour_paths RIBLeft ps). ri_leaf_public P i a) \<or>
     (\<exists>i\<in>set (ri_colour_paths RIBRight ps). ri_leaf_public Q i a))"
proof (rule iffI)
  assume h: "\<exists>i\<in>set ps. ri_leaf_public (RIPPar P Q) i a"
  from h obtain i where mem: "i \<in> set ps" and pub: "ri_leaf_public (RIPPar P Q) i a" by blast
  have sh: "(\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    by (rule bspec, fact shape, fact mem)
  from sh show "(\<exists>i\<in>set (ri_colour_paths RIBLeft ps). ri_leaf_public P i a) \<or>
      (\<exists>i\<in>set (ri_colour_paths RIBRight ps). ri_leaf_public Q i a)"
  proof (rule disjE)
    assume ex: "\<exists>j. i = RIBLeft # j"
    from ex obtain j where eq: "i = RIBLeft # j" by blast
    have jm: "j \<in> set (ri_colour_paths RIBLeft ps)" using mem[unfolded eq] by (simp only: ri_colour_paths_set mem_Collect_eq)
    have jp: "ri_leaf_public P j a" using pub[unfolded eq] by (simp only: ri_leaf_public_left)
    show ?thesis by (rule disjI1, rule bexI[where x=j], fact jp, fact jm)
  next
    assume ex: "\<exists>j. i = RIBRight # j"
    from ex obtain j where eq: "i = RIBRight # j" by blast
    have jm: "j \<in> set (ri_colour_paths RIBRight ps)" using mem[unfolded eq] by (simp only: ri_colour_paths_set mem_Collect_eq)
    have jp: "ri_leaf_public Q j a" using pub[unfolded eq] by (simp only: ri_leaf_public_right)
    show ?thesis by (rule disjI2, rule bexI[where x=j], fact jp, fact jm)
  qed
next
  assume h: "(\<exists>i\<in>set (ri_colour_paths RIBLeft ps). ri_leaf_public P i a) \<or>
      (\<exists>i\<in>set (ri_colour_paths RIBRight ps). ri_leaf_public Q i a)"
  from h show "\<exists>i\<in>set ps. ri_leaf_public (RIPPar P Q) i a"
  proof (rule disjE)
    assume ex: "\<exists>i\<in>set (ri_colour_paths RIBLeft ps). ri_leaf_public P i a"
    from ex obtain j where mem: "j \<in> set (ri_colour_paths RIBLeft ps)" and pub: "ri_leaf_public P j a" by blast
    have jm: "RIBLeft # j \<in> set ps" using mem by (simp only: ri_colour_paths_set mem_Collect_eq)
    show ?thesis by (rule bexI[where x="RIBLeft # j"], rule ri_leaf_public.RPLeft, fact pub, fact jm)
  next
    assume ex: "\<exists>i\<in>set (ri_colour_paths RIBRight ps). ri_leaf_public Q i a"
    from ex obtain j where mem: "j \<in> set (ri_colour_paths RIBRight ps)" and pub: "ri_leaf_public Q j a" by blast
    have jm: "RIBRight # j \<in> set ps" using mem by (simp only: ri_colour_paths_set mem_Collect_eq)
    show ?thesis by (rule bexI[where x="RIBRight # j"], rule ri_leaf_public.RPRight, fact pub, fact jm)
  qed
qed

lemma ri_colour_new_public_exists:
  assumes shape: "\<forall>i\<in>set ps. \<exists>j. i = RIBBody # j"
  shows "(\<exists>i\<in>set ps. ri_leaf_public (RIPNew n K P) i a) \<longleftrightarrow>
    ((\<exists>i\<in>set (ri_colour_paths RIBBody ps). ri_leaf_public P i a) \<and> a \<noteq> n)"
proof (rule iffI)
  assume h: "\<exists>i\<in>set ps. ri_leaf_public (RIPNew n K P) i a"
  from h obtain i where mem: "i \<in> set ps" and pub: "ri_leaf_public (RIPNew n K P) i a" by blast
  have ex: "\<exists>j. i = RIBBody # j" by (rule bspec, fact shape, fact mem)
  from ex obtain j where eq: "i = RIBBody # j" by blast
  have jm: "j \<in> set (ri_colour_paths RIBBody ps)" using mem[unfolded eq] by (simp only: ri_colour_paths_set mem_Collect_eq)
  have jp: "ri_leaf_public P j a \<and> a \<noteq> n" by (rule ri_leaf_public_new[THEN iffD1], fact pub[unfolded eq])
  show "(\<exists>i\<in>set (ri_colour_paths RIBBody ps). ri_leaf_public P i a) \<and> a \<noteq> n"
    by (rule conjI, rule bexI[where x=j], fact jp[THEN conjunct1], fact jm, fact jp[THEN conjunct2])
next
  assume h: "(\<exists>i\<in>set (ri_colour_paths RIBBody ps). ri_leaf_public P i a) \<and> a \<noteq> n"
  from h[THEN conjunct1] obtain j where mem: "j \<in> set (ri_colour_paths RIBBody ps)" and pub: "ri_leaf_public P j a" by blast
  have jm: "RIBBody # j \<in> set ps" using mem by (simp only: ri_colour_paths_set mem_Collect_eq)
  show "\<exists>i\<in>set ps. ri_leaf_public (RIPNew n K P) i a"
    by (rule bexI[where x="RIBBody # j"], rule ri_leaf_public.RPNew, fact pub, fact h[THEN conjunct2], fact jm)
qed

lemma ri_colour_par_fact:
  assumes ok: "ri_colour_ok (RIPPar P Q) xs ys"
    and f1: "ri_colour_fact G T P (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) A B"
    and f2: "ri_colour_fact G T Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) C D"
  shows "ri_colour_fact G T (RIPPar P Q) xs ys (RIPPar A C) (RIPPar B D)"
proof -
  note fc = f1[unfolded ri_colour_fact_def]
  note fd = f2[unfolded ri_colour_fact_def]
  note ca = fc[THEN conjunct1]
  note cb = fc[THEN conjunct2, THEN conjunct1]
  note cc = fd[THEN conjunct1]
  note cd = fd[THEN conjunct2, THEN conjunct1]
  note psc = fc[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note qsc = fd[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note an = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note bn = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note cn = fd[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note dn = fd[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have shape_x: "\<forall>i\<in>set xs. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    using ok unfolding ri_colour_ok_def ri_all_positions_par ri_path_prefix_def by auto
  have shape_y: "\<forall>i\<in>set ys. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    using ok unfolding ri_colour_ok_def ri_all_positions_par ri_path_prefix_def by auto
  have lcut: "ri_all_cuts G T (RIPPar P Q) ys (RIPPar A C)"
    by (rule ri_colour_par_cuts, fact shape_y, fact ca, fact cc)
  have rcut: "ri_all_cuts G T (RIPPar P Q) xs (RIPPar B D)"
    by (rule ri_colour_par_cuts, fact shape_x, fact cb, fact cd)
  have sc1: "ri_sc G T (RIPPar P Q) (RIPPar (RIPPar A B) (RIPPar C D))"
    by (rule ri_sc.SCPar, fact psc, fact qsc)
  have sc2: "ri_sc G T (RIPPar (RIPPar A B) (RIPPar C D)) (RIPPar (RIPPar A C) (RIPPar B D))"
    by (rule ri_colour_par_shuffle, rule ri_all_cuts_typed, fact ca, rule ri_all_cuts_typed, fact cb,
      rule ri_all_cuts_typed, fact cc, rule ri_all_cuts_typed, fact cd)
  have sc: "ri_sc G T (RIPPar P Q) (RIPPar (RIPPar A C) (RIPPar B D))"
    by (rule ri_sc.SCTrans, fact sc1, fact sc2)
  have left_names: "\<forall>a. a \<in> ri_proc_names (RIPPar A C) \<longleftrightarrow>
    (\<exists>i\<in>set xs. ri_leaf_public (RIPPar P Q) i a)"
    by (intro allI; simp only: ri_names_par Un_iff an cn ri_colour_par_public_exists[OF shape_x]; rule refl)
  have right_names: "\<forall>a. a \<in> ri_proc_names (RIPPar B D) \<longleftrightarrow>
    (\<exists>i\<in>set ys. ri_leaf_public (RIPPar P Q) i a)"
    by (intro allI; simp only: ri_names_par Un_iff bn dn ri_colour_par_public_exists[OF shape_y]; rule refl)
  show "ri_colour_fact G T (RIPPar P Q) xs ys (RIPPar A C) (RIPPar B D)"
    unfolding ri_colour_fact_def by (rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact sc,
      rule conjI, fact left_names, fact right_names)
qed

lemma ri_colour_new_separation:
  assumes ok: "ri_colour_ok (RIPNew n K P) xs ys"
    and an: "\<forall>a. a \<in> ri_proc_names A \<longleftrightarrow> (\<exists>i\<in>set (ri_colour_paths RIBBody xs). ri_leaf_public P i a)"
    and bn: "\<forall>a. a \<in> ri_proc_names B \<longleftrightarrow> (\<exists>i\<in>set (ri_colour_paths RIBBody ys). ri_leaf_public P i a)"
  shows "n \<notin> ri_proc_names A \<or> n \<notin> ri_proc_names B"
proof -
  let ?xs = "ri_colour_paths RIBBody xs"
  let ?ys = "ri_colour_paths RIBBody ys"
  show "n \<notin> ri_proc_names A \<or> n \<notin> ri_proc_names B"
  proof (rule ccontr)
    assume no: "\<not> (n \<notin> ri_proc_names A \<or> n \<notin> ri_proc_names B)"
    have na: "n \<in> ri_proc_names A" and nb: "n \<in> ri_proc_names B" using no by blast+
    from an na obtain i where ix: "i \<in> set ?xs" and ip: "ri_leaf_public P i n" by blast
    from bn nb obtain j where jy: "j \<in> set ?ys" and jp: "ri_leaf_public P j n" by blast
    have i: "RIBBody # i \<in> set xs" using ix unfolding ri_colour_paths_set by simp
    have j: "RIBBody # j \<in> set ys" using jy unfolding ri_colour_paths_set by simp
    have sh: "ri_leaf_shared (RIPNew n K P) (RIBBody # i) (RIBBody # j)"
      by (rule ri_leaf_shared.RSHere, fact ip, fact jp)
    have no_sh: "\<not> ri_leaf_shared (RIPNew n K P) (RIBBody # i) (RIBBody # j)"
      using ok i j unfolding ri_colour_ok_def by blast
    from no_sh sh show False by (rule notE)
  qed
qed

lemma ri_colour_new_fact:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and ok: "ri_colour_ok (RIPNew n K P) xs ys"
    and f: "ri_colour_fact (G(n := Some K)) T P (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys) A B"
  shows "ri_colour_fact G T (RIPNew n K P) xs ys (RIPNew n K A) (RIPNew n K B)"
proof -
  let ?xs = "ri_colour_paths RIBBody xs"
  let ?ys = "ri_colour_paths RIBBody ys"
  note fc = f[unfolded ri_colour_fact_def]
  note ca = fc[THEN conjunct1]
  note cb = fc[THEN conjunct2, THEN conjunct1]
  note sc0 = fc[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note an = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note bn = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have shape_x: "\<forall>i\<in>set xs. \<exists>j. i = RIBBody # j"
    using ok unfolding ri_colour_ok_def ri_all_positions_new ri_path_prefix_def by auto
  have shape_y: "\<forall>i\<in>set ys. \<exists>j. i = RIBBody # j"
    using ok unfolding ri_colour_ok_def ri_all_positions_new ri_path_prefix_def by auto
  have sep: "n \<notin> ri_proc_names A \<or> n \<notin> ri_proc_names B"
    by (rule ri_colour_new_separation, fact ok, fact an, fact bn)
  have lcut: "ri_all_cuts G T (RIPNew n K P) ys (RIPNew n K A)"
    by (rule ri_colour_new_cuts, fact fg, fact ft, fact fr, fact shape_y, fact ca)
  have rcut: "ri_all_cuts G T (RIPNew n K P) xs (RIPNew n K B)"
    by (rule ri_colour_new_cuts, fact fg, fact ft, fact fr, fact shape_x, fact cb)
  have sc1: "ri_sc G T (RIPNew n K P) (RIPNew n K (RIPPar A B))"
    by (rule ri_sc.SCNew, fact fg, fact ft, fact fr, fact sc0)
  have sc2: "ri_sc G T (RIPNew n K (RIPPar A B)) (RIPPar (RIPNew n K A) (RIPNew n K B))"
    by (rule ri_colour_new_split, fact fg, fact ft, fact fr,
      rule ri_all_cuts_typed, fact ca, rule ri_all_cuts_typed, fact cb, fact sep)
  have sc: "ri_sc G T (RIPNew n K P) (RIPPar (RIPNew n K A) (RIPNew n K B))"
    by (rule ri_sc.SCTrans, fact sc1, fact sc2)
  have left_names: "\<forall>a. a \<in> ri_proc_names (RIPNew n K A) \<longleftrightarrow>
    (\<exists>i\<in>set xs. ri_leaf_public (RIPNew n K P) i a)"
    by (intro allI; simp only: ri_names_new Diff_iff singleton_iff an ri_colour_new_public_exists[OF shape_x]; rule refl)
  have right_names: "\<forall>a. a \<in> ri_proc_names (RIPNew n K B) \<longleftrightarrow>
    (\<exists>i\<in>set ys. ri_leaf_public (RIPNew n K P) i a)"
    by (intro allI; simp only: ri_names_new Diff_iff singleton_iff bn ri_colour_new_public_exists[OF shape_y]; rule refl)
  show "ri_colour_fact G T (RIPNew n K P) xs ys (RIPNew n K A) (RIPNew n K B)"
    unfolding ri_colour_fact_def by (rule conjI, fact lcut, rule conjI, fact rcut, rule conjI, fact sc,
      rule conjI, fact left_names, fact right_names)
qed

text \<open>Recombine two exact, ordered complementary erasures. The
only separation hypothesis is that no private owner is shared across
the colours. It is discharged from the original SC record below.\<close>
theorem ri_colour_factor:
  assumes wf: "ri_proc_wf G T P" and ok: "ri_colour_ok P xs ys"
  shows "\<exists>A B. ri_colour_fact G T P xs ys A B"
  using wf ok
proof (induction arbitrary: xs ys rule: ri_proc_wf.induct)
  case (WFZero G T)
  have eq: "xs = [] \<and> ys = []" using WFZero.prems unfolding ri_colour_ok_def by simp
  have w: "ri_proc_wf G T RIPZero" by (rule ri_proc_wf.WFZero, fact WFZero.hyps(1), fact WFZero.hyps(2))
  have cuts: "ri_all_cuts G T RIPZero [] RIPZero" by (rule ri_all_cuts.BCNil, fact w)
  have sc: "ri_sc G T RIPZero (RIPPar RIPZero RIPZero)" by (rule ri_colour_left_unit, fact w)
  have f: "ri_colour_fact G T RIPZero xs ys RIPZero RIPZero"
    unfolding ri_colour_fact_def eq[THEN conjunct1] eq[THEN conjunct2]
    using cuts sc by (simp add: ri_names_zero)
  show ?case by (rule exI[where x=RIPZero], rule exI[where x=RIPZero], fact f)
next
  case (WFPar G T P Q)
  let ?lx = "ri_colour_paths RIBLeft xs"
  let ?ly = "ri_colour_paths RIBLeft ys"
  let ?rx = "ri_colour_paths RIBRight xs"
  let ?ry = "ri_colour_paths RIBRight ys"
  have lok: "ri_colour_ok P ?lx ?ly" by (rule ri_colour_par_ok(1), fact WFPar.prems)
  have rok: "ri_colour_ok Q ?rx ?ry" by (rule ri_colour_par_ok(2), fact WFPar.prems)
  from WFPar.IH(1)[OF lok] obtain A B where f1: "ri_colour_fact G T P ?lx ?ly A B" by (elim exE)
  from WFPar.IH(2)[OF rok] obtain C D where f2: "ri_colour_fact G T Q ?rx ?ry C D" by (elim exE)
  have f: "ri_colour_fact G T (RIPPar P Q) xs ys (RIPPar A C) (RIPPar B D)"
    by (rule ri_colour_par_fact, fact WFPar.prems, fact f1, fact f2)
  show ?case by (rule exI[where x="RIPPar A C"], rule exI[where x="RIPPar B D"], fact f)
next
  case WFRep
  show ?case by (rule ri_colour_root_fact, rule ri_proc_wf.WFRep, fact WFRep.hyps(1), fact WFRep.hyps(2), fact WFRep.hyps(3), simp, fact WFRep.prems)
next
  case (WFNew G T n K P)
  let ?J = "G(n := Some K)"
  let ?xs = "ri_colour_paths RIBBody xs"
  let ?ys = "ri_colour_paths RIBBody ys"
  have ok: "ri_colour_ok P ?xs ?ys" by (rule ri_colour_new_ok, fact WFNew.prems)
  from WFNew.IH[OF ok] obtain A B where f: "ri_colour_fact ?J T P ?xs ?ys A B" by (elim exE)
  have result: "ri_colour_fact G T (RIPNew n K P) xs ys (RIPNew n K A) (RIPNew n K B)"
    by (rule ri_colour_new_fact, fact WFNew.hyps(1), fact WFNew.hyps(2), fact WFNew.hyps(3), fact WFNew.prems, fact f)
  show ?case by (rule exI[where x="RIPNew n K A"], rule exI[where x="RIPNew n K B"], fact result)
next
  case WFNIn
  show ?case by (rule ri_colour_root_fact, rule ri_proc_wf.WFNIn, fact WFNIn.hyps(1), fact WFNIn.hyps(2), fact WFNIn.hyps(3), fact WFNIn.hyps(4), fact WFNIn.hyps(5), simp, fact WFNIn.prems)
next
  case WFNOut
  show ?case by (rule ri_colour_root_fact, rule ri_proc_wf.WFNOut, fact WFNOut.hyps(1), fact WFNOut.hyps(2), fact WFNOut.hyps(3), fact WFNOut.hyps(4), simp, fact WFNOut.prems)
next
  case WFVIn
  show ?case by (rule ri_colour_root_fact, rule ri_proc_wf.WFVIn, fact WFVIn.hyps(1), fact WFVIn.hyps(2), fact WFVIn.hyps(3), fact WFVIn.hyps(4), fact WFVIn.hyps(5), simp, fact WFVIn.prems)
next
  case WFVOut
  show ?case by (rule ri_colour_root_fact, rule ri_proc_wf.WFVOut, fact WFVOut.hyps(1), fact WFVOut.hyps(2), fact WFVOut.hyps(3), fact WFVOut.hyps(4), simp, fact WFVOut.prems)
next
  case WFNGuard
  show ?case by (rule ri_colour_root_fact, rule ri_proc_wf.WFNGuard, fact WFNGuard.hyps(1), fact WFNGuard.hyps(2), fact WFNGuard.hyps(3), fact WFNGuard.hyps(4), simp, fact WFNGuard.prems)
next
  case WFVGuard
  show ?case by (rule ri_colour_root_fact, rule ri_proc_wf.WFVGuard, fact WFVGuard.hyps(1), fact WFVGuard.hyps(2), fact WFVGuard.hyps(3), fact WFVGuard.hyps(4), simp, fact WFVGuard.prems)
qed

lemma ri_colour_recombine_exact:
  assumes ok: "ri_colour_ok P xs ys"
    and ca: "ri_all_cuts G T P ys A" and cb: "ri_all_cuts G T P xs B"
  shows "ri_sc G T P (RIPPar A B)"
proof -
  have w: "ri_proc_wf G T P" by (rule ri_all_cuts_source, fact ca)
  from ri_colour_factor[OF w ok] obtain A' B' where f: "ri_colour_fact G T P xs ys A' B'" by (elim exE)
  note facts = f[unfolded ri_colour_fact_def]
  have ae: "A' = A" by (rule ri_all_cuts_unique, fact facts[THEN conjunct1], fact ca)
  have be: "B' = B" by (rule ri_all_cuts_unique, fact facts[THEN conjunct2, THEN conjunct1], fact cb)
  show ?thesis by (fact facts[THEN conjunct2, THEN conjunct2, THEN conjunct1, unfolded ae be])
qed


section \<open>Causal Colour Context\<close>

(* Source theory: RI_Causal_Colour_Context (v1.1.0). Original body follows. *)

lemma ri_colour_plug_names_mono:
  assumes sub: "ri_proc_names W \<subseteq> ri_proc_names B"
  shows "ri_proc_names (ri_act_plug C W) \<subseteq> ri_proc_names (ri_act_plug C B)"
proof (induction C)
  case Nil
  show ?case using sub by simp
next
  case (Cons f C)
  show ?case using Cons.IH by (cases f) (auto simp: ri_names_par ri_names_new)
qed

text \<open>S is the EXACT left projection of the old source; it is not
recomputed for a new hole. D is the right projection context. The
uniform clause permits any typed replacement with no additional free
names, including a continuation whose number of active leaves changes.\<close>
definition ri_colour_context where
  "ri_colour_context G T C H U B xs ys S D \<longleftrightarrow>
    ri_act_wf G T D H U \<and> ri_active_address D = ri_active_address C \<and>
    ri_colour_fact G T (ri_act_plug C B) xs ys S (ri_act_plug D B) \<and>
    (\<forall>W. ri_proc_wf H U W \<longrightarrow>
      ri_all_cuts G T (ri_act_plug C W) xs (ri_act_plug D W)) \<and>
    (\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
      ri_sc G T (ri_act_plug C W) (RIPPar S (ri_act_plug D W)))"

lemma ri_colour_context_empty:
  assumes wf: "ri_proc_wf G T B" and ok: "ri_colour_ok B xs ys" and empty: "set xs = {}"
  shows "\<exists>S D. ri_colour_context G T [] G T B xs ys S D"
proof -
  have x: "xs = []" using empty by simp
  from ri_colour_factor[OF wf ok] obtain S R where f: "ri_colour_fact G T B xs ys S R" by (elim exE)
  note fc = f[unfolded ri_colour_fact_def]
  note cutS = fc[THEN conjunct1]
  have eq: "B = R" by (rule ri_all_cuts_nil_inv, fact fc[THEN conjunct2, THEN conjunct1, unfolded x])
  have all: "set ys = ri_all_positions B" using ok empty unfolding ri_colour_ok_def by simp
  have emp: "ri_all_positions S = {}" unfolding ri_all_cuts_positions[OF cutS] all by simp
  have sz: "ri_sc G T S RIPZero" by (rule ri_all_positions_empty_sc, rule ri_all_cuts_typed, fact cutS, fact emp)
  note fin = ri_proc_wf_finite[OF wf]
  have dc: "ri_act_wf G T [] G T" by (rule ri_act_wf.AHole, fact fin[THEN conjunct1], fact fin[THEN conjunct2])
  have sf: "ri_colour_fact G T (ri_act_plug [] B) xs ys S (ri_act_plug [] B)"
    by (simp only: ri_act_plug.simps, fact f[unfolded eq[symmetric]])
  have cut: "\<forall>W. ri_proc_wf G T W \<longrightarrow> ri_all_cuts G T (ri_act_plug [] W) xs (ri_act_plug [] W)"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf G T W"
    show "ri_all_cuts G T (ri_act_plug [] W) xs (ri_act_plug [] W)"
      by (simp only: x ri_act_plug.simps, rule ri_all_cuts.BCNil, fact w)
  qed
  have uniform: "\<forall>W. ri_proc_wf G T W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
    ri_sc G T (ri_act_plug [] W) (RIPPar S (ri_act_plug [] W))"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf G T W" and ns: "ri_proc_names W \<subseteq> ri_proc_names B"
    show "ri_sc G T (ri_act_plug [] W) (RIPPar S (ri_act_plug [] W))"
      by (simp only: ri_act_plug.simps, rule ri_sc.SCTrans, rule ri_colour_left_unit, fact w,
        rule ri_sc_par_left, rule ri_sc.SCSym, fact sz, fact w)
  qed
  have res: "ri_colour_context G T [] G T B xs ys S []"
    unfolding ri_colour_context_def by (rule conjI, fact dc, rule conjI, rule refl,
      rule conjI, fact sf, rule conjI, fact cut, fact uniform)
  show ?thesis by (rule exI[where x=S], rule exI[where x="[]"], fact res)
qed

lemma ri_colour_context_Left:
  assumes ok: "ri_colour_ok (ri_act_plug (RIAParL Q # C) B) xs ys"
    and cf: "ri_colour_context G T C H U B (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) S D"
    and sf: "ri_colour_fact G T Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) A R"
  shows "ri_colour_context G T (RIAParL Q # C) H U B xs ys (RIPPar S A) (RIAParL R # D)"
proof -
  note c = cf[unfolded ri_colour_context_def]
  note dc = c[THEN conjunct1]
  note addr = c[THEN conjunct2, THEN conjunct1]
  note f = c[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cuts = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note sfacts = sf[unfolded ri_colour_fact_def]
  note sibling_cut = sfacts[THEN conjunct2, THEN conjunct1]
  note ssc = sfacts[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have aw: "ri_proc_wf G T A" by (rule ri_all_cuts_typed, fact sfacts[THEN conjunct1])
  have rw: "ri_proc_wf G T R" by (rule ri_all_cuts_typed, fact sibling_cut)
  have d: "ri_act_wf G T (RIAParL R # D) H U"
    by (rule ri_act_wf.ALeft, fact dc, fact rw)
  have adr: "ri_active_address (RIAParL R # D) = ri_active_address (RIAParL Q # C)"
    by (simp only: ri_active_address.simps addr)
  have f0: "ri_colour_ok (RIPPar (ri_act_plug C B) Q) xs ys" using ok by (simp only: ri_act_plug.simps)
  have fact0: "ri_colour_fact G T (ri_act_plug (RIAParL Q # C) B) xs ys (RIPPar S A) (ri_act_plug (RIAParL R # D) B)"
    by (simp only: ri_act_plug.simps, rule ri_colour_par_fact, fact f0, fact f, fact sf)
  have shape: "\<forall>i\<in>set xs. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    using f0 unfolding ri_colour_ok_def ri_all_positions_par ri_path_prefix_def by auto
  have cut: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_all_cuts G T (ri_act_plug (RIAParL Q # C) W) xs (ri_act_plug (RIAParL R # D) W)"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W"
    have hc: "ri_all_cuts G T (ri_act_plug C W) (ri_colour_paths RIBLeft xs) (ri_act_plug D W)"
      by (rule mp, rule cuts[THEN spec], fact w)
    show "ri_all_cuts G T (ri_act_plug (RIAParL Q # C) W) xs (ri_act_plug (RIAParL R # D) W)"
      by (simp only: ri_act_plug.simps, rule ri_colour_par_cuts, fact shape, fact hc, fact sibling_cut)
  qed
  have unif: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
    ri_sc G T (ri_act_plug (RIAParL Q # C) W) (RIPPar (RIPPar S A) (ri_act_plug (RIAParL R # D) W))"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W" and ns: "ri_proc_names W \<subseteq> ri_proc_names B"
    have hsc: "ri_sc G T (ri_act_plug C W) (RIPPar S (ri_act_plug D W))"
      by (rule mp, rule mp, rule uniform[THEN spec], fact w, fact ns)
    have sw: "ri_proc_wf G T S" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, fact hsc)
    have dw: "ri_proc_wf G T (ri_act_plug D W)" by (rule ri_act_plug_wf, fact dc, fact w)
    have first: "ri_sc G T (RIPPar (ri_act_plug C W) Q) (RIPPar (RIPPar S (ri_act_plug D W)) (RIPPar A R))"
      by (rule ri_sc.SCPar, fact hsc, fact ssc)
    have second: "ri_sc G T (RIPPar (RIPPar S (ri_act_plug D W)) (RIPPar A R)) (RIPPar (RIPPar S A) (RIPPar (ri_act_plug D W) R))"
      by (rule ri_colour_par_shuffle, fact sw, fact dw, fact aw, fact rw)
    show "ri_sc G T (ri_act_plug (RIAParL Q # C) W) (RIPPar (RIPPar S A) (ri_act_plug (RIAParL R # D) W))"
      by (simp only: ri_act_plug.simps, rule ri_sc.SCTrans, fact first, fact second)
  qed
  show ?thesis unfolding ri_colour_context_def
    by (rule conjI, fact d, rule conjI, fact adr, rule conjI, fact fact0, rule conjI, fact cut, fact unif)
qed

lemma ri_colour_context_Right:
  assumes ok: "ri_colour_ok (ri_act_plug (RIAParR Q # C) B) xs ys"
    and cf: "ri_colour_context G T C H U B (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) S D"
    and sf: "ri_colour_fact G T Q (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) A R"
  shows "ri_colour_context G T (RIAParR Q # C) H U B xs ys (RIPPar A S) (RIAParR R # D)"
proof -
  note c = cf[unfolded ri_colour_context_def]
  note dc = c[THEN conjunct1]
  note addr = c[THEN conjunct2, THEN conjunct1]
  note f = c[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cuts = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note sfacts = sf[unfolded ri_colour_fact_def]
  note sibling_cut = sfacts[THEN conjunct2, THEN conjunct1]
  note ssc = sfacts[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  have aw: "ri_proc_wf G T A" by (rule ri_all_cuts_typed, fact sfacts[THEN conjunct1])
  have rw: "ri_proc_wf G T R" by (rule ri_all_cuts_typed, fact sibling_cut)
  have d: "ri_act_wf G T (RIAParR R # D) H U"
    by (rule ri_act_wf.ARight, fact rw, fact dc)
  have adr: "ri_active_address (RIAParR R # D) = ri_active_address (RIAParR Q # C)"
    by (simp only: ri_active_address.simps addr)
  have f0: "ri_colour_ok (RIPPar Q (ri_act_plug C B)) xs ys" using ok by (simp only: ri_act_plug.simps)
  have fact0: "ri_colour_fact G T (ri_act_plug (RIAParR Q # C) B) xs ys (RIPPar A S) (ri_act_plug (RIAParR R # D) B)"
    by (simp only: ri_act_plug.simps, rule ri_colour_par_fact, fact f0, fact sf, fact f)
  have shape: "\<forall>i\<in>set xs. (\<exists>j. i = RIBLeft # j) \<or> (\<exists>j. i = RIBRight # j)"
    using f0 unfolding ri_colour_ok_def ri_all_positions_par ri_path_prefix_def by auto
  have cut: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_all_cuts G T (ri_act_plug (RIAParR Q # C) W) xs (ri_act_plug (RIAParR R # D) W)"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W"
    have hc: "ri_all_cuts G T (ri_act_plug C W) (ri_colour_paths RIBRight xs) (ri_act_plug D W)"
      by (rule mp, rule cuts[THEN spec], fact w)
    show "ri_all_cuts G T (ri_act_plug (RIAParR Q # C) W) xs (ri_act_plug (RIAParR R # D) W)"
      by (simp only: ri_act_plug.simps, rule ri_colour_par_cuts, fact shape, fact sibling_cut, fact hc)
  qed
  have unif: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
    ri_sc G T (ri_act_plug (RIAParR Q # C) W) (RIPPar (RIPPar A S) (ri_act_plug (RIAParR R # D) W))"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W" and ns: "ri_proc_names W \<subseteq> ri_proc_names B"
    have hsc: "ri_sc G T (ri_act_plug C W) (RIPPar S (ri_act_plug D W))"
      by (rule mp, rule mp, rule uniform[THEN spec], fact w, fact ns)
    have sw: "ri_proc_wf G T S" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, fact hsc)
    have dw: "ri_proc_wf G T (ri_act_plug D W)" by (rule ri_act_plug_wf, fact dc, fact w)
    have first: "ri_sc G T (RIPPar Q (ri_act_plug C W)) (RIPPar (RIPPar A R) (RIPPar S (ri_act_plug D W)))"
      by (rule ri_sc.SCPar, fact ssc, fact hsc)
    have second: "ri_sc G T (RIPPar (RIPPar A R) (RIPPar S (ri_act_plug D W))) (RIPPar (RIPPar A S) (RIPPar R (ri_act_plug D W)))"
      by (rule ri_colour_par_shuffle, fact aw, fact rw, fact sw, fact dw)
    show "ri_sc G T (ri_act_plug (RIAParR Q # C) W) (RIPPar (RIPPar A S) (ri_act_plug (RIAParR R # D) W))"
      by (simp only: ri_act_plug.simps, rule ri_sc.SCTrans, fact first, fact second)
  qed
  show ?thesis unfolding ri_colour_context_def
    by (rule conjI, fact d, rule conjI, fact adr, rule conjI, fact fact0, rule conjI, fact cut, fact unif)
qed

lemma ri_colour_context_New:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "n \<notin> dom G"
    and ok: "ri_colour_ok (ri_act_plug (RIANew n K # C) B) xs ys"
    and cf: "ri_colour_context (G(n := Some K)) T C H U B (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys) S D"
  shows "ri_colour_context G T (RIANew n K # C) H U B xs ys (RIPNew n K S) (RIANew n K # D)"
proof -
  let ?J = "G(n := Some K)"
  note c = cf[unfolded ri_colour_context_def]
  note dc = c[THEN conjunct1]
  note addr = c[THEN conjunct2, THEN conjunct1]
  note f = c[THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note cuts = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note uniform = c[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  note fc = f[unfolded ri_colour_fact_def]
  note an = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1]
  note bn = fc[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2]
  have f0: "ri_colour_ok (RIPNew n K (ri_act_plug C B)) xs ys" using ok by (simp only: ri_act_plug.simps)
  have sep: "n \<notin> ri_proc_names S \<or> n \<notin> ri_proc_names (ri_act_plug D B)"
    by (rule ri_colour_new_separation, fact f0, fact an, fact bn)
  have d: "ri_act_wf G T (RIANew n K # D) H U"
    by (rule ri_act_wf.ANew, fact fg, fact ft, fact fr, fact dc)
  have adr: "ri_active_address (RIANew n K # D) = ri_active_address (RIANew n K # C)"
    by (simp only: ri_active_address.simps addr)
  have fact0: "ri_colour_fact G T (ri_act_plug (RIANew n K # C) B) xs ys
    (RIPNew n K S) (ri_act_plug (RIANew n K # D) B)"
    by (simp only: ri_act_plug.simps, rule ri_colour_new_fact, fact fg, fact ft, fact fr, fact f0, fact f)
  have shape: "\<forall>i\<in>set xs. \<exists>j. i = RIBBody # j"
    using f0 unfolding ri_colour_ok_def ri_all_positions_new ri_path_prefix_def by auto
  have cut: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_all_cuts G T (ri_act_plug (RIANew n K # C) W) xs (ri_act_plug (RIANew n K # D) W)"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W"
    have hc: "ri_all_cuts ?J T (ri_act_plug C W) (ri_colour_paths RIBBody xs) (ri_act_plug D W)"
      by (rule mp, rule cuts[THEN spec], fact w)
    show "ri_all_cuts G T (ri_act_plug (RIANew n K # C) W) xs (ri_act_plug (RIANew n K # D) W)"
      by (simp only: ri_act_plug.simps, rule ri_colour_new_cuts, fact fg, fact ft, fact fr, fact shape, fact hc)
  qed
  have unif: "\<forall>W. ri_proc_wf H U W \<longrightarrow> ri_proc_names W \<subseteq> ri_proc_names B \<longrightarrow>
    ri_sc G T (ri_act_plug (RIANew n K # C) W) (RIPPar (RIPNew n K S) (ri_act_plug (RIANew n K # D) W))"
  proof (intro allI impI)
    fix W assume w: "ri_proc_wf H U W" and ns: "ri_proc_names W \<subseteq> ri_proc_names B"
    have hsc: "ri_sc ?J T (ri_act_plug C W) (RIPPar S (ri_act_plug D W))"
      by (rule mp, rule mp, rule uniform[THEN spec], fact w, fact ns)
    have sw: "ri_proc_wf ?J T S" by (rule ri_completion_wf_par_components[THEN conjunct1], rule ri_sc_target, fact hsc)
    have dw: "ri_proc_wf ?J T (ri_act_plug D W)" by (rule ri_act_plug_wf, fact dc, fact w)
    have shrink: "ri_proc_names (ri_act_plug D W) \<subseteq> ri_proc_names (ri_act_plug D B)"
      by (rule ri_colour_plug_names_mono, fact ns)
    have sepW: "n \<notin> ri_proc_names S \<or> n \<notin> ri_proc_names (ri_act_plug D W)"
      using sep shrink by blast
    have first: "ri_sc G T (RIPNew n K (ri_act_plug C W)) (RIPNew n K (RIPPar S (ri_act_plug D W)))"
      by (rule ri_sc.SCNew, fact fg, fact ft, fact fr, fact hsc)
    have second: "ri_sc G T (RIPNew n K (RIPPar S (ri_act_plug D W)))
      (RIPPar (RIPNew n K S) (RIPNew n K (ri_act_plug D W)))"
      by (rule ri_colour_new_split, fact fg, fact ft, fact fr, fact sw, fact dw, fact sepW)
    show "ri_sc G T (ri_act_plug (RIANew n K # C) W) (RIPPar (RIPNew n K S) (ri_act_plug (RIANew n K # D) W))"
      by (simp only: ri_act_plug.simps, rule ri_sc.SCTrans, fact first, fact second)
  qed
  show ?thesis unfolding ri_colour_context_def
    by (rule conjI, fact d, rule conjI, fact adr, rule conjI, fact fact0, rule conjI, fact cut, fact unif)
qed

text \<open>Uniform terminal factorization, driven by the actual two-colour
partition of the source. The spectator S is kept fixed, and the same
right context D works for every well-typed name-shrinking replacement.\<close>
theorem ri_colour_context_factor:
  assumes ctx: "ri_act_wf G T C H U" and w: "ri_proc_wf H U B"
    and ok: "ri_colour_ok (ri_act_plug C B) xs ys"
    and outside: "set xs \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
  shows "\<exists>S D. ri_colour_context G T C H U B xs ys S D"
  using ctx ok outside w
proof (induction arbitrary: xs ys rule: ri_act_wf.induct)
  case AHole
  have ok: "ri_colour_ok B xs ys" using AHole.prems(1) by (simp only: ri_act_plug.simps)
  have em: "set xs = {}" using AHole.prems(2) by simp
  show ?case by (rule ri_colour_context_empty, fact AHole.prems(3), fact ok, fact em)
next
  case (ALeft G T C H U Q)
  have ok: "ri_colour_ok (RIPPar (ri_act_plug C B) Q) xs ys" using ALeft.prems(1) by (simp only: ri_act_plug.simps)
  have hok: "ri_colour_ok (ri_act_plug C B) (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys)"
    by (rule ri_colour_par_ok(1), fact ok)
  have sok: "ri_colour_ok Q (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys)"
    by (rule ri_colour_par_ok(2), fact ok)
  have sub: "set (ri_colour_paths RIBLeft xs) \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
    using ALeft.prems(2) unfolding ri_act_plug.simps ri_colour_paths_set ri_all_positions_par ri_path_prefix_def by auto
  from ALeft.IH[OF hok sub ALeft.prems(3)] obtain S D where cf: "ri_colour_context G T C H U B
    (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) S D" by (elim exE)
  from ri_colour_factor[OF ALeft.hyps(2) sok] obtain A R where sf: "ri_colour_fact G T Q
    (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) A R" by (elim exE)
  have f: "ri_colour_context G T (RIAParL Q # C) H U B xs ys (RIPPar S A) (RIAParL R # D)"
    by (rule ri_colour_context_Left, fact ALeft.prems(1), fact cf, fact sf)
  show ?case by (rule exI[where x="RIPPar S A"], rule exI[where x="RIAParL R # D"], fact f)
next
  case (ARight G T Q C H U)
  have ok: "ri_colour_ok (RIPPar Q (ri_act_plug C B)) xs ys" using ARight.prems(1) by (simp only: ri_act_plug.simps)
  have hok: "ri_colour_ok (ri_act_plug C B) (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys)"
    by (rule ri_colour_par_ok(2), fact ok)
  have sok: "ri_colour_ok Q (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys)"
    by (rule ri_colour_par_ok(1), fact ok)
  have sub: "set (ri_colour_paths RIBRight xs) \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
    using ARight.prems(2) unfolding ri_act_plug.simps ri_colour_paths_set ri_all_positions_par ri_path_prefix_def by auto
  from ARight.IH[OF hok sub ARight.prems(3)] obtain S D where cf: "ri_colour_context G T C H U B
    (ri_colour_paths RIBRight xs) (ri_colour_paths RIBRight ys) S D" by (elim exE)
  from ri_colour_factor[OF ARight.hyps(1) sok] obtain A R where sf: "ri_colour_fact G T Q
    (ri_colour_paths RIBLeft xs) (ri_colour_paths RIBLeft ys) A R" by (elim exE)
  have f: "ri_colour_context G T (RIAParR Q # C) H U B xs ys (RIPPar A S) (RIAParR R # D)"
    by (rule ri_colour_context_Right, fact ARight.prems(1), fact cf, fact sf)
  show ?case by (rule exI[where x="RIPPar A S"], rule exI[where x="RIAParR R # D"], fact f)
next
  case (ANew G T n K C H U)
  have ok: "ri_colour_ok (RIPNew n K (ri_act_plug C B)) xs ys" using ANew.prems(1) by (simp only: ri_act_plug.simps)
  have hok: "ri_colour_ok (ri_act_plug C B) (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys)"
    by (rule ri_colour_new_ok, fact ok)
  have sub: "set (ri_colour_paths RIBBody xs) \<subseteq> ri_all_positions (ri_act_plug C RIPZero)"
    using ANew.prems(2) unfolding ri_act_plug.simps ri_colour_paths_set ri_all_positions_new ri_path_prefix_def by auto
  from ANew.IH[OF hok sub ANew.prems(3)] obtain S D where cf: "ri_colour_context (G(n := Some K)) T C H U B
    (ri_colour_paths RIBBody xs) (ri_colour_paths RIBBody ys) S D" by (elim exE)
  have f: "ri_colour_context G T (RIANew n K # C) H U B xs ys (RIPNew n K S) (RIANew n K # D)"
    by (rule ri_colour_context_New, fact ANew.hyps(1), fact ANew.hyps(2), fact ANew.hyps(3), fact ANew.prems(1), fact cf)
  show ?case by (rule exI[where x="RIPNew n K S"], rule exI[where x="RIANew n K # D"], fact f)
qed

end
