theory RI_Free_Active_Leaf
  imports RI_Pack_Acquisition_Outer
begin

text \<open>A selected active leaf with no surrounding owner of any of
its free names. Its continuation is retained, not replaced by a tag.
The relation is on the existing nominal quotient.\<close>
inductive ri_free_leaf :: "'d::fs ri_proc \<Rightarrow> ri_boundary_path \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  FLRoot: "[] \<in> ri_all_positions A \<Longrightarrow> ri_free_leaf A [] A"
| FLLeft: "ri_free_leaf P i A \<Longrightarrow> ri_free_leaf (RIPPar P Q) (RIBLeft # i) A"
| FLRight: "ri_free_leaf Q i A \<Longrightarrow> ri_free_leaf (RIPPar P Q) (RIBRight # i) A"
| FLNew: "ri_free_leaf P i A \<Longrightarrow> n \<notin> ri_proc_names A \<Longrightarrow> ri_free_leaf (RIPNew n K P) (RIBBody # i) A"

lemma ri_free_leaf_names:
  assumes h: "ri_free_leaf P i A"
  shows "ri_proc_names A \<subseteq> ri_proc_names P"
  using h by (induction rule: ri_free_leaf.induct) (auto simp: ri_names_par ri_names_new)

lemma ri_free_leaf_position:
  assumes h: "ri_free_leaf P i A"
  shows "i \<in> ri_all_positions P"
  using h
proof (induction rule: ri_free_leaf.induct)
  case FLRoot show ?case by (fact FLRoot.hyps)
next
  case FLLeft
  show ?case unfolding ri_all_positions_par ri_path_prefix_def append_Cons append_Nil
    by (rule UnI1, rule imageI, fact FLLeft.IH)
next
  case FLRight
  show ?case unfolding ri_all_positions_par ri_path_prefix_def append_Cons append_Nil
    by (rule UnI2, rule imageI, fact FLRight.IH)
next
  case FLNew
  show ?case unfolding ri_all_positions_new ri_path_prefix_def append_Cons append_Nil
    by (rule imageI, fact FLNew.IH)
qed

lemma ri_free_leaf_perm:
  assumes h: "ri_free_leaf P i A"
  shows "ri_free_leaf (p \<bullet> P) i (p \<bullet> A)"
  using h
proof (induction rule: ri_free_leaf.induct)
  case FLRoot
  show ?case by (rule ri_free_leaf.FLRoot, rule ri_leaf_root_perm, fact FLRoot.hyps)
next
  case FLLeft
  show ?case unfolding ri_proc.perm_simps by (rule ri_free_leaf.FLLeft, fact FLLeft.IH)
next
  case FLRight
  show ?case unfolding ri_proc.perm_simps by (rule ri_free_leaf.FLRight, fact FLRight.IH)
next
  case FLNew
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_free_leaf.FLNew, fact FLNew.IH, rule ri_sc_name_fresh_perm, fact FLNew.hyps(2))
qed

lemma ri_free_leaf_new_raw:
  assumes h: "ri_free_leaf S i A"
  shows "(\<exists>n K P. S = RIPNew n K P) \<longrightarrow>
    (\<exists>b L Q j. S = RIPNew b L Q \<and> i = RIBBody # j \<and> ri_free_leaf Q j A \<and> b \<notin> ri_proc_names A)"
  using h
proof (induction rule: ri_free_leaf.induct)
  case FLRoot
  show ?case using FLRoot.hyps by (auto simp: ri_all_positions_new ri_path_prefix_def)
next
  case FLLeft show ?case by (simp add: ri_proc.eq_iff)
next
  case FLRight show ?case by (simp add: ri_proc.eq_iff)
next
  case (FLNew P i A n K)
  have witness: "RIPNew n K P = RIPNew n K P \<and> RIBBody # i = RIBBody # i \<and>
    ri_free_leaf P i A \<and> n \<notin> ri_proc_names A"
    by (rule conjI, rule refl, rule conjI, rule refl, rule conjI, fact FLNew.hyps(1), fact FLNew.hyps(2))
  show ?case using witness by blast
qed

lemma ri_free_leaf_new:
  "ri_free_leaf (RIPNew n K P) (RIBBody # i) A \<longleftrightarrow>
    ri_free_leaf P i A \<and> n \<notin> ri_proc_names A"
proof (rule iffI)
  assume h: "ri_free_leaf (RIPNew n K P) (RIBBody # i) A"
  have nf: "n \<notin> ri_proc_names A"
    using ri_free_leaf_names[OF h] unfolding ri_names_new by blast
  have shape: "\<exists>b L Q. RIPNew n K P = RIPNew b L Q"
    by (rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule refl)
  have raw: "\<exists>b L Q j. RIPNew n K P = RIPNew b L Q \<and> RIBBody # i = RIBBody # j \<and>
      ri_free_leaf Q j A \<and> b \<notin> ri_proc_names A"
    by (rule mp, rule ri_free_leaf_new_raw, fact h, fact shape)
  from raw obtain b L Q j where eq: "RIPNew n K P = RIPNew b L Q" and ij: "RIBBody # i = RIBBody # j"
    and q: "ri_free_leaf Q j A" and bf: "b \<notin> ri_proc_names A" by (elim exE conjE)
  have ji: "j = i" using ij by simp
  have qq: "ri_free_leaf Q i A" by (fact q[unfolded ji])
  have pp: "ri_free_leaf P i A"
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
    have fixed: "?p \<bullet> A = A"
      by (rule swap_fresh_fresh, rule ri_proc_name_fresh[THEN iffD2], fact bf,
          rule ri_proc_name_fresh[THEN iffD2], fact nf)
    have moved: "ri_free_leaf (?p \<bullet> Q) i (?p \<bullet> A)" by (rule ri_free_leaf_perm, fact qq)
    show ?thesis by (fact moved[unfolded body fixed])
  qed
  show "ri_free_leaf P i A \<and> n \<notin> ri_proc_names A" by (rule conjI, fact pp, fact nf)
next
  assume h: "ri_free_leaf P i A \<and> n \<notin> ri_proc_names A"
  show "ri_free_leaf (RIPNew n K P) (RIBBody # i) A"
    by (rule ri_free_leaf.FLNew, fact h[THEN conjunct1], fact h[THEN conjunct2])
qed

lemma ri_free_leaf_left [simp]:
  "ri_free_leaf (RIPPar P Q) (RIBLeft # i) A \<longleftrightarrow> ri_free_leaf P i A"
  by (auto elim: ri_free_leaf.cases intro: ri_free_leaf.FLLeft simp: ri_proc.eq_iff ri_all_positions_par ri_path_prefix_def)
lemma ri_free_leaf_right [simp]:
  "ri_free_leaf (RIPPar P Q) (RIBRight # i) A \<longleftrightarrow> ri_free_leaf Q i A"
  by (auto elim: ri_free_leaf.cases intro: ri_free_leaf.FLRight simp: ri_proc.eq_iff ri_all_positions_par ri_path_prefix_def)
lemma ri_free_leaf_root:
  assumes root: "[] \<in> ri_all_positions P"
  shows "ri_free_leaf P i A \<longleftrightarrow> i = [] \<and> A = P"
proof (rule iffI)
  assume h: "ri_free_leaf P i A"
  from h root show "i = [] \<and> A = P"
    by (cases rule: ri_free_leaf.cases) (auto simp: ri_all_positions_par ri_all_positions_new ri_path_prefix_def)
next
  assume h: "i = [] \<and> A = P"
  show "ri_free_leaf P i A" unfolding h[THEN conjunct1] h[THEN conjunct2]
    by (rule ri_free_leaf.FLRoot, fact root)
qed

text \<open>When the free selected leaf is the only active occurrence,
all parallel spectators are zero modulo SC, and every outer restriction
is vacuous. This is an actual typed SC theorem, not a cancellation axiom.\<close>
theorem ri_free_leaf_singleton_sc:
  assumes w: "ri_proc_wf G T P" and leaf: "ri_free_leaf P i A"
    and single: "ri_all_positions P = {i}" and aw: "ri_proc_wf G T A"
  shows "ri_sc G T P A"
  using w leaf single aw
proof (induction arbitrary: i A rule: ri_proc_wf.induct)
  case WFZero
  show ?case using WFZero.prems(2) by simp
next
  case (WFPar G T P Q)
  have pos: "i \<in> ri_all_positions (RIPPar P Q)" by (rule ri_free_leaf_position, fact WFPar.prems(1))
  have split_at: "(\<exists>j. i = RIBLeft # j \<and> j \<in> ri_all_positions P) \<or>
    (\<exists>j. i = RIBRight # j \<and> j \<in> ri_all_positions Q)"
    using pos unfolding ri_all_positions_par ri_path_prefix_def by auto
  from split_at show ?case
  proof (elim disjE)
    assume ex: "\<exists>j. i = RIBLeft # j \<and> j \<in> ri_all_positions P"
    from ex obtain j where eq: "i = RIBLeft # j" and jm: "j \<in> ri_all_positions P" by (elim exE conjE)
    have lp: "ri_free_leaf P j A" by (fact WFPar.prems(1)[unfolded eq ri_free_leaf_left])
    have ps: "ri_all_positions P = {j}" and qe: "ri_all_positions Q = {}"
      using WFPar.prems(2) jm unfolding eq ri_all_positions_par ri_path_prefix_def by auto+
    have p: "ri_sc G T P A" by (rule WFPar.IH(1), fact lp, fact ps, fact WFPar.prems(3))
    have q: "ri_sc G T Q RIPZero" by (rule ri_all_positions_empty_sc, fact WFPar.hyps(4), fact qe)
    show ?thesis by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact p, fact q, rule ri_sc_par_unit, fact WFPar.prems(3))
  next
    assume ex: "\<exists>j. i = RIBRight # j \<and> j \<in> ri_all_positions Q"
    from ex obtain j where eq: "i = RIBRight # j" and jm: "j \<in> ri_all_positions Q" by (elim exE conjE)
    have lq: "ri_free_leaf Q j A" by (fact WFPar.prems(1)[unfolded eq ri_free_leaf_right])
    have pe: "ri_all_positions P = {}" and qs: "ri_all_positions Q = {j}"
      using WFPar.prems(2) jm unfolding eq ri_all_positions_par ri_path_prefix_def by auto+
    have p: "ri_sc G T P RIPZero" by (rule ri_all_positions_empty_sc, fact WFPar.hyps(3), fact pe)
    have q: "ri_sc G T Q A" by (rule WFPar.IH(2), fact lq, fact qs, fact WFPar.prems(3))
    show ?thesis by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact p, fact q,
      rule ri_sc.SCSym, rule ri_colour_left_unit, fact WFPar.prems(3))
  qed
next
  case (WFNew G T r K P)
  have pos: "i \<in> ri_all_positions (RIPNew r K P)" by (rule ri_free_leaf_position, fact WFNew.prems(1))
  from pos obtain j where eq: "i = RIBBody # j" and jm: "j \<in> ri_all_positions P"
    unfolding ri_all_positions_new ri_path_prefix_def by auto
  have lp: "ri_free_leaf P j A" using WFNew.prems(1) unfolding eq ri_free_leaf_new by (rule conjunct1)
  have ps: "ri_all_positions P = {j}" using WFNew.prems(2) jm unfolding eq ri_all_positions_new ri_path_prefix_def by auto
  have big: "ri_proc_wf (G(r := Some K)) T A" by (rule ri_owner_weaken_one, fact WFNew.prems(3), fact WFNew.hyps(3))
  have sc: "ri_sc (G(r := Some K)) T P A" by (rule WFNew.IH, fact lp, fact ps, fact big)
  show ?case by (rule ri_sc.SCTrans, rule ri_sc.SCNew, fact WFNew.hyps(1), fact WFNew.hyps(2), fact WFNew.hyps(3), fact sc,
      rule ri_sc_vacuous_new, fact WFNew.prems(3), fact WFNew.hyps(3))
next
  case WFRep
  show ?case using WFRep.prems(1) WFRep.prems(3)
    by (auto simp: ri_free_leaf_root intro: ri_sc.SCRef)
next
  case WFNIn
  show ?case using WFNIn.prems(1) WFNIn.prems(3)
    by (auto simp: ri_free_leaf_root intro: ri_sc.SCRef)
next
  case WFNOut
  show ?case using WFNOut.prems(1) WFNOut.prems(3)
    by (auto simp: ri_free_leaf_root intro: ri_sc.SCRef)
next
  case WFVIn
  show ?case using WFVIn.prems(1) WFVIn.prems(3)
    by (auto simp: ri_free_leaf_root intro: ri_sc.SCRef)
next
  case WFVOut
  show ?case using WFVOut.prems(1) WFVOut.prems(3)
    by (auto simp: ri_free_leaf_root intro: ri_sc.SCRef)
next
  case WFNGuard
  show ?case using WFNGuard.prems(1) WFNGuard.prems(3)
    by (auto simp: ri_free_leaf_root intro: ri_sc.SCRef)
next
  case WFVGuard
  show ?case using WFVGuard.prems(1) WFVGuard.prems(3)
    by (auto simp: ri_free_leaf_root intro: ri_sc.SCRef)
qed

end
