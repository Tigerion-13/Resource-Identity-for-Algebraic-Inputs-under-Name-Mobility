theory RI_Name_Receive_Exact
  imports RI_Pack_Acquisition_Outer
begin

section \<open>Free Active Leaf\<close>

(* Source theory: RI_Free_Active_Leaf (v1.1.0). Original body follows. *)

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


section \<open>Name Head Continuation\<close>

(* Source theory: RI_Name_Head_Continuation (v1.1.0). Original body follows. *)

text \<open>Direct congruence of two name-input abstractions. This is not
SC cancellation: the witness is an original SC proof of the continuations
in the same extended environment. The following alignment and route
lemmas derive precisely the cancellation needed for isolated inputs.\<close>
definition ri_nin_head_eq :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> 'd ri_proc \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  "ri_nin_head_eq G T L M \<longleftrightarrow>
    (\<exists>a n K P Q. L = RIPNIn a n K P \<and> M = RIPNIn a n K Q \<and>
      G a = Some RINameKind \<and> n \<notin> dom G \<and> ri_sc (G(n := Some K)) T P Q)"

lemma ri_nin_head_eqI:
  assumes ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some K)) T P Q"
  shows "ri_nin_head_eq G T (RIPNIn a n K P) (RIPNIn a n K Q)"
  unfolding ri_nin_head_eq_def
  by (rule exI[where x=a], rule exI[where x=n], rule exI[where x=K], rule exI[where x=P], rule exI[where x=Q],
      rule conjI, rule refl, rule conjI, rule refl, rule conjI, fact ch, rule conjI, fact nf, fact sc)

lemma ri_nin_head_eq_sc:
  assumes rel: "ri_nin_head_eq G T L M"
  shows "ri_sc G T L M"
proof -
  from rel obtain a n K P Q where eq: "L = RIPNIn a n K P" "M = RIPNIn a n K Q"
    and ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some K)) T P Q"
    unfolding ri_nin_head_eq_def by (elim exE conjE)
  note fin = ri_sc_finite[OF sc]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  show ?thesis unfolding eq by (rule ri_sc.SCNIn, fact fg, fact fin[THEN conjunct2], fact ch, fact nf, fact sc)
qed

lemma ri_nin_head_eq_sym:
  assumes h: "ri_nin_head_eq G T L M"
  shows "ri_nin_head_eq G T M L"
proof -
  from h obtain a n K P Q where eq: "L = RIPNIn a n K P" "M = RIPNIn a n K Q"
    and ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some K)) T P Q"
    unfolding ri_nin_head_eq_def by (elim exE conjE)
  have rev_sc: "ri_sc (G(n := Some K)) T Q P"
    by (rule ri_sc.SCSym, fact sc)
  show ?thesis unfolding eq(1) eq(2)
    by (rule ri_nin_head_eqI, fact ch, fact nf, fact rev_sc)
qed

lemma ri_nin_head_eq_align:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes rel: "ri_nin_head_eq G T (RIPNIn a b K P) L" and bf: "b \<notin> dom G"
  shows "\<exists>Q. L = RIPNIn a b K Q \<and> ri_sc (G(b := Some K)) T P Q"
proof -
  from rel obtain u n D X Y where first: "RIPNIn a b K P = RIPNIn u n D X"
    and second: "L = RIPNIn u n D Y" and ch: "G u = Some RINameKind"
    and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some D)) T X Y"
    unfolding ri_nin_head_eq_def by (elim exE conjE)
  note fin = ri_sc_finite[OF sc]
  have fg: "finite (dom G)" using fin[THEN conjunct1] unfolding ri_scope_dom_update by simp
  let ?p = "(atom n \<rightleftharpoons> atom b)"
  have al: "RIPNIn u n D X = RIPNIn u b D (?p \<bullet> X)"
    by (rule ri_nin_typed_alpha, rule ri_sc_source, fact sc, fact bf)
  have ar: "RIPNIn u n D Y = RIPNIn u b D (?p \<bullet> Y)"
    by (rule ri_nin_typed_alpha, rule ri_sc_target, fact sc, fact bf)
  have aligned: "RIPNIn a b K P = RIPNIn u b D (?p \<bullet> X)"
    by (rule trans, fact first, fact al)
  have au: "u = a" and kd: "D = K" and px: "?p \<bullet> X = P"
    using aligned by (simp_all add: ri_proc.eq_iff Abs1_eq)
  note fix_at = ri_name_swap_outer[OF fg fin[THEN conjunct2] nf bf]
  have pn: "?p \<bullet> n = b" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (G(n := Some D)) = G(b := Some D)"
    by (simp only: ri_ctx_update_perm fix_at(1) pn)
  have moved_raw: "ri_sc (?p \<bullet> (G(n := Some D))) (?p \<bullet> T) (?p \<bullet> X) (?p \<bullet> Y)"
    by (rule ri_sc_perm_forward, fact sc)
  have moved_at_b: "ri_sc (G(b := Some D)) T (?p \<bullet> X) (?p \<bullet> Y)"
    by (rule moved_raw[unfolded env fix_at(2)])
  have moved: "ri_sc (G(b := Some K)) T P (?p \<bullet> Y)"
    using moved_at_b by (simp only: kd px)
  have eq_raw: "L = RIPNIn u b D (?p \<bullet> Y)"
    by (rule trans[OF second ar])
  have eq: "L = RIPNIn a b K (?p \<bullet> Y)"
    using eq_raw by (simp only: au kd)
  show ?thesis by (rule exI[where x="?p \<bullet> Y"], rule conjI, fact eq, fact moved)
qed

lemma ri_nin_head_eq_trans:
  assumes l: "ri_nin_head_eq G T L M" and r: "ri_nin_head_eq G T M N"
  shows "ri_nin_head_eq G T L N"
proof -
  from l obtain a n K P Q where eq: "L = RIPNIn a n K P" "M = RIPNIn a n K Q"
    and ch: "G a = Some RINameKind" and nf: "n \<notin> dom G" and sc: "ri_sc (G(n := Some K)) T P Q"
    unfolding ri_nin_head_eq_def by (elim exE conjE)
  have ex: "\<exists>A. N = RIPNIn a n K A \<and> ri_sc (G(n := Some K)) T Q A"
    by (rule ri_nin_head_eq_align, fact r[unfolded eq(2)], fact nf)
  from ex obtain A where n: "N = RIPNIn a n K A" and qa: "ri_sc (G(n := Some K)) T Q A" by (elim exE conjE)
  show ?thesis unfolding eq(1) n by (rule ri_nin_head_eqI, fact ch, fact nf, rule ri_sc.SCTrans, fact sc, fact qa)
qed

lemma ri_nin_head_eq_body:
  assumes h: "ri_nin_head_eq G T (RIPNIn a b K P) (RIPNIn a b K Q)" and bf: "b \<notin> dom G"
  shows "ri_sc (G(b := Some K)) T P Q"
proof -
  from ri_nin_head_eq_align[OF h bf] obtain A where eq: "RIPNIn a b K Q = RIPNIn a b K A"
    and sc: "ri_sc (G(b := Some K)) T P A" by (elim exE conjE)
  have same: "A = Q" using eq by (simp add: ri_proc.eq_iff Abs1_eq)
  show ?thesis by (fact sc[unfolded same])
qed

text \<open>Only the source leaf is required to be typed in the smaller
public environment. Strengthening follows the actual body SC, whose free
names are retained. No restriction around a continuation is moved into it.\<close>
lemma ri_nin_head_eq_local:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ext: "ri_ctx_extends B G" and nf: "n \<notin> dom G"
    and ch_big: "G a = Some RINameKind" and sc: "ri_sc (G(n := Some K)) T P Q"
    and wf: "ri_proc_wf B T (RIPNIn a n K P)"
  shows "ri_nin_head_eq B T (RIPNIn a n K P) (RIPNIn a n K Q)"
proof -
  have names: "ri_proc_names (RIPNIn a n K P) \<subseteq> dom B" by (rule ri_proc_wf_names, fact wf)
  have am: "a \<in> dom B" using names unfolding ri_names_nin by auto
  have ch: "B a = Some RINameKind"
  proof -
    from am obtain D where dec: "B a = Some D" unfolding dom_def by blast
    have eq: "G a = Some D" by (rule ri_ctx_extends_at, fact ext, fact dec)
    have kd: "D = RINameKind" using eq ch_big by simp
    show ?thesis by (fact dec[unfolded kd])
  qed
  have nb: "n \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact ext, fact nf)
  have sub: "ri_proc_names P \<subseteq> dom (B(n := Some K))"
    using names unfolding ri_names_nin ri_scope_dom_update by auto
  have small: "ri_sc (B(n := Some K)) T P Q"
    by (rule ri_sc_strengthen_names, fact sc, rule ri_ctx_extends_update_same, fact ext, fact sub)
  show ?thesis by (rule ri_nin_head_eqI, fact ch, fact nb, fact small)
qed


section \<open>Name Head Route\<close>

(* Source theory: RI_Name_Head_Route (v1.1.0). Original body follows. *)

definition ri_nin_view where
  "ri_nin_view B T P i L \<longleftrightarrow> (\<exists>A. ri_free_leaf P i A \<and> ri_nin_head_eq B T A L)"

lemma ri_nin_view_position:
  "ri_nin_view B T P i L \<Longrightarrow> i \<in> ri_all_positions P"
  unfolding ri_nin_view_def by (blast intro: ri_free_leaf_position)

lemma ri_nin_view_typed:
  assumes h: "ri_nin_view B T P i L"
  shows "ri_proc_wf B T L"
  using h unfolding ri_nin_view_def by (meson ri_nin_head_eq_sc ri_sc_target)

lemma ri_nin_view_left [simp]:
  "ri_nin_view B T (RIPPar P Q) (RIBLeft # i) L \<longleftrightarrow> ri_nin_view B T P i L"
  unfolding ri_nin_view_def by simp
lemma ri_nin_view_right [simp]:
  "ri_nin_view B T (RIPPar P Q) (RIBRight # i) L \<longleftrightarrow> ri_nin_view B T Q i L"
  unfolding ri_nin_view_def by simp
lemma ri_nin_view_new:
  assumes nf: "r \<notin> dom B"
  shows "ri_nin_view B T (RIPNew r K P) (RIBBody # i) L \<longleftrightarrow> ri_nin_view B T P i L"
proof (rule iffI)
  assume h: "ri_nin_view B T (RIPNew r K P) (RIBBody # i) L"
  show "ri_nin_view B T P i L" using h unfolding ri_nin_view_def ri_free_leaf_new by blast
next
  assume h: "ri_nin_view B T P i L"
  from h obtain A where leaf: "ri_free_leaf P i A" and eq: "ri_nin_head_eq B T A L"
    unfolding ri_nin_view_def by (elim exE conjE)
  have aw: "ri_proc_wf B T A" by (rule ri_sc_source, rule ri_nin_head_eq_sc, fact eq)
  have names: "ri_proc_names A \<subseteq> dom B" by (rule ri_proc_wf_names, fact aw)
  have absent: "r \<notin> ri_proc_names A" using names nf by blast
  have outer: "ri_free_leaf (RIPNew r K P) (RIBBody # i) A"
    by (rule ri_free_leaf.FLNew, fact leaf, fact absent)
  show "ri_nin_view B T (RIPNew r K P) (RIBBody # i) L" unfolding ri_nin_view_def
    by (rule exI[where x=A], rule conjI, fact outer, fact eq)
qed

lemma ri_nin_view_root:
  assumes root: "[] \<in> ri_all_positions P"
  shows "ri_nin_view B T P i L \<longleftrightarrow> i = [] \<and> ri_nin_head_eq B T P L"
  unfolding ri_nin_view_def ri_free_leaf_root[OF root] by auto

lemma ri_nin_head_eq_other:
  "\<not> ri_nin_head_eq B T (RIPVOut a v :: 'd::{fs,ab_group_add} ri_proc) L"
  "\<not> ri_nin_head_eq B T (RIPNOut a b :: 'd::{fs,ab_group_add} ri_proc) L"
  "\<not> ri_nin_head_eq B T (RIPVIn e x P) L"
  "\<not> ri_nin_head_eq B T (RIPNGuard c P) L"
  "\<not> ri_nin_head_eq B T (RIPVGuard d P) L"
  "\<not> ri_nin_head_eq B T (RIPRep P) L"
  unfolding ri_nin_head_eq_def by (auto simp: ri_proc.eq_iff)

lemma ri_nin_view_other:
  "\<not> ri_nin_view B T (RIPVOut a v :: 'd::{fs,ab_group_add} ri_proc) i L"
  "\<not> ri_nin_view B T (RIPNOut a b :: 'd::{fs,ab_group_add} ri_proc) i L"
  "\<not> ri_nin_view B T (RIPVIn e x P) i L"
  "\<not> ri_nin_view B T (RIPNGuard c P) i L"
  "\<not> ri_nin_view B T (RIPVGuard d P) i L"
  "\<not> ri_nin_view B T (RIPRep P) i L"
  by (simp_all add: ri_nin_view_root ri_nin_head_eq_other)

lemma ri_nin_head_eq_local_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes ext: "ri_ctx_extends B G" and nf: "n \<notin> dom G" and ch: "G a = Some RINameKind"
    and sc: "ri_sc (G(n := Some K)) T P Q"
  shows "ri_nin_head_eq B T (RIPNIn a n K P) L \<longleftrightarrow> ri_nin_head_eq B T (RIPNIn a n K Q) L"
proof (rule iffI)
  assume rel: "ri_nin_head_eq B T (RIPNIn a n K P) L"
  have wf: "ri_proc_wf B T (RIPNIn a n K P)" by (rule ri_sc_source, rule ri_nin_head_eq_sc, fact rel)
  have pq: "ri_nin_head_eq B T (RIPNIn a n K P) (RIPNIn a n K Q)"
    by (rule ri_nin_head_eq_local, fact ext, fact nf, fact ch, fact sc, fact wf)
  show "ri_nin_head_eq B T (RIPNIn a n K Q) L"
    by (rule ri_nin_head_eq_trans, rule ri_nin_head_eq_sym, fact pq, fact rel)
next
  assume rel: "ri_nin_head_eq B T (RIPNIn a n K Q) L"
  have wf: "ri_proc_wf B T (RIPNIn a n K Q)" by (rule ri_sc_source, rule ri_nin_head_eq_sc, fact rel)
  have qp: "ri_nin_head_eq B T (RIPNIn a n K Q) (RIPNIn a n K P)"
    by (rule ri_nin_head_eq_local, fact ext, fact nf, fact ch, rule ri_sc.SCSym, fact sc, fact wf)
  show "ri_nin_head_eq B T (RIPNIn a n K P) L"
    by (rule ri_nin_head_eq_trans, rule ri_nin_head_eq_sym, fact qp, fact rel)
qed

text \<open>The original all-occurrence certificate preserves the selected
free input abstraction modulo direct continuation congruence. The base
public environment stays fixed even when the actual SC proof goes under
an active restriction.\<close>
theorem ri_sc_nin_view:
  assumes sc: "ri_all_sc_route G T P Q c M" and pair: "(i,j) \<in> M"
    and ext: "ri_ctx_extends B G"
  shows "ri_nin_view B T P i L \<longleftrightarrow> ri_nin_view B T Q j L"
  using sc pair ext
proof (induction arbitrary: i j rule: ri_all_sc_route.induct)
  case SCRef
  show ?case using SCRef.prems(1) by simp
next
  case SCSym
  show ?case using SCSym.prems SCSym.IH by auto
next
  case (SCTrans G T P Q c1 m1 R c2 m2)
  from SCTrans.prems(1) obtain b where l: "(i,b) \<in> m1" and rr: "(b,j) \<in> m2"
    by (auto simp only: ri_route_comp_def mem_Collect_eq prod.inject)
  have e1: "ri_nin_view B T P i L \<longleftrightarrow> ri_nin_view B T Q b L"
    by (rule SCTrans.IH(1), fact l, fact SCTrans.prems(2))
  have e2: "ri_nin_view B T Q b L \<longleftrightarrow> ri_nin_view B T R j L"
    by (rule SCTrans.IH(2), fact rr, fact SCTrans.prems(2))
  show ?case by (rule trans, fact e1, fact e2)
next
  case SCParUnit
  show ?case using SCParUnit.prems(1) by auto
next
  case SCParComm
  show ?case using SCParComm.prems(1) by auto
next
  case SCParAssoc
  show ?case using SCParAssoc.prems(1) by auto
next
  case SCNewUnit
  show ?case using SCNewUnit.prems(1) by simp
next
  case (SCNewComm a G b T K D P)
  have af: "a \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCNewComm.prems(2), fact SCNewComm.hyps(1))
  have bf: "b \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCNewComm.prems(2), fact SCNewComm.hyps(2))
  show ?case using SCNewComm.prems(1) by (auto simp: ri_nin_view_new[OF af] ri_nin_view_new[OF bf])
next
  case (SCExtr a G P T K Q)
  have af: "a \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCExtr.prems(2), fact SCExtr.hyps(1))
  show ?case using SCExtr.prems(1) by (auto simp: ri_nin_view_new[OF af])
next
  case SCAlgOut
  show ?case by (simp add: ri_nin_view_other)
next
  case SCAlgNGuard
  show ?case by (simp add: ri_nin_view_other)
next
  case SCAlgVGuard
  show ?case by (simp add: ri_nin_view_other)
next
  case SCPar
  show ?case using SCPar.prems SCPar.IH by auto
next
  case SCRep
  show ?case by (simp add: ri_nin_view_other)
next
  case (SCNew G T a K P Q c1 m1)
  have af: "a \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact SCNew.prems(2), fact SCNew.hyps(3))
  have eg: "ri_ctx_extends B (G(a := Some K))"
    using SCNew.prems(2) SCNew.hyps(3) unfolding ri_ctx_extends_def dom_def by (auto simp: fun_upd_apply)
  show ?case using SCNew.prems(1) SCNew.IH[OF _ eg] by (auto simp: ri_nin_view_new[OF af])
next
  case (SCNIn G T a n K P Q c1 m1)
  have body: "ri_sc (G(n := Some K)) T P Q" by (rule ri_all_sc_route_forget, fact SCNIn.hyps(5))
  have eq: "ri_nin_head_eq B T (RIPNIn a n K P) L \<longleftrightarrow> ri_nin_head_eq B T (RIPNIn a n K Q) L"
    by (rule ri_nin_head_eq_local_iff, fact SCNIn.prems(2), fact SCNIn.hyps(4), fact SCNIn.hyps(3), fact body)
  show ?case using SCNIn.prems(1) by (simp add: ri_nin_view_root eq)
next
  case SCVIn
  show ?case by (simp add: ri_nin_view_other)
next
  case SCNGuard
  show ?case by (simp add: ri_nin_view_other)
next
  case SCVGuard
  show ?case by (simp add: ri_nin_view_other)
qed

lemma ri_nin_view_sc_singleton:
  assumes sc: "ri_sc G T P Q" and ext: "ri_ctx_extends B G"
    and view: "ri_nin_view B T P i L" and one: "ri_all_positions P = {i}"
  shows "\<exists>j. ri_all_positions Q = {j} \<and> ri_nin_view B T Q j L"
proof -
  from ri_sc_route_exists[OF sc] obtain c M where rr: "ri_sc_route G T P Q c M" by (elim exE)
  from ri_all_sc_route_lift[OF rr] obtain N where all_at: "ri_all_sc_route G T P Q c N" by (elim exE)
  have bij: "ri_route_bij (ri_all_positions P) (ri_all_positions Q) N" by (rule ri_all_sc_route_bij, fact all_at)
  have im: "i \<in> ri_all_positions P" unfolding one by simp
  have pair: "(i,ri_route_at N i) \<in> N" by (rule ri_route_at_pair, fact bij, fact im)
  have v: "ri_nin_view B T Q (ri_route_at N i) L"
    by (rule ri_sc_nin_view[OF all_at pair ext, THEN iffD1], fact view)
  have img: "ri_route_at N ` ri_all_positions P = ri_all_positions Q" by (rule ri_route_at_image, fact bij)
  have img0: "{ri_route_at N i} = ri_all_positions Q" using img unfolding one by simp
  have singleton: "ri_all_positions Q = {ri_route_at N i}" by (rule sym, fact img0)
  show ?thesis by (rule exI[where x="ri_route_at N i"], rule conjI, fact singleton, fact v)
qed

text \<open>Cancellation of bare name-input prefixes through arbitrary SC
intermediates, including arbitrary active parallel/restriction shells.\<close>
theorem ri_sc_nin_body_injective:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sc: "ri_sc G T (RIPNIn a n K P) (RIPNIn a n K Q)"
    and nf: "n \<notin> dom G" and ch: "G a = Some RINameKind"
    and pw: "ri_proc_wf (G(n := Some K)) T P"
  shows "ri_sc (G(n := Some K)) T P Q"
proof -
  have refl: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have he: "ri_nin_head_eq G T (RIPNIn a n K P) (RIPNIn a n K P)"
    by (rule ri_nin_head_eqI, fact ch, fact nf, rule ri_sc.SCRef, fact pw)
  have view: "ri_nin_view G T (RIPNIn a n K P) [] (RIPNIn a n K P)"
    by (simp add: ri_nin_view_root he)
  have one: "ri_all_positions (RIPNIn a n K P) = {[]}" by simp
  from ri_nin_view_sc_singleton[OF sc refl view one] obtain j where v: "ri_nin_view G T (RIPNIn a n K Q) j (RIPNIn a n K P)" by blast
  have head: "ri_nin_head_eq G T (RIPNIn a n K Q) (RIPNIn a n K P)"
    using v by (simp add: ri_nin_view_root)
  show ?thesis by (rule ri_nin_head_eq_body, rule ri_nin_head_eq_sym, fact head, fact nf)
qed


section \<open>Name Head Residual\<close>

(* Source theory: RI_Name_Head_Residual (v1.1.0). Original body follows. *)

lemma ri_nin_view_body_wf:
  assumes view: "ri_nin_view B T P i (RIPNIn a n K A)" and nf: "n \<notin> dom B"
  shows "ri_proc_wf (B(n := Some K)) T A"
proof -
  from view obtain L where eq: "ri_nin_head_eq B T L (RIPNIn a n K A)"
    unfolding ri_nin_view_def by blast
  have head: "ri_nin_head_eq B T (RIPNIn a n K A) L" by (rule ri_nin_head_eq_sym, fact eq)
  from ri_nin_head_eq_align[OF head nf] obtain X where sc: "ri_sc (B(n := Some K)) T A X" by blast
  show ?thesis by (rule ri_sc_source, fact sc)
qed

text \<open>The fixed small environment B is retained across all active
restriction frames. Only the raw action binder is added to B. The
continuation is not assumed equal to the actual derivative: SC of the
actual derivative is proved by induction over every original LTS rule.\<close>
lemma ri_lts_single_nin_view_aux:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_lts k G T P l Q" and eq: "l = RIANIn a n K"
    and ext: "ri_ctx_extends B G" and one: "ri_all_positions P = {i}"
    and view: "ri_nin_view B T P i (RIPNIn a n K A)"
  shows "ri_sc (G(n := Some K)) T Q A"
  using edge eq ext one view
proof (induction arbitrary: a n K i rule: ri_lts.induct)
  case (LNIn G0 a0 n0 T0 K0 P0 k0)
  have aa: "a0 = a" and nn: "n0 = n" and kk: "K0 = K" using LNIn.prems(1) by simp_all
  have head: "ri_nin_head_eq B T0 (RIPNIn a n K P0) (RIPNIn a n K A)"
    using LNIn.prems(4) unfolding aa nn kk by (simp add: ri_nin_view_root)
  have nf: "n \<notin> dom G0" by (fact LNIn.hyps(2)[unfolded nn])
  have nb: "n \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact LNIn.prems(2), fact nf)
  have small: "ri_sc (B(n := Some K)) T0 P0 A" by (rule ri_nin_head_eq_body, fact head, fact nb)
  note fin = ri_proc_wf_finite[OF ri_lts_ok_target[OF LNIn.hyps(3)], unfolded ri_action_nctx.simps ri_action_vctx.simps nn kk]
  show ?case by (rule ri_sc_weaken, fact small, fact fin[THEN conjunct1], fact fin[THEN conjunct2],
      rule ri_ctx_extends_update_same, fact LNIn.prems(2), simp add: ri_ctx_extends_def)
next
  case LVIn show ?case using LVIn.prems(1) by simp
next
  case LVOut show ?case using LVOut.prems(1) by simp
next
  case LNOut show ?case using LNOut.prems(1) by simp
next
  case (LPar k0 G0 T0 P0 l0 P1 R0)
  have req: "RITagNIn \<in> ri_active_tags P0"
    using ri_lts_required_tags[OF LPar.hyps(1), unfolded LPar.prems(1)] by simp
  from req obtain j where jm: "j \<in> ri_prefix_positions RITagNIn P0" unfolding ri_active_tags_def by blast
  have ja: "j \<in> ri_all_positions P0" unfolding ri_all_positions_member by (rule exI[where x=RITagNIn], fact jm)
  have left_at: "RIBLeft # j \<in> ri_all_positions (RIPPar P0 R0)"
    using ja unfolding ri_all_positions_par ri_path_prefix_def by auto
  have ix: "i = RIBLeft # j" using left_at LPar.prems(3) by simp
  have one: "ri_all_positions P0 = {j}" and emp: "ri_all_positions R0 = {}"
    using LPar.prems(3) ja unfolding ix ri_all_positions_par ri_path_prefix_def by auto+
  have child_view: "ri_nin_view B T0 P0 j (RIPNIn a n K A)" by (fact LPar.prems(4)[unfolded ix ri_nin_view_left])
  have child: "ri_sc (G0(n := Some K)) T0 P1 A"
    by (rule LPar.IH, fact LPar.prems(1), fact LPar.prems(2), fact one, fact child_view)
  have pass: "ri_sc G0 T0 R0 RIPZero" by (rule ri_all_positions_empty_sc, fact LPar.hyps(2), fact emp)
  have nf: "n \<notin> dom G0" using ri_lts_ok_label[OF LPar.hyps(5), unfolded LPar.prems(1) ri_action_wf.simps] by (rule conjunct2)
  note fin = ri_sc_finite[OF child]
  have pass_big: "ri_sc (G0(n := Some K)) T0 R0 RIPZero"
    by (rule ri_sc_weaken, fact pass, fact fin[THEN conjunct1], fact fin[THEN conjunct2],
        rule ri_ctx_fresh_extend, fact nf, simp add: ri_ctx_extends_def)
  show ?case by (rule ri_sc.SCTrans, rule ri_sc.SCPar, fact child, fact pass_big,
      rule ri_sc_par_unit, rule ri_sc_target, fact child)
next
  case (LRes G0 T0 r0 k0 L0 P0 l0 P1)
  have pos: "i \<in> ri_all_positions (RIPNew r0 L0 P0)" by (rule ri_nin_view_position, fact LRes.prems(4))
  from pos obtain j where ix: "i = RIBBody # j" and jm: "j \<in> ri_all_positions P0"
    unfolding ri_all_positions_new ri_path_prefix_def by auto
  have one: "ri_all_positions P0 = {j}" using LRes.prems(3) jm unfolding ix ri_all_positions_new ri_path_prefix_def by auto
  have rb: "r0 \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact LRes.prems(2), fact LRes.hyps(3))
  have child_view: "ri_nin_view B T0 P0 j (RIPNIn a n K A)"
    by (fact LRes.prems(4)[unfolded ix ri_nin_view_new[OF rb]])
  have eg: "ri_ctx_extends B (G0(r0 := Some L0))"
    using LRes.prems(2) LRes.hyps(3) unfolding ri_ctx_extends_def dom_def by (auto simp: fun_upd_apply)
  have child: "ri_sc ((G0(r0 := Some L0))(n := Some K)) T0 P1 A"
    by (rule LRes.IH, fact LRes.prems(1), fact eg, fact one, fact child_view)
  have rn: "r0 \<noteq> n" using LRes.hyps(5)[unfolded LRes.prems(1) ri_action_names.simps] by simp
  have env: "(G0(r0 := Some L0))(n := Some K) = (G0(n := Some K))(r0 := Some L0)"
    by (rule ri_sc_update_comm, fact rn)
  have rf: "r0 \<notin> dom (G0(n := Some K))" using rn LRes.hyps(3) unfolding ri_scope_dom_update by simp
  have nf: "n \<notin> dom G0" using ri_lts_ok_label[OF LRes.hyps(6), unfolded LRes.prems(1) ri_action_wf.simps] by (rule conjunct2)
  have nb: "n \<notin> dom B" by (rule ri_ctx_extends_absent_small, fact LRes.prems(2), fact nf)
  have aw: "ri_proc_wf (B(n := Some K)) T0 A" by (rule ri_nin_view_body_wf, fact child_view, fact nb)
  have fg: "finite (dom (G0(n := Some K)))" by (rule ri_ctx_update_finite, fact LRes.hyps(1))
  have big: "ri_proc_wf (G0(n := Some K)) T0 A"
    by (rule ri_proc_wf_weaken, fact aw, fact fg, fact LRes.hyps(2), rule ri_ctx_extends_update_same, fact LRes.prems(2), simp add: ri_ctx_extends_def)
  have close: "ri_sc (G0(n := Some K)) T0 (RIPNew r0 L0 P1) (RIPNew r0 L0 A)"
    by (rule ri_sc.SCNew, fact fg, fact LRes.hyps(2), fact rf, fact child[unfolded env])
  show ?case by (rule ri_sc.SCTrans, fact close, rule ri_sc_vacuous_new, fact big, fact rf)
next
  case LOpen show ?case using LOpen.prems(1) by simp
next
  case (LCong G0 T0 P0 P1 k0 l0 P2 Q0)
  from ri_nin_view_sc_singleton[OF LCong.hyps(1) LCong.prems(2) LCong.prems(4) LCong.prems(3)] obtain j where
    one: "ri_all_positions P1 = {j}" and view: "ri_nin_view B T0 P1 j (RIPNIn a n K A)" by (elim exE conjE)
  have child: "ri_sc (G0(n := Some K)) T0 P2 A"
    by (rule LCong.IH, fact LCong.prems(1), fact LCong.prems(2), fact one, fact view)
  note post = LCong.hyps(3)[unfolded LCong.prems(1) ri_action_nctx.simps ri_action_vctx.simps]
  show ?case by (rule ri_sc.SCTrans, rule ri_sc.SCSym, fact post, fact child)
next
  case LTau show ?case using LTau.prems(1) by simp
next
  case LVFill show ?case using LVFill.prems(1) by simp
qed

text \<open>Exact inversion of an actual isolated name-input edge. The
reference binder is refreshed to the actual raw action binder, and the
actual derivative is congruent to that exact continuation.\<close>
theorem ri_isolated_nin_residual_same:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_lts k G T (RIPNIn a n K P) (RIANIn a n K) Q"
    and pw: "ri_proc_wf (G(n := Some K)) T P"
  shows "ri_sc (G(n := Some K)) T Q P"
proof -
  note label = ri_lts_label[OF edge, unfolded ri_action_wf.simps]
  have rel: "ri_nin_head_eq G T (RIPNIn a n K P) (RIPNIn a n K P)"
    by (rule ri_nin_head_eqI, fact label[THEN conjunct1], fact label[THEN conjunct2], rule ri_sc.SCRef, fact pw)
  have view: "ri_nin_view G T (RIPNIn a n K P) [] (RIPNIn a n K P)" by (simp add: ri_nin_view_root rel)
  have ext: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have one: "ri_all_positions (RIPNIn a n K P) = {[]}" by simp
  show ?thesis by (rule ri_lts_single_nin_view_aux, fact edge, rule refl, fact ext, fact one, fact view)
qed

theorem ri_isolated_nin_residual:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_lts k G T (RIPNIn a b K P) (RIANIn a n K) Q"
    and bf: "b \<notin> dom G" and pw: "ri_proc_wf (G(b := Some K)) T P"
  shows "ri_sc (G(n := Some K)) T Q ((atom b \<rightleftharpoons> atom n) \<bullet> P)"
proof -
  note label = ri_lts_label[OF edge, unfolded ri_action_wf.simps]
  have nf: "n \<notin> dom G" by (fact label[THEN conjunct2])
  let ?p = "(atom b \<rightleftharpoons> atom n)"
  have alpha: "RIPNIn a b K P = RIPNIn a n K (?p \<bullet> P)" by (rule ri_nin_typed_alpha, fact pw, fact nf)
  note fin = ri_proc_wf_finite[OF ri_lts_source[OF edge]]
  note fixed_at = ri_name_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] bf nf]
  have pn: "?p \<bullet> b = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have body: "ri_proc_wf (G(n := Some K)) T (?p \<bullet> P)"
    by (fact ri_proc_wf_perm_forward[where p="?p", OF pw, unfolded ri_ctx_update_perm fixed_at pn])
  show ?thesis by (rule ri_isolated_nin_residual_same, fact edge[unfolded alpha], fact body)
qed


section \<open>Name Receive Exact\<close>

(* Source theory: RI_Name_Receive_Exact (v1.1.0). Original body follows. *)

lemma ri_nin_port_position:
  assumes h: "ri_nin_port P i K a"
  shows "i \<in> ri_all_positions P"
  using h
proof (induction rule: ri_nin_port.induct)
  case RPIn show ?case by simp
next
  case RPLeft
  show ?case unfolding ri_all_positions_par ri_path_prefix_def append_Cons append_Nil
    by (rule UnI1, rule imageI, fact RPLeft.IH)
next
  case RPRight
  show ?case unfolding ri_all_positions_par ri_path_prefix_def append_Cons append_Nil
    by (rule UnI2, rule imageI, fact RPRight.IH)
next
  case RPNew
  show ?case unfolding ri_all_positions_new ri_path_prefix_def append_Cons append_Nil
    by (rule imageI, fact RPNew.IH)
qed

lemma ri_lts_nin_port_aux:
  assumes edge: "ri_lts k G T P l Q" and eq: "l = RIANIn a n K"
  shows "\<exists>i. ri_nin_port P i K a"
  using edge eq
proof (induction arbitrary: a n K rule: ri_lts.induct)
  case LNIn show ?case using LNIn.prems by simp
next
  case LVIn show ?case using LVIn.prems by simp
next
  case LVOut show ?case using LVOut.prems by simp
next
  case LNOut show ?case using LNOut.prems by simp
next
  case LPar
  from LPar.IH[OF LPar.prems] show ?case by (elim exE) (rule exI, rule ri_nin_port.RPLeft, assumption)
next
  case (LRes G0 T0 r0 k0 L0 P0 l0 P1)
  have ne: "a \<noteq> r0" using LRes.hyps(5)[unfolded LRes.prems ri_action_names.simps] by auto
  from LRes.IH[OF LRes.prems] obtain i where port: "ri_nin_port P0 i K a" by (elim exE)
  show ?case by (rule exI[where x="RIBBody # i"], rule ri_nin_port.RPNew, fact port, fact ne)
next
  case LOpen show ?case using LOpen.prems by simp
next
  case (LCong G0 T0 P0 P1 k0 l0 P2 Q0)
  from LCong.IH[OF LCong.prems] obtain j where port: "ri_nin_port P1 j K a" by (elim exE)
  from ri_sc_route_exists[OF LCong.hyps(1)] obtain c M where rr: "ri_sc_route G0 T0 P0 P1 c M" by (elim exE)
  from ri_all_sc_route_lift[OF rr] obtain N where all_at: "ri_all_sc_route G0 T0 P0 P1 c N" by (elim exE)
  note parts = ri_route_bij_parts[OF ri_all_sc_route_bij[OF all_at]]
  have jm: "j \<in> ri_all_positions P1" by (rule ri_nin_port_position, fact port)
  have ran: "j \<in> Range N" by (fact jm[folded parts(2)])
  from ran obtain i where pair: "(i,j) \<in> N" by (elim RangeE)
  have left_at: "ri_nin_port P0 i K a" by (rule ri_sc_nin_port[OF all_at pair, THEN iffD2], fact port)
  show ?case by (rule exI[where x=i], fact left_at)
next
  case LTau show ?case using LTau.prems by simp
next
  case LVFill show ?case using LVFill.prems by simp
qed

theorem ri_isolated_nin_label_exact:
  assumes edge: "ri_lts k G T (RIPNIn a b K P) (RIANIn u n D) Q"
  shows "u = a \<and> D = K"
proof -
  from ri_lts_nin_port_aux[OF edge refl] obtain i where port: "ri_nin_port (RIPNIn a b K P) i D u" by (elim exE)
  show ?thesis using port by simp
qed

text \<open>The actual graph is transported to the actual action binder.
Its result is unchanged, because both binders are outside the receiver's
outer context. This compares two noninjective graphs, not a permutation
approximation of name substitution.\<close>
lemma ri_name_receive_refresh_exact:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes graph: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X P A"
    and bf: "b \<notin> dom G" and nf: "n \<notin> dom G" and dec: "G m = Some K"
  shows "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X
    ((atom b \<rightleftharpoons> atom n) \<bullet> P) A"
proof -
  let ?p = "(atom b \<rightleftharpoons> atom n)"
  have aw: "ri_proc_wf G T A" by (rule ri_proc_subst_target, fact graph)
  note fin = ri_proc_wf_finite[OF aw]
  note outer = ri_name_swap_outer[OF fin[THEN conjunct1] fin[THEN conjunct2] bf nf]
  have pn: "?p \<bullet> b = n" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have mem: "m \<in> dom G" by (rule domI, fact dec)
  have mb: "m \<noteq> b" and mn: "m \<noteq> n" using mem bf nf by auto+
  have pm: "?p \<bullet> m = m" by (rule ri_public_name_swap_fixed, fact mb, fact mn)
  have pa: "?p \<bullet> A = A" by (rule ri_name_swap_proc_fixed, fact aw, fact bf, fact nf)
  have moved: "ri_proc_subst ((?p \<bullet> G)(?p \<bullet> b := Some K)) (?p \<bullet> T)
    (?p \<bullet> G) (?p \<bullet> T) (id(?p \<bullet> b := ?p \<bullet> m)) RI_X (?p \<bullet> P) (?p \<bullet> A)"
    by (rule ri_name_receive_perm, fact graph)
  show ?thesis by (fact moved[unfolded outer pn pm pa])
qed

theorem ri_isolated_nin_receive_exact:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes edge: "ri_lts k G T (RIPNIn a b K P) (RIANIn a n K) X"
    and bf: "b \<notin> dom G" and dec: "G m = Some K"
    and intended: "ri_proc_subst (G(b := Some K)) T G T (id(b := m)) RI_X P A"
    and actual: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X X Y"
  shows "ri_sc G T Y A"
proof -
  have pw: "ri_proc_wf (G(b := Some K)) T P" by (rule ri_proc_subst_source, fact intended)
  have nf: "n \<notin> dom G" by (fact ri_lts_label[OF edge, unfolded ri_action_wf.simps, THEN conjunct2])
  have aligned: "ri_proc_subst (G(n := Some K)) T G T (id(n := m)) RI_X
      ((atom b \<rightleftharpoons> atom n) \<bullet> P) A"
    by (rule ri_name_receive_refresh_exact, fact intended, fact bf, fact nf, fact dec)
  have sc: "ri_sc (G(n := Some K)) T X ((atom b \<rightleftharpoons> atom n) \<bullet> P)"
    by (rule ri_isolated_nin_residual, fact edge, fact bf, fact pw)
  show ?thesis by (rule ri_sc_subst, fact sc, fact actual, fact aligned)
qed

end
