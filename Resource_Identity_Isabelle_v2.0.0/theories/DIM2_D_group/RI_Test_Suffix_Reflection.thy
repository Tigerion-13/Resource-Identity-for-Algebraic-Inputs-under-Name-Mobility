theory RI_Test_Suffix_Reflection
  imports RI_One_Shot_Test_Exposure
begin

section \<open>Surface Replacement\<close>

(* Source theory: RI_Surface_Replacement (v1.1.0). Original body follows. *)

text \<open>For a typed exact active context, replacement preserves the very
  same multiset of sibling heads. This is stronger than splitting two
  unrelated surfaces. The inherited observation remains unchanged.\<close>
lemma ri_test_surface_unique:
  assumes f: "ri_test_surface A P M" and g: "ri_test_surface A P N"
  shows "M = N"
  using f g
proof (induction arbitrary: N rule: ri_test_surface.induct)
  case FZero
  show ?case by (rule sym, rule ri_test_surface_zero_iff[THEN iffD1], rule FZero.prems)
next
  case (FPar A P M Q L)
  from FPar.prems[unfolded ri_test_surface_par_iff] obtain X Y where
    x: "ri_test_surface A P X" and y: "ri_test_surface A Q Y" and n: "N = X+Y"
    by (elim exE conjE)
  have mx: "M = X" by (rule FPar.IH(1)[OF x])
  have ly: "L = Y" by (rule FPar.IH(2)[OF y])
  show ?case by (simp only: mx ly n)
next
  case (FNew a A P M K)
  have q: "ri_test_surface A P N" by (rule ri_test_surface_new_at[OF FNew.prems FNew.hyps(1)])
  show ?case by (rule FNew.IH[OF q])
next
  case FRep
  show ?case by (rule sym, rule ri_test_surface_rep_iff[THEN iffD1], rule FRep.prems)
next
  case FNIn
  show ?case by (rule sym, rule ri_test_surface_nin_iff[THEN iffD1], rule FNIn.prems)
next
  case FNOut
  show ?case by (rule sym, rule ri_test_surface_nout_iff[THEN iffD1], rule FNOut.prems)
next
  case FVIn
  show ?case by (rule sym, rule ri_test_surface_vin_iff[THEN iffD1], rule FVIn.prems)
next
  case FVOut
  show ?case by (rule sym, rule ri_test_surface_vout_iff[THEN iffD1], rule FVOut.prems)
next
  case FNG
  show ?case by (rule sym, rule ri_test_surface_ng_iff[THEN iffD1], rule FNG.prems)
next
  case FVG
  show ?case by (rule sym, rule ri_test_surface_vg_iff[THEN iffD1], rule FVG.prems)
qed

lemma ri_test_surface_plug_replace:
  assumes c: "ri_act_wf G T C H U" and sub: "A \<subseteq> dom G"
    and whole: "ri_test_surface A (ri_act_plug C P) M"
    and p: "ri_test_surface A P N" and q: "ri_test_surface A Q L"
  shows "\<exists>B. M = N+B \<and> ri_test_surface A (ri_act_plug C Q) (L+B)"
  using c sub whole
proof (induction arbitrary: M rule: ri_act_wf.induct)
  case AHole
  have pm: "ri_test_surface A P M" using AHole.prems(2) by (simp only: ri_act_plug.simps)
  have eq: "M = N" by (rule ri_test_surface_unique[OF pm p])
  have e: "M = N+{#}" using eq by simp
  have out: "ri_test_surface A (ri_act_plug [] Q) (L+{#})"
    using q by simp
  show ?case by (rule exI[where x="{#}"], rule conjI, rule e, rule out)
next
  case (ALeft G T C H U R)
  have f: "ri_test_surface A (RIPPar (ri_act_plug C P) R) M"
    using ALeft.prems(2) by (simp only: ri_act_plug.simps)
  from f[unfolded ri_test_surface_par_iff] obtain X Y where
    x: "ri_test_surface A (ri_act_plug C P) X" and y: "ri_test_surface A R Y" and eq: "M = X+Y"
    by (elim exE conjE)
  from ALeft.IH[OF ALeft.prems(1) x] obtain B where
    b: "X = N+B" and t: "ri_test_surface A (ri_act_plug C Q) (L+B)" by (elim exE conjE)
  have m: "M = N+(B+Y)" using eq by (simp only: b add.assoc)
  have out: "ri_test_surface A (RIPPar (ri_act_plug C Q) R) ((L+B)+Y)"
    by (rule ri_test_surface.FPar[OF t y])
  have out': "ri_test_surface A (ri_act_plug (RIAParL R # C) Q) (L+(B+Y))"
    by (simp only: ri_act_plug.simps add.assoc[symmetric], fact out)
  show ?case by (rule exI[where x="B+Y"], rule conjI, rule m, rule out')
next
  case (ARight G T R C H U)
  have f: "ri_test_surface A (RIPPar R (ri_act_plug C P)) M"
    using ARight.prems(2) by (simp only: ri_act_plug.simps)
  from f[unfolded ri_test_surface_par_iff] obtain Y X where
    x: "ri_test_surface A (ri_act_plug C P) X" and y: "ri_test_surface A R Y" and eq: "M = Y+X"
    by (elim exE conjE)
  from ARight.IH[OF ARight.prems(1) x] obtain B where
    b: "X = N+B" and t: "ri_test_surface A (ri_act_plug C Q) (L+B)" by (elim exE conjE)
  have m: "M = N+(B+Y)" using eq unfolding b by (simp only: add.assoc add.commute add.left_commute)
  have out: "ri_test_surface A (RIPPar R (ri_act_plug C Q)) (Y+(L+B))"
    by (rule ri_test_surface.FPar[OF y t])
  have out': "ri_test_surface A (ri_act_plug (RIAParR R # C) Q) (L+(B+Y))"
    using out by (simp only: ri_act_plug.simps add.assoc add.commute add.left_commute)
  show ?case by (rule exI[where x="B+Y"], rule conjI, rule m, rule out')
next
  case (ANew G T a K C H U)
  have a: "a \<notin> A" using ANew.prems(1) ANew.hyps(3) by auto
  have sub': "A \<subseteq> dom (G(a := Some K))" using ANew.prems(1) unfolding ri_scope_dom_update by auto
  have f: "ri_test_surface A (ri_act_plug C P) M"
    using ANew.prems(2) by (simp only: ri_act_plug.simps ri_test_surface_new_iff[OF a])
  from ANew.IH[OF sub' f] obtain B where b: "M = N+B"
    and t: "ri_test_surface A (ri_act_plug C Q) (L+B)" by (elim exE conjE)
  have out: "ri_test_surface A (ri_act_plug (RIANew a K # C) Q) (L+B)"
    unfolding ri_act_plug.simps by (rule ri_test_surface.FNew[OF a t])
  show ?case by (rule exI[where x=B], rule conjI, rule b, rule out)
qed


section \<open>Live Guard\<close>

(* Source theory: RI_Live_Guard (v1.1.0). Original body follows. *)

text \<open>Zero-valuation truth is a necessary condition for VGTrue.
  We observe existence of a currently active value guard with this truth,
  not the truth of guards below input or other prefix boundaries.\<close>
lemma ri_guard_zero_perm:
  "ri_vtruth (\<lambda>_. 0) (p \<bullet> c) = ri_vtruth (\<lambda>_. 0) c"
proof -
  have eq: "ri_vtruth (\<lambda>_. 0) (ri_vcond_subst (\<lambda>x. RI_X (p \<bullet> x)) c) = ri_vtruth (\<lambda>_. 0) c"
    by (simp only: ri_vtruth_subst ri_eval.simps)
  show ?thesis by (fact eq[unfolded ri_vcond_subst_perm])
qed

lemma ri_guard_zero_sc:
  assumes fin: "finite (dom T)" and eq: "ri_vcond_eq T c d"
  shows "ri_vtruth (\<lambda>_. 0) c = ri_vtruth (\<lambda>_. 0) d"
proof -
  let ?t = "\<lambda>x::ri_vvar. RI_C (0::real)"
  note all = eq[unfolded ri_vcond_eq_def, THEN conjunct2, THEN conjunct2]
  note point = all[THEN spec[where x="?t"]]
  have typed: "ri_typed_vsubst T Map.empty ?t" by (rule ri_literal_closing[OF fin])
  have same: "ri_vsat ?t c = ri_vsat ?t d" by (rule mp[OF point typed])
  show ?thesis by (fact same[unfolded ri_literal_sat])
qed

lemma ri_guard_true_zero:
  assumes fin: "finite (dom T)" and tr: "ri_vverdict T c = RITrue"
  shows "ri_vtruth (\<lambda>_. 0) c"
proof -
  let ?t = "\<lambda>x::ri_vvar. RI_C (0::real)"
  note all = tr[THEN ri_vverdict_true_iff[THEN iffD1]]
  note point = all[THEN spec[where x="?t"]]
  have typed: "ri_typed_vsubst T Map.empty ?t" by (rule ri_literal_closing[OF fin])
  have sat: "ri_vsat ?t c" by (rule mp[OF point typed])
  show ?thesis by (fact sat[unfolded ri_literal_sat])
qed

inductive ri_live_guard :: "'d::fs ri_proc \<Rightarrow> bool" where
  Here: "ri_vtruth (\<lambda>_. 0) c \<Longrightarrow> ri_live_guard (RIPVGuard c P)"
| Left: "ri_live_guard P \<Longrightarrow> ri_live_guard (RIPPar P Q)"
| Right: "ri_live_guard Q \<Longrightarrow> ri_live_guard (RIPPar P Q)"
| New: "ri_live_guard P \<Longrightarrow> ri_live_guard (RIPNew a K P)"

lemma ri_live_guard_perm:
  assumes h: "ri_live_guard P"
  shows "ri_live_guard (p \<bullet> P)"
  using h
proof (induction rule: ri_live_guard.induct)
  case Here
  show ?case unfolding ri_proc.perm_simps by (rule ri_live_guard.Here, simp only: ri_guard_zero_perm, rule Here.hyps)
next
  case Left
  show ?case unfolding ri_proc.perm_simps by (rule ri_live_guard.Left, rule Left.IH)
next
  case Right
  show ?case unfolding ri_proc.perm_simps by (rule ri_live_guard.Right, rule Right.IH)
next
  case New
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_live_guard.New, rule New.IH)
qed

lemma ri_live_guard_new_raw:
  assumes h: "ri_live_guard S"
  shows "(\<exists>a K P. S = RIPNew a K P) \<longrightarrow>
    (\<exists>b L Q. S = RIPNew b L Q \<and> ri_live_guard Q)"
  using h
proof (induction rule: ri_live_guard.induct)
  case Here
  show ?case by simp
next
  case Left
  show ?case by simp
next
  case Right
  show ?case by simp
next
  case (New P a K)
  show ?case by (rule impI, rule exI[where x=a], rule exI[where x=K],
      rule exI[where x=P], rule conjI, rule refl, rule New.hyps)
qed

lemma ri_live_guard_new_iff:
  "ri_live_guard (RIPNew a K P) \<longleftrightarrow> ri_live_guard P"
proof (rule iffI)
  assume h: "ri_live_guard (RIPNew a K P)"
  have shape: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q"
    by (rule exI[where x=a], rule exI[where x=K], rule exI[where x=P], rule refl)
  have w: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q \<and> ri_live_guard Q"
    by (rule mp, rule ri_live_guard_new_raw, rule h, rule shape)
  from w obtain b L Q where eq: "RIPNew a K P = RIPNew b L Q" and q: "ri_live_guard Q"
    by (elim exE conjE)
  show "ri_live_guard P"
  proof (cases "a = b")
    case True
    have body: "P = Q" using eq True by (simp add: ri_proc.eq_iff Abs1_eq)
    show ?thesis unfolding body by (fact q)
  next
    case False
    have fr: "atom a \<sharp> RIPNew a K P" by (simp add: fresh_def ri_proc_supp_new)
    have fr': "atom a \<sharp> RIPNew b L Q" by (fact fr[unfolded eq])
    have fq: "atom a \<sharp> Q" using fr' False by (auto simp: fresh_def ri_proc_supp_new)
    let ?p = "(atom b \<rightleftharpoons> atom a)"
    have alpha: "RIPNew b L Q = RIPNew a L (?p \<bullet> Q)" by (rule ri_proc_new_alpha, rule fq)
    have same: "RIPNew a K P = RIPNew a L (?p \<bullet> Q)" by (rule trans[OF eq alpha])
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have moved: "ri_live_guard (?p \<bullet> Q)" by (rule ri_live_guard_perm, rule q)
    show ?thesis by (fact moved[unfolded body])
  qed
next
  assume h: "ri_live_guard P"
  show "ri_live_guard (RIPNew a K P)" by (rule ri_live_guard.New[OF h])
qed

lemma ri_live_guard_par_iff:
  "ri_live_guard (RIPPar P Q) \<longleftrightarrow> ri_live_guard P \<or> ri_live_guard Q"
proof (rule iffI)
  assume h: "ri_live_guard (RIPPar P Q)"
  show "ri_live_guard P \<or> ri_live_guard Q" using h by (cases rule: ri_live_guard.cases) auto
next
  assume h: "ri_live_guard P \<or> ri_live_guard Q"
  from h show "ri_live_guard (RIPPar P Q)" by (elim disjE) (auto intro: ri_live_guard.Left ri_live_guard.Right)
qed

lemma ri_live_guard_vg_iff:
  "ri_live_guard (RIPVGuard c P) \<longleftrightarrow> ri_vtruth (\<lambda>_. 0) c"
proof (rule iffI)
  assume h: "ri_live_guard (RIPVGuard c P)"
  show "ri_vtruth (\<lambda>_. 0) c" using h by (cases rule: ri_live_guard.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "ri_vtruth (\<lambda>_. 0) c"
  show "ri_live_guard (RIPVGuard c P)" by (rule ri_live_guard.Here[OF h])
qed

lemma ri_live_guard_zero_no:
  "\<not> ri_live_guard (RIPZero)"
proof (rule notI)
  assume h: "ri_live_guard (RIPZero)"
  show False using h by (cases rule: ri_live_guard.cases)
qed

lemma ri_live_guard_rep_no:
  "\<not> ri_live_guard (RIPRep P)"
proof (rule notI)
  assume h: "ri_live_guard (RIPRep P)"
  show False using h by (cases rule: ri_live_guard.cases)
qed

lemma ri_live_guard_nin_no:
  "\<not> ri_live_guard (RIPNIn a n K P)"
proof (rule notI)
  assume h: "ri_live_guard (RIPNIn a n K P)"
  show False using h by (cases rule: ri_live_guard.cases)
qed

lemma ri_live_guard_nout_no:
  "\<not> ri_live_guard (RIPNOut a n)"
proof (rule notI)
  assume h: "ri_live_guard (RIPNOut a n)"
  show False using h by (cases rule: ri_live_guard.cases)
qed

lemma ri_live_guard_vin_no:
  "\<not> ri_live_guard (RIPVIn e x P)"
proof (rule notI)
  assume h: "ri_live_guard (RIPVIn e x P)"
  show False using h by (cases rule: ri_live_guard.cases)
qed

lemma ri_live_guard_vout_no:
  "\<not> ri_live_guard (RIPVOut a v)"
proof (rule notI)
  assume h: "ri_live_guard (RIPVOut a v)"
  show False using h by (cases rule: ri_live_guard.cases)
qed

lemma ri_live_guard_ng_no:
  "\<not> ri_live_guard (RIPNGuard c P)"
proof (rule notI)
  assume h: "ri_live_guard (RIPNGuard c P)"
  show False using h by (cases rule: ri_live_guard.cases)
qed

lemmas ri_live_guard_simps = ri_live_guard_new_iff ri_live_guard_par_iff
  ri_live_guard_vg_iff ri_live_guard_zero_no ri_live_guard_rep_no
  ri_live_guard_nin_no ri_live_guard_nout_no ri_live_guard_vin_no
  ri_live_guard_vout_no ri_live_guard_ng_no

lemma ri_live_guard_sc_iff:
  assumes sc: "ri_sc G T P Q"
  shows "ri_live_guard P \<longleftrightarrow> ri_live_guard Q"
  using sc
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule refl)
next
  case SCSym
  show ?case by (rule sym, rule SCSym.IH)
next
  case SCTrans
  show ?case by (rule trans, rule SCTrans.IH(1), rule SCTrans.IH(2))
next
  case SCParUnit
  show ?case by (simp add: ri_live_guard_simps)
next
  case SCParComm
  show ?case by (auto simp: ri_live_guard_par_iff)
next
  case SCParAssoc
  show ?case by (auto simp: ri_live_guard_par_iff)
next
  case SCNewUnit
  show ?case by (simp only: ri_live_guard_new_iff)
next
  case SCNewComm
  show ?case by (simp only: ri_live_guard_new_iff)
next
  case SCExtr
  show ?case by (simp only: ri_live_guard_new_iff ri_live_guard_par_iff)
next
  case SCAlgOut
  show ?case by (simp add: ri_live_guard_vout_no)
next
  case SCAlgNGuard
  show ?case by (simp add: ri_live_guard_ng_no)
next
  case (SCAlgVGuard T c d G P)
  have fin: "finite (dom T)" by (rule ri_proc_wf_finite[OF SCAlgVGuard.hyps(2), THEN conjunct2])
  have eq: "ri_vtruth (\<lambda>_. 0) c = ri_vtruth (\<lambda>_. 0) d"
    by (rule ri_guard_zero_sc[OF fin SCAlgVGuard.hyps(1)])
  show ?case by (simp only: ri_live_guard_vg_iff eq)
next
  case SCPar
  show ?case by (simp only: ri_live_guard_par_iff SCPar.IH)
next
  case SCRep
  show ?case by (simp add: ri_live_guard_rep_no)
next
  case SCNew
  show ?case by (simp only: ri_live_guard_new_iff SCNew.IH)
next
  case SCNIn
  show ?case by (simp add: ri_live_guard_nin_no)
next
  case SCVIn
  show ?case by (simp add: ri_live_guard_vin_no)
next
  case SCNGuard
  show ?case by (simp add: ri_live_guard_ng_no)
next
  case SCVGuard
  show ?case by (simp only: ri_live_guard_vg_iff)
qed

lemma ri_live_guard_plug_iff:
  "ri_live_guard (ri_act_plug C P) \<longleftrightarrow>
    ri_live_guard (ri_act_plug C RIPZero) \<or> ri_live_guard P"
proof (induction C)
  case Nil
  show ?case by (simp add: ri_act_plug.simps ri_live_guard_zero_no)
next
  case (Cons a C)
  have p: "ri_live_guard (ri_act_plug C P) =
      (ri_live_guard (ri_act_plug C RIPZero) \<or> ri_live_guard P)" by (fact Cons.IH)
  show ?case by (cases a) (auto simp: ri_act_plug.simps ri_live_guard_new_iff ri_live_guard_par_iff p)
qed

lemma ri_live_guard_surface_member:
  assumes f: "ri_test_surface A P M" and h: "ri_live_guard P"
  shows "RITHVG \<in># M"
  using f h
proof (induction rule: ri_test_surface.induct)
  case FZero
  show ?case using FZero.prems ri_live_guard_zero_no by contradiction
next
  case FPar
  show ?case using FPar.prems FPar.IH by (auto simp: ri_live_guard_par_iff)
next
  case FNew
  show ?case by (rule FNew.IH, rule ri_live_guard_new_iff[THEN iffD1], rule FNew.prems)
next
  case FRep
  show ?case using FRep.prems ri_live_guard_rep_no by contradiction
next
  case FNIn
  show ?case using FNIn.prems ri_live_guard_nin_no by contradiction
next
  case FNOut
  show ?case using FNOut.prems ri_live_guard_nout_no by contradiction
next
  case FVIn
  show ?case using FVIn.prems ri_live_guard_vin_no by contradiction
next
  case FVOut
  show ?case using FVOut.prems ri_live_guard_vout_no by contradiction
next
  case FNG
  show ?case using FNG.prems ri_live_guard_ng_no by contradiction
next
  case FVG
  show ?case by simp
qed


section \<open>Inert Test Suffix\<close>

(* Source theory: RI_Inert_Test_Suffix (v1.1.0). Original body follows. *)

text \<open>Arbitrary suffixes of a failed test. Non-success value outputs
  and active value guards are the only allowed heads. No active guard
  may be true even at the zero valuation. VGFalse may delete such a
  guard, but no rule can reveal its continuation. The property is
  preserved by every actual original reduction, not a selected path.\<close>
definition ri_safe_head where
  "ri_safe_head s h \<longleftrightarrow>
    (\<exists>a v. h = RITHVOut a v \<and> a \<noteq> Some s)"

definition ri_inert_heads where
  "ri_inert_heads s M \<longleftrightarrow>
    (\<forall>h\<in>set_mset M. h = RITHVG \<or> ri_safe_head s h)"

lemma ri_inert_heads_add:
  "ri_inert_heads s (M+N) \<longleftrightarrow>
    ri_inert_heads s M \<and> ri_inert_heads s N"
  unfolding ri_inert_heads_def by auto

lemma ri_inert_heads_zero: "ri_inert_heads s {#}"
  unfolding ri_inert_heads_def by simp

lemma ri_inert_heads_guard: "ri_inert_heads s {#RITHVG#}"
  unfolding ri_inert_heads_def by simp

lemma ri_inert_heads_member:
  assumes h: "ri_inert_heads s M" and m: "a \<in># M"
  shows "a = RITHVG \<or> ri_safe_head s a"
proof -
  have mem: "a \<in> set_mset M" using m by simp
  show ?thesis by (rule bspec[OF h[unfolded ri_inert_heads_def] mem])
qed

lemma ri_inert_heads_rest:
  assumes h: "ri_inert_heads s M" and eq: "M = N+B"
  shows "ri_inert_heads s B"
  by (rule conjunct2, rule ri_inert_heads_add[THEN iffD1], rule h[unfolded eq])

lemma ri_inert_heads_primitive:
  assumes p: "ri_prim k G T L R" and f: "ri_test_surface A L N"
    and safe: "ri_inert_heads s N" and dead: "\<not> ri_live_guard L"
  shows "N = {#RITHVG#} \<and> R = RIPZero"
  using p f safe dead
proof (induction rule: ri_prim.induct)
  case NCom
  show ?case using NCom.prems(1,2)
    by (auto simp: ri_test_surface_par_iff ri_test_surface_nout_iff ri_test_surface_nin_iff ri_inert_heads_def ri_safe_head_def)
next
  case Spawn
  show ?case using Spawn.prems(1,2)
    by (auto simp: ri_test_surface_rep_iff ri_inert_heads_def ri_safe_head_def)
next
  case NGTrue
  show ?case using NGTrue.prems(1,2)
    by (auto simp: ri_test_surface_ng_iff ri_inert_heads_def ri_safe_head_def)
next
  case NGFalse
  show ?case using NGFalse.prems(1,2)
    by (auto simp: ri_test_surface_ng_iff ri_inert_heads_def ri_safe_head_def)
next
  case (VGTrue T c G P)
  have fin: "finite (dom T)" by (rule ri_proc_wf_finite[OF VGTrue.hyps(2), THEN conjunct2])
  have truth: "ri_vtruth (\<lambda>_. 0) c" by (rule ri_guard_true_zero[OF fin VGTrue.hyps(3)])
  have live: "ri_live_guard (RIPVGuard c P)" by (rule ri_live_guard.Here[OF truth])
  show ?case by (rule FalseE, rule notE, rule VGTrue.prems(3), rule live)
next
  case VGFalse
  have eq: "N = {#RITHVG#}" by (rule ri_test_surface_vg_iff[THEN iffD1], rule VGFalse.prems(1))
  show ?case by (rule conjI, rule eq, rule refl)
next
  case (VSync k e rs G T u D x P Q)
  let ?V = "mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho e r)) (ri_closed_eval (u r))) rs)"
  have nn: "N = ?V + {#RITHVIn#}"
    using VSync.prems(1)
    unfolding ri_test_surface_par_iff ri_test_provider_surface ri_test_surface_vin_iff
    by auto
  have mem: "RITHVIn \<in># N" unfolding nn by simp
  have bad: "RITHVIn = RITHVG \<or> ri_safe_head s RITHVIn"
    by (rule ri_inert_heads_member[OF VSync.prems(2) mem])
  show ?case using bad unfolding ri_safe_head_def by simp
qed

lemma ri_inert_surface_no_barb:
  assumes sub: "A \<subseteq> dom G" and s: "s \<in> A"
    and f: "ri_test_surface A P M" and safe: "ri_inert_heads s M"
  shows "\<not> ri_barb G T P s"
proof (rule notI)
  assume barb: "ri_barb G T P s"
  from barb obtain C H U L where pub: "s \<in> dom G" and ctx: "ri_act_wf G T C H U"
    and wf: "ri_proc_wf H U L" and out: "ri_output_on s L"
    and pre: "ri_sc G T P (ri_act_plug C L)"
    and names: "s \<in> ri_proc_names (ri_act_plug C L)" by (rule ri_barbE)
  have whole: "ri_test_surface A (ri_act_plug C L) M"
    by (rule ri_test_surface_sc_iff[OF pre sub, THEN iffD1], rule f)
  from ri_test_surface_plug_split[OF ctx sub whole] obtain N B where
    n: "ri_test_surface A L N" and eq: "M = N+B" by (elim exE conjE)
  have n_safe: "ri_inert_heads s N"
    by (rule conjunct1, rule ri_inert_heads_add[THEN iffD1], rule safe[unfolded eq])
  from out show False unfolding ri_output_on_def
  proof (elim disjE exE)
    fix m assume shape: "L = RIPNOut s m"
    have nn: "N = {#RITHNOut#}" by (rule ri_test_surface_nout_iff[THEN iffD1], rule n[unfolded shape])
    have bad: "ri_inert_heads s {#RITHNOut#}" by (fact n_safe[unfolded nn])
    show False using bad unfolding ri_inert_heads_def ri_safe_head_def by simp
  next
    fix v assume shape: "L = RIPVOut s v"
    have subj: "ri_test_subject A s = Some s" unfolding ri_test_subject_def by (simp only: s if_True)
    have nn0: "N = {#RITHVOut (ri_test_subject A s) (ri_closed_eval v)#}"
      using n unfolding shape ri_test_surface_vout_iff by assumption
    have nn: "N = {#RITHVOut (Some s) (ri_closed_eval v)#}"
      by (fact nn0[unfolded subj])
    have bad: "ri_inert_heads s {#RITHVOut (Some s) (ri_closed_eval v)#}" by (fact n_safe[unfolded nn])
    show False using bad unfolding ri_inert_heads_def ri_safe_head_def by simp
  qed
qed

definition ri_inert_test where
  "ri_inert_test A s P \<longleftrightarrow>
     (\<exists>M. ri_test_surface A P M \<and> ri_inert_heads s M) \<and> \<not> ri_live_guard P"

lemma ri_inert_test_red:
  assumes r: "ri_red k G T P Q" and sub: "A \<subseteq> dom G"
    and inert: "ri_inert_test A s P"
  shows "ri_inert_test A s Q"
proof -
  note data = inert[unfolded ri_inert_test_def]
  from data[THEN conjunct1] obtain M where f: "ri_test_surface A P M"
    and safe: "ri_inert_heads s M" by (elim exE conjE)
  have dead: "\<not> ri_live_guard P" by (fact data[THEN conjunct2])
  from r sub f obtain C H U L R N B where
    ctx: "ri_act_wf G T C H U" and prim: "ri_prim k H U L R"
    and pre: "ri_sc G T P (ri_act_plug C L)" and post: "ri_sc G T (ri_act_plug C R) Q"
    and n: "ri_test_surface A L N" and eq: "M = N+B" by (rule ri_test_surface_red_exposure)
  have whole: "ri_test_surface A (ri_act_plug C L) M"
    by (rule ri_test_surface_sc_iff[OF pre sub, THEN iffD1], rule f)
  have allowed: "ri_inert_heads s N"
    by (rule conjunct1, rule ri_inert_heads_add[THEN iffD1], rule safe[unfolded eq])
  have dead_pre: "\<not> ri_live_guard (ri_act_plug C L)"
  proof (rule notI)
    assume live: "ri_live_guard (ri_act_plug C L)"
    have orig: "ri_live_guard P" by (rule ri_live_guard_sc_iff[OF pre, THEN iffD2], rule live)
    show False by (rule notE[OF dead orig])
  qed
  have dead_hole: "\<not> ri_live_guard L"
  proof (rule notI)
    assume h: "ri_live_guard L"
    have live: "ri_live_guard (ri_act_plug C L)"
      by (rule ri_live_guard_plug_iff[where C=C and P=L, THEN iffD2], rule disjI2, rule h)
    show False by (rule notE[OF dead_pre live])
  qed
  have dead_ctx: "\<not> ri_live_guard (ri_act_plug C RIPZero)"
  proof (rule notI)
    assume h: "ri_live_guard (ri_act_plug C RIPZero)"
    have live: "ri_live_guard (ri_act_plug C L)"
      by (rule ri_live_guard_plug_iff[where C=C and P=L, THEN iffD2], rule disjI1, rule h)
    show False by (rule notE[OF dead_pre live])
  qed
  have result: "N = {#RITHVG#} \<and> R = RIPZero"
    by (rule ri_inert_heads_primitive[OF prim n allowed dead_hole])
  have zero: "R = RIPZero" by (fact result[THEN conjunct2])
  have rf: "ri_test_surface A R {#}" unfolding zero by (rule ri_test_surface.FZero)
  from ri_test_surface_plug_replace[OF ctx sub whole n rf] obtain B' where
    rest: "M = N+B'" and replaced: "ri_test_surface A (ri_act_plug C R) ({#}+B')" by (elim exE conjE)
  have safe_rest: "ri_inert_heads s B'" by (rule ri_inert_heads_rest[OF safe rest])
  have safe_target: "ri_inert_heads s ({#}+B')"
    by (rule ri_inert_heads_add[THEN iffD2], rule conjI, rule ri_inert_heads_zero, rule safe_rest)
  have f_target: "ri_test_surface A Q ({#}+B')"
    by (rule ri_test_surface_sc_iff[OF post sub, THEN iffD1], rule replaced)
  have dead_target: "\<not> ri_live_guard Q"
  proof (rule notI)
    assume live: "ri_live_guard Q"
    have orig: "ri_live_guard (ri_act_plug C R)"
      by (rule ri_live_guard_sc_iff[OF post, THEN iffD2], rule live)
    show False by (rule notE, rule dead_ctx, rule orig[unfolded zero])
  qed
  show ?thesis unfolding ri_inert_test_def
    by (rule conjI, rule exI[where x="{#}+B'"], rule conjI, rule f_target, rule safe_target, rule dead_target)
qed

lemma ri_inert_test_star:
  assumes path: "ri_red_star k G T P Q" and sub: "A \<subseteq> dom G"
    and inert: "ri_inert_test A s P"
  shows "ri_inert_test A s Q"
  using path
proof (induction rule: rtranclp_induct)
  case base
  show ?case by (fact inert)
next
  case (step Y Z)
  show ?case by (rule ri_inert_test_red[OF step.hyps(2) sub step.IH])
qed

lemma ri_inert_test_no_success:
  assumes sub: "A \<subseteq> dom G" and s: "s \<in> A" and inert: "ri_inert_test A s P"
  shows "\<not> ri_weak_barb k G T P s"
proof (rule notI)
  assume weak: "ri_weak_barb k G T P s"
  from weak[unfolded ri_weak_barb_def] obtain Q where path: "ri_red_star k G T P Q"
    and barb: "ri_barb G T Q s" by (elim exE conjE)
  have inv: "ri_inert_test A s Q" by (rule ri_inert_test_star[OF path sub inert])
  from inv[unfolded ri_inert_test_def, THEN conjunct1] obtain M where
    f: "ri_test_surface A Q M" and safe: "ri_inert_heads s M" by (elim exE conjE)
  have no: "\<not> ri_barb G T Q s" by (rule ri_inert_surface_no_barb[OF sub s f safe])
  show False by (rule notE[OF no barb])
qed


section \<open>Receiver Suffix Reflection\<close>

(* Source theory: RI_Receiver_Suffix_Reflection (v1.1.0). Original body follows. *)

lemma ri_inert_test_sc:
  assumes sc: "ri_sc G T P Q" and sub: "A \<subseteq> dom G"
    and inv: "ri_inert_test A s P"
  shows "ri_inert_test A s Q"
proof -
  note data = inv[unfolded ri_inert_test_def]
  from data[THEN conjunct1] obtain M where f: "ri_test_surface A P M"
    and safe: "ri_inert_heads s M" by (elim exE conjE)
  have ff: "ri_test_surface A Q M"
    by (rule ri_test_surface_sc_iff[OF sc sub, THEN iffD1], rule f)
  have dead: "\<not> ri_live_guard Q"
  proof (rule notI)
    assume h: "ri_live_guard Q"
    have orig: "ri_live_guard P" by (rule ri_live_guard_sc_iff[OF sc, THEN iffD2], rule h)
    show False by (rule notE, rule data[THEN conjunct2], rule orig)
  qed
  show ?thesis unfolding ri_inert_test_def
    by (rule conjI, rule exI[where x=M], rule conjI, rule ff, rule safe, rule dead)
qed

lemma ri_one_shot_no_live_guard:
  "\<not> ri_live_guard (ri_one_shot subj z os e x c s :: 'd::fs ri_proc)"
proof (rule notI)
  assume h: "ri_live_guard (ri_one_shot subj z os e x c s :: 'd ri_proc)"
  let ?A = "{} :: ri_name set"
  let ?M = "mset (map (\<lambda>j. RITHVOut (ri_test_subject ?A (subj j)) (of_int (z j))) os) + {#RITHVIn#}"
  have f: "ri_test_surface ?A (ri_one_shot subj z os e x c s :: 'd ri_proc) ?M"
    by (rule ri_one_shot_surface[THEN iffD2], rule refl)
  have mem: "RITHVG \<in># ?M" by (rule ri_live_guard_surface_member[OF f h])
  have inside: "RITHVG \<in># mset (map (\<lambda>j. RITHVOut (ri_test_subject ?A (subj j)) (of_int (z j))) os)"
    using mem by simp
  have bad: "\<exists>a v. RITHVG = RITHVOut a v"
    by (rule ri_test_provider_head_member[where A="?A" and subj=subj and z=z and os=os], rule inside)
  show False using bad by simp
qed

lemma ri_integer_providers_inert:
  fixes z :: "'idx \<Rightarrow> int"
  assumes fresh: "s \<notin> subj ` set os"
  shows "ri_inert_heads s
    (mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os))"
  unfolding ri_inert_heads_def
proof (rule ballI)
  fix h assume h: "h \<in> set_mset (mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os))"
  from h obtain j where j: "j \<in> set os" and eq: "h = RITHVOut (ri_test_subject A (subj j)) (of_int (z j))"
    by auto
  have ne: "ri_test_subject A (subj j) \<noteq> Some s"
    using fresh j unfolding ri_test_subject_def by (auto split: if_splits)
  have safe: "ri_safe_head s h" unfolding ri_safe_head_def
    by (rule exI[where x="ri_test_subject A (subj j)"], rule exI[where x="of_int (z j)"], rule conjI, rule eq, rule ne)
  show "h = RITHVG \<or> ri_safe_head s h" by (rule disjI2[OF safe])
qed

lemma ri_false_equality_no_live:
  assumes neq: "ri_closed_eval v \<noteq> of_int c"
  shows "\<not> ri_live_guard (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) P)"
proof (rule notI)
  assume h: "ri_live_guard (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) P)"
  have t: "ri_vtruth (\<lambda>_. 0) (ri_veq_atom v (RI_C (of_int c)))"
    by (rule ri_live_guard_vg_iff[THEN iffD1], rule h)
  have eq: "ri_closed_eval v = of_int c" using t
    by (simp only: ri_vtruth_def ri_guard_eval.simps ri_vatom_truth.simps if_False ri_eval.simps ri_closed_eval_def)
  show False by (rule notE[OF neq eq])
qed

text \<open>For the actual pre-SC and actual context, replacing the selected
  V-Sync numerator by a false canonical continuation yields an inert
  whole process. No syntactic restriction is placed on the siblings.\<close>
lemma ri_false_receiver_inert:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sub: "A \<subseteq> dom G" and fresh: "s \<notin> subj ` set os"
    and ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
      (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and neq: "ri_closed_eval v \<noteq> of_int c"
  shows "ri_inert_test A s (ri_act_plug C
     (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0))))"
proof -
  let ?M = "mset (map (\<lambda>j. RITHVOut (ri_test_subject A (subj j)) (of_int (z j))) os)"
  let ?V = "mset (map (\<lambda>r. RITHVOut (ri_test_subject A (ri_rho e r)) (ri_closed_eval (u r))) rs)"
  let ?L = "RIPPar (ri_provider_list e u rs) (RIPVIn e y P)"
  let ?K = "RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)) :: 'd ri_proc"
  have f: "ri_test_surface A (ri_one_shot subj z os e x c s :: 'd ri_proc) (?M+{#RITHVIn#})"
    by (rule ri_one_shot_surface[THEN iffD2], rule refl)
  have whole: "ri_test_surface A (ri_act_plug C ?L) (?M+{#RITHVIn#})"
    by (rule ri_test_surface_sc_iff[OF pre sub, THEN iffD1], rule f)
  have pl: "ri_test_surface A (ri_provider_list e u rs :: 'd ri_proc) ?V"
    by (rule ri_test_provider_surface[THEN iffD2], rule refl)
  have vin: "ri_test_surface A (RIPVIn e y P) {#RITHVIn#}" by (rule ri_test_surface.FVIn)
  have hole: "ri_test_surface A ?L (?V+{#RITHVIn#})" by (rule ri_test_surface.FPar[OF pl vin])
  have guard: "ri_test_surface A (?K :: 'd ri_proc) {#RITHVG#}" by (rule ri_test_surface.FVG)
  from ri_test_surface_plug_replace[OF ctx sub whole hole guard] obtain B where
    eq: "?M+{#RITHVIn#} = (?V+{#RITHVIn#})+B"
    and after: "ri_test_surface A (ri_act_plug C ?K) ({#RITHVG#}+B)" by (elim exE conjE)
  have eq': "?M+{#RITHVIn#} = (?V+B)+{#RITHVIn#}" using eq by (simp only: add.assoc add.commute add.left_commute)
  have rem: "?M = ?V+B" using eq' by simp
  have allsafe: "ri_inert_heads s ?M" by (rule ri_integer_providers_inert[OF fresh])
  have safe: "ri_inert_heads s B" by (rule ri_inert_heads_rest[OF allsafe rem])
  have safe': "ri_inert_heads s ({#RITHVG#}+B)"
    by (rule ri_inert_heads_add[THEN iffD2], rule conjI, rule ri_inert_heads_guard, rule safe)
  have no_initial: "\<not> ri_live_guard (ri_one_shot subj z os e x c s :: 'd ri_proc)"
    by (rule ri_one_shot_no_live_guard)
  have no_ctx: "\<not> ri_live_guard (ri_act_plug C RIPZero)"
  proof (rule notI)
    assume live: "ri_live_guard (ri_act_plug C RIPZero)"
    have live_pre: "ri_live_guard (ri_act_plug C ?L)"
      by (rule ri_live_guard_plug_iff[where C=C and P="?L", THEN iffD2], rule disjI1, rule live)
    have live_initial: "ri_live_guard (ri_one_shot subj z os e x c s :: 'd ri_proc)"
      by (rule ri_live_guard_sc_iff[OF pre, THEN iffD2], rule live_pre)
    show False by (rule notE[OF no_initial live_initial])
  qed
  have no_guard: "\<not> ri_live_guard (?K :: 'd ri_proc)" by (rule ri_false_equality_no_live[OF neq])
  have dead: "\<not> ri_live_guard (ri_act_plug C ?K)"
  proof (rule notI)
    assume live: "ri_live_guard (ri_act_plug C ?K)"
    have split: "ri_live_guard (ri_act_plug C RIPZero) \<or> ri_live_guard ?K"
      by (rule ri_live_guard_plug_iff[where C=C and P="?K", THEN iffD1], rule live)
    from split show False
    proof (rule disjE)
      assume h: "ri_live_guard (ri_act_plug C RIPZero)"
      show False by (rule notE[OF no_ctx h])
    next
      assume h: "ri_live_guard ?K"
      show False by (rule notE[OF no_guard h])
    qed
  qed
  show ?thesis unfolding ri_inert_test_def
    by (rule conjI, rule exI[where x="{#RITHVG#}+B"], rule conjI, rule after, rule safe', rule dead)
qed

text \<open>Conditional successful-suffix reflection: once the actual
  receiver has been related to the canonical guard, the full suffix is
  handled, including all possible SC, Act and original Prim derivations.
  The receiver-congruence premise is not silently discharged here.\<close>
lemma ri_receiver_suffix_reflection:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sub: "A \<subseteq> dom G" and suc: "s \<in> A"
    and fresh: "s \<notin> subj ` set os" and ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
       (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and receiver: "ri_sc H U R
       (RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    and post: "ri_sc G T (ri_act_plug C R) Q"
    and success: "ri_weak_barb k G T Q s"
  shows "ri_closed_eval v = of_int c"
proof (rule ccontr)
  assume neq: "ri_closed_eval v \<noteq> of_int c"
  let ?K = "RIPVGuard (ri_veq_atom v (RI_C (of_int c))) (RIPVOut s (RI_C 0)) :: 'd ri_proc"
  have inv: "ri_inert_test A s (ri_act_plug C ?K)"
    by (rule ri_false_receiver_inert[OF sub fresh ctx pre neq])
  have first: "ri_sc G T (ri_act_plug C R) (ri_act_plug C ?K)"
    by (rule ri_act_plug_sc[OF ctx receiver])
  have sc: "ri_sc G T (ri_act_plug C ?K) Q"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule first, rule post)
  have after: "ri_inert_test A s Q" by (rule ri_inert_test_sc[OF sc sub inv])
  have no: "\<not> ri_weak_barb k G T Q s" by (rule ri_inert_test_no_success[OF sub suc after])
  show False by (rule notE[OF no success])
qed

text \<open>The same actual matching and receiver are used. This theorem
  reduces the missing full adequacy converse to one universal pre-SC
  continuation extraction obligation, rather than to a suffix axiom.\<close>
lemma ri_matched_suffix_reflects_model:
  fixes z :: "'idx \<Rightarrow> int" and G :: "'d::{fs,ab_group_add} ri_nctx"
  assumes sub: "A \<subseteq> dom G" and suc: "s \<in> A"
    and decl: "G s = Some (RIValueKind E)" and fresh: "s \<notin> subj ` set os"
    and ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
       (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and dim: "ri_input_dim H e D" and pay: "ri_payload_resources H U k e u"
    and fr: "y \<notin> dom U"
    and sc: "ri_sc H (U(y := Some D)) P
       (RIPVGuard (ri_veq_atom (RI_X y) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    and recv: "ri_proc_subst H (U(y := Some D)) H U id (RI_X(y := ri_aggregate k e u)) P R"
    and post: "ri_sc G T (ri_act_plug C R) Q" and success: "ri_weak_barb k G T Q s"
    and inj: "inj_on i (ri_resources k e)" and img: "i ` ri_resources k e \<subseteq> set os"
    and inc: "\<forall>r\<in>ri_resources k e. subj (i r) = ri_rho e r"
    and agg: "ri_closed_eval (ri_aggregate k e u) = of_int (ri_eval (z \<circ> i) (ri_res_expr k e))"
  shows "ri_input_models k e (set os) subj z c"
proof -
  let ?v = "ri_aggregate k e u"
  have receiver: "ri_sc H U R
       (RIPVGuard (ri_veq_atom ?v (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
    by (rule ri_actual_receiver_sc_from_exposure[OF ctx dim pay fr decl sc recv])
  have ev: "ri_closed_eval ?v = of_int c"
    by (rule ri_receiver_suffix_reflection[OF sub suc fresh ctx pre receiver post success])
  have eq: "of_int (ri_eval (z \<circ> i) (ri_res_expr k e)) = (of_int c :: real)"
    by (rule trans[OF agg[symmetric] ev])
  have result: "ri_eval (z \<circ> i) (ri_res_expr k e) = c" using eq by simp
  show ?thesis by (rule ri_pres_modelsI[where i=i], rule inj, rule img, rule inc, rule result)
qed

end
