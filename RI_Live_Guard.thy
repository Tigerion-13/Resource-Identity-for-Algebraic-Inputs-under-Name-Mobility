theory RI_Live_Guard
  imports RI_Surface_Replacement
begin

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

end
