theory RI_Bad_Input_Spine
  imports RI_Receiver_Suffix_Reflection
begin

text \<open>Active value inputs outside a set of accepted alpha classes.
  A restriction may be opened only outside the fixed public base. The
  observation is existential; other heads and inactive continuations
  are not inspected. No transition or structural rule is added.\<close>
inductive ri_bad_input :: "ri_name set \<Rightarrow> 'd::fs ri_proc set \<Rightarrow> 'd ri_proc \<Rightarrow> bool" where
  Here: "RIPVIn e x P \<notin> B \<Longrightarrow> ri_bad_input A B (RIPVIn e x P)"
| Left: "ri_bad_input A B P \<Longrightarrow> ri_bad_input A B (RIPPar P Q)"
| Right: "ri_bad_input A B Q \<Longrightarrow> ri_bad_input A B (RIPPar P Q)"
| New: "a \<notin> A \<Longrightarrow> ri_bad_input A B P \<Longrightarrow> ri_bad_input A B (RIPNew a K P)"

lemma ri_bad_input_perm:
  assumes h: "ri_bad_input A B P"
    and fixed: "\<forall>a\<in>A. p \<bullet> a = a"
    and leaves: "\<forall>L\<in>B. p \<bullet> L = L"
  shows "ri_bad_input A B (p \<bullet> P)"
  using h fixed leaves
proof (induction rule: ri_bad_input.induct)
  case (Here e x P B A)
  let ?L = "RIPVIn e x P"
  have outside: "p \<bullet> ?L \<notin> B"
  proof
    assume inside: "p \<bullet> ?L \<in> B"
    have eq: "p \<bullet> (p \<bullet> ?L) = p \<bullet> ?L" by (rule bspec[OF Here.prems(2) inside])
    have eq0: "(-p) \<bullet> (p \<bullet> (p \<bullet> ?L)) = (-p) \<bullet> (p \<bullet> ?L)"
      by (simp only: eq)
    have eq1: "p \<bullet> ?L = ?L" using eq0 by (simp only: permute_minus_cancel)
    have orig: "?L \<in> B" by (fact inside[unfolded eq1])
    show False by (rule notE[OF Here.hyps orig])
  qed
  show ?case unfolding ri_proc.perm_simps
    by (rule ri_bad_input.Here, rule outside[unfolded ri_proc.perm_simps])
next
  case Left
  show ?case unfolding ri_proc.perm_simps by (rule ri_bad_input.Left, rule Left.IH[OF Left.prems])
next
  case Right
  show ?case unfolding ri_proc.perm_simps by (rule ri_bad_input.Right, rule Right.IH[OF Right.prems])
next
  case (New a A B P K)
  have same: "ri_test_subject A (p \<bullet> a) = ri_test_subject A a"
    by (rule ri_test_subject_perm[OF New.prems(1)])
  have outside: "p \<bullet> a \<notin> A"
    using same New.hyps(1) unfolding ri_test_subject_def by (auto split: if_splits)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_bad_input.New, rule outside, rule New.IH[OF New.prems])
qed

lemma ri_bad_input_new_raw:
  assumes h: "ri_bad_input A B S"
  shows "(\<exists>a K P. S = RIPNew a K P) \<longrightarrow>
    (\<exists>b L Q. S = RIPNew b L Q \<and> b \<notin> A \<and> ri_bad_input A B Q)"
  using h
proof (induction rule: ri_bad_input.induct)
  case Here show ?case by simp
next
  case Left show ?case by simp
next
  case Right show ?case by simp
next
  case (New a A B P K)
  show ?case by (rule impI, rule exI[where x=a], rule exI[where x=K],
      rule exI[where x=P], rule conjI, rule refl, rule conjI, rule New.hyps(1), rule New.hyps(2))
qed

lemma ri_bad_input_new_iff:
  assumes a: "a \<notin> A"
    and fixed: "\<And>b d L. b \<notin> A \<Longrightarrow> d \<notin> A \<Longrightarrow> L \<in> B \<Longrightarrow>
      (atom b \<rightleftharpoons> atom d) \<bullet> L = L"
  shows "ri_bad_input A B (RIPNew a K P) \<longleftrightarrow> ri_bad_input A B P"
proof (rule iffI)
  assume h: "ri_bad_input A B (RIPNew a K P)"
  have shape: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q"
    by (rule exI[where x=a], rule exI[where x=K], rule exI[where x=P], rule refl)
  have w: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q \<and> b \<notin> A \<and> ri_bad_input A B Q"
    by (rule mp, rule ri_bad_input_new_raw, rule h, rule shape)
  from w obtain b L Q where eq: "RIPNew a K P = RIPNew b L Q"
    and b: "b \<notin> A" and q: "ri_bad_input A B Q" by (elim exE conjE)
  show "ri_bad_input A B P"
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
    have alpha: "RIPNew b L Q = RIPNew a L (?p \<bullet> Q)"
      by (rule ri_proc_new_alpha, rule fq)
    have same: "RIPNew a K P = RIPNew a L (?p \<bullet> Q)" by (rule trans[OF eq alpha])
    have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
    have names: "\<forall>n\<in>A. ?p \<bullet> n = n"
    proof (rule ballI)
      fix n assume n: "n \<in> A"
      have bn: "atom b \<noteq> atom n" using b n by auto
      have an: "atom a \<noteq> atom n" using a n by auto
      show "?p \<bullet> n = n" by (rule ri_swap_fix_atom[OF bn an])
    qed
    have leaves: "\<forall>L\<in>B. ?p \<bullet> L = L"
      by (rule ballI, rule fixed, rule b, rule a, assumption)
    have moved: "ri_bad_input A B (?p \<bullet> Q)"
      by (rule ri_bad_input_perm, rule q, rule names, rule leaves)
    show ?thesis by (fact moved[unfolded body])
  qed
next
  assume h: "ri_bad_input A B P"
  show "ri_bad_input A B (RIPNew a K P)" by (rule ri_bad_input.New[OF a h])
qed

lemma ri_bad_input_par_iff:
  "ri_bad_input A B (RIPPar P Q) \<longleftrightarrow> ri_bad_input A B P \<or> ri_bad_input A B Q"
proof (rule iffI)
  assume h: "ri_bad_input A B (RIPPar P Q)"
  show "ri_bad_input A B P \<or> ri_bad_input A B Q" using h by (cases rule: ri_bad_input.cases) auto
next
  assume h: "ri_bad_input A B P \<or> ri_bad_input A B Q"
  from h show "ri_bad_input A B (RIPPar P Q)"
    by (elim disjE) (auto intro: ri_bad_input.Left ri_bad_input.Right)
qed

lemma ri_bad_input_vin_raw:
  assumes h: "ri_bad_input A B S"
  shows "(\<exists>e x P. S = RIPVIn e x P) \<longrightarrow> S \<notin> B"
  using h
proof (induction rule: ri_bad_input.induct)
  case Here show ?case by (rule impI, rule Here.hyps)
next
  case Left show ?case by simp
next
  case Right show ?case by simp
next
  case New show ?case by simp
qed

lemma ri_bad_input_vin_iff:
  "ri_bad_input A B (RIPVIn e x P) \<longleftrightarrow> RIPVIn e x P \<notin> B"
proof (rule iffI)
  assume h: "ri_bad_input A B (RIPVIn e x P)"
  show "RIPVIn e x P \<notin> B"
    by (rule mp, rule ri_bad_input_vin_raw, rule h,
        rule exI[where x=e], rule exI[where x=x], rule exI[where x=P], rule refl)
next
  assume h: "RIPVIn e x P \<notin> B"
  show "ri_bad_input A B (RIPVIn e x P)" by (rule ri_bad_input.Here[OF h])
qed

lemma ri_bad_input_zero_no:
  "\<not> ri_bad_input A B (RIPZero)"
proof (rule notI)
  assume h: "ri_bad_input A B (RIPZero)"
  show False using h by (cases rule: ri_bad_input.cases)
qed

lemma ri_bad_input_rep_no:
  "\<not> ri_bad_input A B (RIPRep P)"
proof (rule notI)
  assume h: "ri_bad_input A B (RIPRep P)"
  show False using h by (cases rule: ri_bad_input.cases)
qed

lemma ri_bad_input_nin_no:
  "\<not> ri_bad_input A B (RIPNIn a n K P)"
proof (rule notI)
  assume h: "ri_bad_input A B (RIPNIn a n K P)"
  show False using h by (cases rule: ri_bad_input.cases)
qed

lemma ri_bad_input_nout_no:
  "\<not> ri_bad_input A B (RIPNOut a n)"
proof (rule notI)
  assume h: "ri_bad_input A B (RIPNOut a n)"
  show False using h by (cases rule: ri_bad_input.cases)
qed

lemma ri_bad_input_vout_no:
  "\<not> ri_bad_input A B (RIPVOut a v)"
proof (rule notI)
  assume h: "ri_bad_input A B (RIPVOut a v)"
  show False using h by (cases rule: ri_bad_input.cases)
qed

lemma ri_bad_input_ng_no:
  "\<not> ri_bad_input A B (RIPNGuard c P)"
proof (rule notI)
  assume h: "ri_bad_input A B (RIPNGuard c P)"
  show False using h by (cases rule: ri_bad_input.cases)
qed

lemma ri_bad_input_vg_no:
  "\<not> ri_bad_input A B (RIPVGuard c P)"
proof (rule notI)
  assume h: "ri_bad_input A B (RIPVGuard c P)"
  show False using h by (cases rule: ri_bad_input.cases)
qed

end
