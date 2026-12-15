theory RI_Receiver_Pre_SC
  imports RI_Test_Suffix_Reflection
begin

section \<open>Bad Input Spine\<close>

(* Source theory: RI_Bad_Input_Spine (v1.1.0). Original body follows. *)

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


section \<open>Receiver Class\<close>

(* Source theory: RI_Receiver_Class (v1.1.0). Original body follows. *)

text \<open>The canonical continuation is indexed by its value binder.
  The accepted set contains complete alpha classes of input prefixes,
  with their actual continuation related by original SC at a fixed base.
  No assumption about the shape of a pre-SC derivation is made.\<close>
definition ri_receiver_cont :: "ri_vvar \<Rightarrow> int \<Rightarrow> ri_name \<Rightarrow> 'd::fs ri_proc" where
  "ri_receiver_cont x c s = RIPVGuard (ri_veq_atom (RI_X x) (RI_C (of_int c))) (RIPVOut s (RI_C 0))"

definition ri_receiver_set :: "'d::{fs,ab_group_add} ri_nctx \<Rightarrow> 'd ri_vctx \<Rightarrow> ri_input \<Rightarrow> 'd ri_dim \<Rightarrow> int \<Rightarrow> ri_name \<Rightarrow> 'd ri_proc set" where
  "ri_receiver_set G T e D c s = {L. \<exists>x P. x \<notin> dom T \<and> L = RIPVIn e x P \<and>
    ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)}"

lemma ri_receiver_setI:
  assumes fr: "x \<notin> dom T"
    and sc: "ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)"
  shows "RIPVIn e x P \<in> ri_receiver_set G T e D c s"
  unfolding ri_receiver_set_def mem_Collect_eq
  by (rule exI[where x=x], rule exI[where x=P], rule conjI, rule fr,
      rule conjI, rule refl, rule sc)

lemma ri_receiver_cont_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and suc: "G s = Some (RIValueKind E)"
  shows "ri_proc_wf G (T(x := Some D)) (ri_receiver_cont x c s)"
proof -
  let ?U = "T(x := Some D)"
  have fu: "finite (dom ?U)" by (rule ri_ctx_update_finite[OF ft])
  have vx: "ri_value_adm ?U (RI_X x) D" by (rule ri_value_adm.Var, simp)
  have g: "ri_vcond_wf ?U (ri_veq_atom (RI_X x) (RI_C (of_int c)))"
    by (rule ri_test_eq_guard_wf[OF vx])
  have out: "ri_proc_wf G ?U (RIPVOut s (RI_C 0))"
    by (rule ri_proc_wf.WFVOut[where D=E], rule fg, rule fu, rule suc, rule ri_value_adm.Lit)
  show ?thesis unfolding ri_receiver_cont_def
    by (rule ri_proc_wf.WFVGuard[OF fg fu g out])
qed

lemma ri_receiver_set_wf:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D"
    and member: "L \<in> ri_receiver_set G T e D c s"
  shows "ri_proc_wf G T L"
proof -
  from member[unfolded ri_receiver_set_def mem_Collect_eq] obtain x P where
    fr: "x \<notin> dom T" and eq: "L = RIPVIn e x P"
    and sc: "ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)"
    by (elim exE conjE)
  show ?thesis unfolding eq
    by (rule ri_proc_wf.WFVIn[OF fg ft dim fr ri_sc_source[OF sc]])
qed

lemma ri_receiver_set_name_swap:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and a: "a \<notin> dom G" and b: "b \<notin> dom G"
    and mem: "L \<in> ri_receiver_set G T e D c s"
  shows "(atom a \<rightleftharpoons> atom b) \<bullet> L = L"
  by (rule ri_name_swap_proc_fixed, rule ri_receiver_set_wf[OF fg ft dim mem], rule a, rule b)

lemma ri_receiver_cont_value_swap:
  fixes x y :: ri_vvar and s :: ri_name
  shows "(atom y \<rightleftharpoons> atom x) \<bullet> (ri_receiver_cont y c s :: 'd::fs ri_proc) =
    ri_receiver_cont x c s"
proof -
  let ?p = "(atom y \<rightleftharpoons> atom x)"
  have py: "?p \<bullet> y = x" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have ps: "?p \<bullet> s = s" by (rule ri_swap_fix_atom) auto
  have guard: "?p \<bullet> ri_veq_atom (RI_X y) (RI_C (of_int c)) = ri_veq_atom (RI_X x) (RI_C (of_int c))"
    unfolding ri_vcond_subst_perm[symmetric]
    by (simp only: ri_vcond_subst_def ri_guard_map.simps ri_vatom_subst.simps ri_subst_expr.simps id_apply py)
  show ?thesis unfolding ri_receiver_cont_def ri_proc.perm_simps
    by (simp only: guard ps ri_expr_perm)
qed

text \<open>Read the whole alpha class at an arbitrary actual fresh value
  binder. The original witness binder is refreshed by the existing typed
  alpha lemma and the actual SC derivation is transported.\<close>
lemma ri_receiver_set_at:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and fr: "x \<notin> dom T" and m: "RIPVIn f x P \<in> ri_receiver_set G T e D c s"
  shows "f = e" and "ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)"
proof -
  from m[unfolded ri_receiver_set_def mem_Collect_eq] obtain y Q where
    fresh: "y \<notin> dom T" and eq: "RIPVIn f x P = RIPVIn e y Q"
    and sc: "ri_sc G (T(y := Some D)) Q (ri_receiver_cont y c s)"
    by (elim exE conjE)
  have fe: "f = e" using eq by (simp add: ri_proc.eq_iff)
  show "f = e" by (fact fe)
  let ?p = "(atom y \<rightleftharpoons> atom x)"
  have alpha: "RIPVIn e y Q = RIPVIn e x (?p \<bullet> Q)"
    by (rule ri_vin_typed_alpha[OF ri_sc_source[OF sc] fr])
  have same: "RIPVIn f x P = RIPVIn e x (?p \<bullet> Q)" by (rule trans[OF eq alpha])
  have body: "?p \<bullet> Q = P" using same by (simp add: ri_proc.eq_iff Abs1_eq)
  note fixed = ri_value_swap_outer[OF fg ft fresh fr]
  have py: "?p \<bullet> y = x" by (rule swap_at_base_simps(1), rule sort_of_atom_eq)
  have env: "?p \<bullet> (T(y := Some D)) = T(x := Some D)"
    by (simp only: ri_ctx_update_perm fixed py)
  have moved: "ri_sc (?p \<bullet> G) (?p \<bullet> (T(y := Some D)))
     (?p \<bullet> Q) (?p \<bullet> ri_receiver_cont y c s)"
    by (rule ri_sc_perm_forward[OF sc])
  show "ri_sc G (T(x := Some D)) P (ri_receiver_cont x c s)"
    by (fact moved[unfolded fixed(1) env body ri_receiver_cont_value_swap])
qed

text \<open>SCVIn may occur inside an arbitrary extension H of the fixed
  name base. The source continuation is already typed at the base, so
  original SC strengthening removes the additional declarations from
  the body SC, including its possible nontrivial intermediate detours.\<close>
lemma ri_receiver_set_step:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and ext: "ri_ctx_extends G H"
    and d: "ri_input_dim H f F" and fresh: "x \<notin> dom T"
    and step: "ri_sc H (T(x := Some F)) P Q"
    and mem: "RIPVIn f x P \<in> ri_receiver_set G T e D c s"
  shows "RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
proof -
  note exact = ri_receiver_set_at[OF fg ft fresh mem]
  have same: "f = e" by (fact exact(1))
  have old: "ri_input_dim H e D" by (rule ri_input_dim_weaken[OF dim ext])
  have de: "F = D" by (rule ri_input_dim_unique[OF d[unfolded same] old])
  have sub: "ri_proc_names P \<subseteq> dom G"
    by (rule ri_proc_wf_names[OF ri_sc_source[OF exact(2)]])
  have base: "ri_sc G (T(x := Some D)) P Q"
    by (rule ri_sc_strengthen_names[OF step[unfolded de] ext sub])
  have out: "ri_sc G (T(x := Some D)) Q (ri_receiver_cont x c s)"
    by (rule ri_sc.SCTrans, rule ri_sc.SCSym, rule base, rule exact(2))
  show ?thesis unfolding same by (rule ri_receiver_setI[OF fresh out])
qed

lemma ri_receiver_set_step_iff:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and ext: "ri_ctx_extends G H"
    and d: "ri_input_dim H f F" and fresh: "x \<notin> dom T"
    and step: "ri_sc H (T(x := Some F)) P Q"
  shows "RIPVIn f x P \<in> ri_receiver_set G T e D c s \<longleftrightarrow>
    RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
proof (rule iffI)
  assume m: "RIPVIn f x P \<in> ri_receiver_set G T e D c s"
  show "RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
    by (rule ri_receiver_set_step[OF fg ft dim ext d fresh step m])
next
  assume m: "RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
  show "RIPVIn f x P \<in> ri_receiver_set G T e D c s"
    by (rule ri_receiver_set_step[OF fg ft dim ext d fresh ri_sc.SCSym[OF step] m])
qed


section \<open>Receiver Pre SC\<close>

(* Source theory: RI_Receiver_Pre_SC (v1.1.0). Original body follows. *)

lemma ri_receiver_bad_new_iff:
  assumes fg: "finite (dom G)" and ft: "finite (dom T)"
    and dim: "ri_input_dim G e D" and a: "a \<notin> dom G"
  shows "ri_bad_input (dom G) (ri_receiver_set G T e D c s) (RIPNew a K P) \<longleftrightarrow>
    ri_bad_input (dom G) (ri_receiver_set G T e D c s) P"
proof (rule ri_bad_input_new_iff[OF a])
  fix b d L
  assume b: "b \<notin> dom G" and d: "d \<notin> dom G"
    and l: "L \<in> ri_receiver_set G T e D c s"
  show "(atom b \<rightleftharpoons> atom d) \<bullet> L = L"
    by (rule ri_receiver_set_name_swap[OF fg ft dim b d l])
qed

lemma ri_receiver_ctx_extend:
  assumes ext: "ri_ctx_extends G H" and fresh: "a \<notin> dom H"
  shows "ri_ctx_extends G (H(a := Some K))"
proof (unfold ri_ctx_extends_def, intro allI impI)
  fix b L assume d: "G b = Some L"
  have mid: "H b = Some L" by (rule ri_ctx_extends_at[OF ext d])
  show "(H(a := Some K)) b = Some L"
    by (rule ri_ctx_extends_at[OF ri_ctx_fresh_extend[OF fresh] mid])
qed

text \<open>Universal pre-SC preservation with a fixed base, even inside
  restriction scopes. The only nontrivial prefix case is SCVIn: apply
  the accepted-class step lemma to the actual body SC in its actual
  local environment. SCTrans uses the same fixed base in both premises.\<close>
lemma ri_receiver_bad_sc_iff:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and T :: "'d ri_vctx"
  assumes sc: "ri_sc H U P Q" and ext: "ri_ctx_extends G H" and same: "U = T"
    and fg: "finite (dom G)" and ft: "finite (dom T)" and dim: "ri_input_dim G e D"
  shows "ri_bad_input (dom G) (ri_receiver_set G T e D c s) P \<longleftrightarrow>
    ri_bad_input (dom G) (ri_receiver_set G T e D c s) Q"
  using sc ext same
proof (induction rule: ri_sc.induct)
  case SCRef
  show ?case by (rule refl)
next
  case SCSym
  show ?case by (rule sym, rule SCSym.IH[OF SCSym.prems])
next
  case SCTrans
  show ?case by (rule trans, rule SCTrans.IH(1)[OF SCTrans.prems], rule SCTrans.IH(2)[OF SCTrans.prems])
next
  case SCParUnit
  show ?case by (simp add: ri_bad_input_par_iff ri_bad_input_zero_no)
next
  case SCParComm
  show ?case by (auto simp: ri_bad_input_par_iff)
next
  case SCParAssoc
  show ?case by (auto simp: ri_bad_input_par_iff)
next
  case (SCNewUnit n H U K)
  have n: "n \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCNewUnit.prems(1) SCNewUnit.hyps(1)])
  show ?case by (simp only: ri_receiver_bad_new_iff[OF fg ft dim n])
next
  case (SCNewComm a H b U K L P)
  have a: "a \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCNewComm.prems(1) SCNewComm.hyps(1)])
  have b: "b \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCNewComm.prems(1) SCNewComm.hyps(2)])
  show ?case by (simp only: ri_receiver_bad_new_iff[OF fg ft dim a] ri_receiver_bad_new_iff[OF fg ft dim b])
next
  case (SCExtr a H P U K Q)
  have a: "a \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCExtr.prems(1) SCExtr.hyps(1)])
  show ?case by (simp only: ri_receiver_bad_new_iff[OF fg ft dim a] ri_bad_input_par_iff)
next
  case SCAlgOut
  show ?case by (simp add: ri_bad_input_vout_no)
next
  case SCAlgNGuard
  show ?case by (simp add: ri_bad_input_ng_no)
next
  case SCAlgVGuard
  show ?case by (simp add: ri_bad_input_vg_no)
next
  case SCPar
  show ?case by (simp only: ri_bad_input_par_iff SCPar.IH(1)[OF SCPar.prems] SCPar.IH(2)[OF SCPar.prems])
next
  case SCRep
  show ?case by (simp add: ri_bad_input_rep_no)
next
  case (SCNew H U a K P Q)
  have a: "a \<notin> dom G" by (rule ri_ctx_extends_absent_small[OF SCNew.prems(1) SCNew.hyps(3)])
  have ex: "ri_ctx_extends G (H(a := Some K))" by (rule ri_receiver_ctx_extend[OF SCNew.prems(1) SCNew.hyps(3)])
  show ?case by (simp only: ri_receiver_bad_new_iff[OF fg ft dim a] SCNew.IH[OF ex SCNew.prems(2)])
next
  case SCNIn
  show ?case by (simp add: ri_bad_input_nin_no)
next
  case (SCVIn H U f F x P Q)
  have fr: "x \<notin> dom T" by (fact SCVIn.hyps(4)[unfolded SCVIn.prems(2)])
  have body: "ri_sc H (T(x := Some F)) P Q" by (fact SCVIn.hyps(5)[unfolded SCVIn.prems(2)])
  have eq: "RIPVIn f x P \<in> ri_receiver_set G T e D c s \<longleftrightarrow>
      RIPVIn f x Q \<in> ri_receiver_set G T e D c s"
    by (rule ri_receiver_set_step_iff[OF fg ft dim SCVIn.prems(1) SCVIn.hyps(3) fr body])
  show ?case by (simp only: ri_bad_input_vin_iff eq)
next
  case SCNGuard
  show ?case by (simp add: ri_bad_input_ng_no)
next
  case SCVGuard
  show ?case by (simp add: ri_bad_input_vg_no)
qed

lemma ri_bad_input_plug_intro:
  assumes ctx: "ri_act_wf G T C H U" and sub: "A \<subseteq> dom G"
    and bad: "ri_bad_input A B P"
  shows "ri_bad_input A B (ri_act_plug C P)"
  using ctx sub
proof (induction rule: ri_act_wf.induct)
  case AHole
  show ?case unfolding ri_act_plug.simps by (fact bad)
next
  case ALeft
  show ?case unfolding ri_act_plug.simps by (rule ri_bad_input.Left, rule ALeft.IH[OF ALeft.prems])
next
  case ARight
  show ?case unfolding ri_act_plug.simps by (rule ri_bad_input.Right, rule ARight.IH[OF ARight.prems])
next
  case (ANew G T a K C H U)
  have a: "a \<notin> A" using ANew.prems ANew.hyps(3) by auto
  have sub': "A \<subseteq> dom (G(a := Some K))" using ANew.prems unfolding ri_scope_dom_update by auto
  show ?case unfolding ri_act_plug.simps
    by (rule ri_bad_input.New, rule a, rule ANew.IH[OF sub'])
qed

lemma ri_integer_list_no_bad_input:
  fixes z :: "'idx \<Rightarrow> int"
  shows "\<not> ri_bad_input A B (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os)"
  by (induction os) (simp_all add: ri_test_list.simps ri_bad_input_zero_no ri_bad_input_par_iff ri_bad_input_vout_no)

lemma ri_one_shot_no_bad_input:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and fr: "x \<notin> dom T"
    and suc: "G s = Some (RIValueKind E)"
  shows "\<not> ri_bad_input (dom G) (ri_receiver_set G T e D c s) (ri_one_shot subj z os e x c s)"
proof -
  let ?B = "ri_receiver_set G T e D c s"
  let ?K = "ri_receiver_cont x c s :: 'd ri_proc"
  have wf: "ri_proc_wf G (T(x := Some D)) ?K" by (rule ri_receiver_cont_wf[OF fg ft suc])
  have mem: "RIPVIn e x ?K \<in> ?B" by (rule ri_receiver_setI[OF fr ri_sc.SCRef[OF wf]])
  have no: "\<not> ri_bad_input (dom G) ?B (RIPVIn e x ?K)"
  proof (rule notI)
    assume bad: "ri_bad_input (dom G) ?B (RIPVIn e x ?K)"
    have non: "RIPVIn e x ?K \<notin> ?B" by (rule ri_bad_input_vin_iff[THEN iffD1], rule bad)
    show False by (rule notE[OF non mem])
  qed
  have providers: "\<not> ri_bad_input (dom G) ?B
       (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os)"
    by (rule ri_integer_list_no_bad_input)
  show ?thesis
  proof (rule notI)
    assume bad: "ri_bad_input (dom G) ?B (ri_one_shot subj z os e x c s)"
    have split: "ri_bad_input (dom G) ?B
        (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os) \<or>
        ri_bad_input (dom G) ?B (RIPVIn e x ?K)"
      by (fact bad[unfolded ri_one_shot_def ri_bad_input_par_iff ri_receiver_cont_def[symmetric]])
    from split show False
    proof (rule disjE)
      assume h: "ri_bad_input (dom G) ?B
        (ri_test_list (\<lambda>j. RIPVOut (subj j) (RI_C (of_int (z j)))) os)"
      show False by (rule notE[OF providers h])
    next
      assume h: "ri_bad_input (dom G) ?B (RIPVIn e x ?K)"
      show False by (rule notE[OF no h])
    qed
  qed
qed

text \<open>The missing actual continuation extraction. The context, input
  binder, and receiver are those of the very same primitive exposure.
  No particular order or canonical choice of source SC is imposed.\<close>
lemma ri_one_shot_receiver_extract:
  fixes G :: "'d::{fs,ab_group_add} ri_nctx" and z :: "'idx \<Rightarrow> int"
  assumes fg: "finite (dom G)" and ft: "finite (dom T)" and dim: "ri_input_dim G e D"
    and fr: "x \<notin> dom T" and suc: "G s = Some (RIValueKind E)"
    and ctx: "ri_act_wf G T C H U"
    and pre: "ri_sc G T (ri_one_shot subj z os e x c s)
       (ri_act_plug C (RIPPar (ri_provider_list e u rs) (RIPVIn e y P)))"
    and hy: "y \<notin> dom U" and hd: "ri_input_dim H e F"
  shows "ri_sc H (U(y := Some F)) P
       (RIPVGuard (ri_veq_atom (RI_X y) (RI_C (of_int c))) (RIPVOut s (RI_C 0)))"
proof -
  let ?B = "ri_receiver_set G T e D c s"
  let ?L = "RIPPar (ri_provider_list e u rs) (RIPVIn e y P)"
  have ext0: "ri_ctx_extends G G" unfolding ri_ctx_extends_def by simp
  have eq: "ri_bad_input (dom G) ?B (ri_one_shot subj z os e x c s) \<longleftrightarrow>
      ri_bad_input (dom G) ?B (ri_act_plug C ?L)"
    by (rule ri_receiver_bad_sc_iff[OF pre ext0 refl fg ft dim])
  have no: "\<not> ri_bad_input (dom G) ?B (ri_one_shot subj z os e x c s)"
    by (rule ri_one_shot_no_bad_input[OF fg ft fr suc])
  have mem: "RIPVIn e y P \<in> ?B"
  proof (rule ccontr)
    assume outside: "RIPVIn e y P \<notin> ?B"
    have b: "ri_bad_input (dom G) ?B (RIPVIn e y P)" by (rule ri_bad_input.Here[OF outside])
    have hole: "ri_bad_input (dom G) ?B ?L" by (rule ri_bad_input.Right[OF b])
    have whole: "ri_bad_input (dom G) ?B (ri_act_plug C ?L)"
      by (rule ri_bad_input_plug_intro[OF ctx], rule subset_refl, rule hole)
    have initial: "ri_bad_input (dom G) ?B (ri_one_shot subj z os e x c s)"
      by (rule eq[THEN iffD2], rule whole)
    show False by (rule notE[OF no initial])
  qed
  have same: "T = U" by (rule ri_act_same_values[OF ctx])
  have fresh: "y \<notin> dom T" by (fact hy[unfolded same[symmetric]])
  have body: "ri_sc G (T(y := Some D)) P (ri_receiver_cont y c s)"
    by (rule ri_receiver_set_at(2)[OF fg ft fresh mem])
  have ext: "ri_ctx_extends G H" by (rule ri_act_name_extension[OF ctx])
  have dim': "ri_input_dim H e D" by (rule ri_input_dim_weaken[OF dim ext])
  have de: "F = D" by (rule ri_input_dim_unique[OF hd dim'])
  note fin = ri_act_hole_finite[OF ctx]
  have fu: "finite (dom (U(y := Some D)))" by (rule ri_ctx_update_finite[OF fin[THEN conjunct2]])
  have et: "ri_ctx_extends (T(y := Some D)) (U(y := Some D))"
    unfolding same ri_ctx_extends_def by simp
  have out: "ri_sc H (U(y := Some D)) P (ri_receiver_cont y c s)"
    by (rule ri_sc_weaken[OF body fin[THEN conjunct1] fu ext et])
  show ?thesis unfolding de ri_receiver_cont_def[symmetric] by (fact out)
qed

end
