theory RI_Test_Surface
  imports RI_Test_Matching_Recovery
begin

text \<open>A public surface records active heads, retaining multiplicity.
  Restriction coordinates are chosen outside the observed public set A.
  A private value output has a separate signature with subject None;
  it is not erased. Evaluation at the zero valuation is a semantic
  observation even when a value expression has free variables. This
  observation alone does not assert that a guard is true.\<close>
datatype ri_test_head = RITHRep | RITHNIn | RITHNOut | RITHVIn
  | RITHNG | RITHVG | RITHVOut "ri_name option" real

definition ri_test_subject where
  "ri_test_subject A a = (if a \<in> A then Some a else None)"

inductive ri_test_surface :: "ri_name set \<Rightarrow> 'd::fs ri_proc \<Rightarrow> ri_test_head multiset \<Rightarrow> bool" where
  FZero: "ri_test_surface A RIPZero {#}"
| FPar: "ri_test_surface A P M \<Longrightarrow> ri_test_surface A Q N \<Longrightarrow>
    ri_test_surface A (RIPPar P Q) (M + N)"
| FNew: "a \<notin> A \<Longrightarrow> ri_test_surface A P M \<Longrightarrow>
    ri_test_surface A (RIPNew a K P) M"
| FRep: "ri_test_surface A (RIPRep P) {#RITHRep#}"
| FNIn: "ri_test_surface A (RIPNIn a n K P) {#RITHNIn#}"
| FNOut: "ri_test_surface A (RIPNOut a n) {#RITHNOut#}"
| FVIn: "ri_test_surface A (RIPVIn e x P) {#RITHVIn#}"
| FVOut: "ri_test_surface A (RIPVOut a v) {#RITHVOut (ri_test_subject A a) (ri_closed_eval v)#}"
| FNG: "ri_test_surface A (RIPNGuard c P) {#RITHNG#}"
| FVG: "ri_test_surface A (RIPVGuard c P) {#RITHVG#}"

lemma ri_test_eval_perm:
  "ri_closed_eval (p \<bullet> v) = ri_closed_eval v"
  unfolding ri_closed_eval_def ri_value_perm_reindex ri_eval_reindex
  by (rule ri_eval_cong) (simp only: comp_apply)

lemma ri_test_subject_perm:
  assumes fixed: "\<forall>a\<in>A. p \<bullet> a = a"
  shows "ri_test_subject A (p \<bullet> b) = ri_test_subject A b"
proof (cases "b \<in> A")
  case True
  have eq: "p \<bullet> b = b" by (rule bspec[OF fixed True])
  show ?thesis by (simp only: eq)
next
  case False
  have outside: "p \<bullet> b \<notin> A"
  proof
    assume inside: "p \<bullet> b \<in> A"
    have eq: "p \<bullet> (p \<bullet> b) = p \<bullet> b" by (rule bspec[OF fixed inside])
    have inverse_eq: "(-p) \<bullet> (p \<bullet> (p \<bullet> b)) =
        (-p) \<bullet> (p \<bullet> b)"
      by (simp only: eq)
    have eq': "p \<bullet> b = b"
      using inverse_eq by (simp only: permute_minus_cancel)
    show False using False inside eq' by simp
  qed
  show ?thesis unfolding ri_test_subject_def using False outside by simp
qed

lemma ri_test_surface_fixed_perm:
  assumes f: "ri_test_surface A P M" and fixed: "\<forall>a\<in>A. p \<bullet> a = a"
  shows "ri_test_surface A (p \<bullet> P) M"
  using f fixed
proof (induction rule: ri_test_surface.induct)
  case FZero
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FZero)
next
  case FPar
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FPar, rule FPar.IH(1)[OF FPar.prems], rule FPar.IH(2)[OF FPar.prems])
next
  case (FNew a A P M K)
  have sub: "ri_test_subject A (p \<bullet> a) = ri_test_subject A a" by (rule ri_test_subject_perm[OF FNew.prems])
  have out: "p \<bullet> a \<notin> A" using sub FNew.hyps(1) unfolding ri_test_subject_def by (auto split: if_splits)
  show ?case unfolding ri_proc.perm_simps permute_pure
    by (rule ri_test_surface.FNew, rule out, rule FNew.IH[OF FNew.prems])
next
  case FRep
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FRep)
next
  case FNIn
  show ?case unfolding ri_proc.perm_simps permute_pure by (rule ri_test_surface.FNIn)
next
  case FNOut
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FNOut)
next
  case FVIn
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FVIn)
next
  case (FVOut A a v)
  have h: "ri_test_surface A (RIPVOut (p \<bullet> a) (p \<bullet> v))
      {#RITHVOut (ri_test_subject A (p \<bullet> a)) (ri_closed_eval (p \<bullet> v))#}"
    by (rule ri_test_surface.FVOut)
  show ?case unfolding ri_proc.perm_simps
    by (fact h[unfolded ri_test_subject_perm[OF FVOut.prems] ri_test_eval_perm])
next
  case FNG
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FNG)
next
  case FVG
  show ?case unfolding ri_proc.perm_simps by (rule ri_test_surface.FVG)
qed

text \<open>Inverting a restriction uses the actual representative of the
  derivation, then aligns it with the requested representative. It does
  not identify alpha-equivalent binder coordinates syntactically.\<close>
lemma ri_test_surface_new_raw:
  assumes f: "ri_test_surface A S M"
  shows "(\<exists>a K P. S = RIPNew a K P) \<longrightarrow>
    (\<exists>b L Q. S = RIPNew b L Q \<and> b \<notin> A \<and> ri_test_surface A Q M)"
  using f
proof (induction rule: ri_test_surface.induct)
  case FZero
  show ?case by simp
next
  case FPar
  show ?case by simp
next
  case (FNew a A P M K)
  show ?case by (rule impI, rule exI[where x=a], rule exI[where x=K],
      rule exI[where x=P], rule conjI, rule refl, rule conjI, rule FNew.hyps(1), rule FNew.hyps(2))
next
  case FRep
  show ?case by simp
next
  case FNIn
  show ?case by simp
next
  case FNOut
  show ?case by simp
next
  case FVIn
  show ?case by simp
next
  case FVOut
  show ?case by simp
next
  case FNG
  show ?case by simp
next
  case FVG
  show ?case by simp
qed

lemma ri_test_surface_new_at:
  assumes f: "ri_test_surface A (RIPNew a K P) M" and a: "a \<notin> A"
  shows "ri_test_surface A P M"
proof -
  have shape: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q"
    by (rule exI[where x=a], rule exI[where x=K], rule exI[where x=P], rule refl)
  have w: "\<exists>b L Q. RIPNew a K P = RIPNew b L Q \<and> b \<notin> A \<and> ri_test_surface A Q M"
    by (rule mp, rule ri_test_surface_new_raw, rule f, rule shape)
  from w obtain b L Q where eq: "RIPNew a K P = RIPNew b L Q"
    and b: "b \<notin> A" and q: "ri_test_surface A Q M" by (elim exE conjE)
  show ?thesis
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
    have fixed: "\<forall>n\<in>A. ?p \<bullet> n = n"
    proof (rule ballI)
      fix n assume n: "n \<in> A"
      have bn: "atom b \<noteq> atom n" using b n by auto
      have an: "atom a \<noteq> atom n" using a n by auto
      show "?p \<bullet> n = n" by (rule ri_swap_fix_atom[OF bn an])
    qed
    have moved: "ri_test_surface A (?p \<bullet> Q) M"
      by (rule ri_test_surface_fixed_perm, rule q, rule fixed)
    show ?thesis by (fact moved[unfolded body])
  qed
qed

lemma ri_test_surface_new_iff:
  assumes a: "a \<notin> A"
  shows "ri_test_surface A (RIPNew a K P) M \<longleftrightarrow> ri_test_surface A P M"
  by (rule iffI, rule ri_test_surface_new_at, assumption, rule a, rule ri_test_surface.FNew, rule a, assumption)

lemma ri_test_surface_zero_iff:
  "ri_test_surface A RIPZero M \<longleftrightarrow> M = {#}"
proof (rule iffI)
  assume h: "ri_test_surface A RIPZero M"
  show "M = {#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#}"
  show "ri_test_surface A RIPZero M" unfolding h by (rule ri_test_surface.FZero)
qed

lemma ri_test_surface_rep_iff:
  "ri_test_surface A (RIPRep P) M \<longleftrightarrow> M = {#RITHRep#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPRep P) M"
  show "M = {#RITHRep#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHRep#}"
  show "ri_test_surface A (RIPRep P) M" unfolding h by (rule ri_test_surface.FRep)
qed

lemma ri_test_surface_nin_iff:
  "ri_test_surface A (RIPNIn a n K P) M \<longleftrightarrow> M = {#RITHNIn#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPNIn a n K P) M"
  show "M = {#RITHNIn#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHNIn#}"
  show "ri_test_surface A (RIPNIn a n K P) M" unfolding h by (rule ri_test_surface.FNIn)
qed

lemma ri_test_surface_nout_iff:
  "ri_test_surface A (RIPNOut a n) M \<longleftrightarrow> M = {#RITHNOut#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPNOut a n) M"
  show "M = {#RITHNOut#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHNOut#}"
  show "ri_test_surface A (RIPNOut a n) M" unfolding h by (rule ri_test_surface.FNOut)
qed

lemma ri_test_surface_vin_iff:
  "ri_test_surface A (RIPVIn e x P) M \<longleftrightarrow> M = {#RITHVIn#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPVIn e x P) M"
  show "M = {#RITHVIn#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHVIn#}"
  show "ri_test_surface A (RIPVIn e x P) M" unfolding h by (rule ri_test_surface.FVIn)
qed

lemma ri_test_surface_vout_iff:
  "ri_test_surface A (RIPVOut a v) M \<longleftrightarrow> M = {#RITHVOut (ri_test_subject A a) (ri_closed_eval v)#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPVOut a v) M"
  show "M = {#RITHVOut (ri_test_subject A a) (ri_closed_eval v)#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHVOut (ri_test_subject A a) (ri_closed_eval v)#}"
  show "ri_test_surface A (RIPVOut a v) M" unfolding h by (rule ri_test_surface.FVOut)
qed

lemma ri_test_surface_ng_iff:
  "ri_test_surface A (RIPNGuard c P) M \<longleftrightarrow> M = {#RITHNG#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPNGuard c P) M"
  show "M = {#RITHNG#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHNG#}"
  show "ri_test_surface A (RIPNGuard c P) M" unfolding h by (rule ri_test_surface.FNG)
qed

lemma ri_test_surface_vg_iff:
  "ri_test_surface A (RIPVGuard c P) M \<longleftrightarrow> M = {#RITHVG#}"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPVGuard c P) M"
  show "M = {#RITHVG#}" using h by (cases rule: ri_test_surface.cases) (simp_all add: ri_proc.eq_iff)
next
  assume h: "M = {#RITHVG#}"
  show "ri_test_surface A (RIPVGuard c P) M" unfolding h by (rule ri_test_surface.FVG)
qed

lemma ri_test_surface_par_iff:
  "ri_test_surface A (RIPPar P Q) M \<longleftrightarrow>
    (\<exists>L R. ri_test_surface A P L \<and> ri_test_surface A Q R \<and> M = L + R)"
proof (rule iffI)
  assume h: "ri_test_surface A (RIPPar P Q) M"
  show "\<exists>L R. ri_test_surface A P L \<and> ri_test_surface A Q R \<and> M = L + R"
    using h by (cases rule: ri_test_surface.cases) auto
next
  assume h: "\<exists>L R. ri_test_surface A P L \<and> ri_test_surface A Q R \<and> M = L + R"
  from h obtain L R where l: "ri_test_surface A P L" and r: "ri_test_surface A Q R" and m: "M = L + R"
    by (elim exE conjE)
  show "ri_test_surface A (RIPPar P Q) M" unfolding m by (rule ri_test_surface.FPar[OF l r])
qed

lemma ri_test_surface_total:
  assumes w: "ri_proc_wf G T P" and sub: "A \<subseteq> dom G"
  shows "\<exists>M. ri_test_surface A P M"
  using w sub
proof (induction rule: ri_proc_wf.induct)
  case WFZero
  show ?case by (rule exI[where x="{#}"], rule ri_test_surface.FZero)
next
  case (WFPar G T P Q)
  obtain L where l: "ri_test_surface A P L" using WFPar.IH(1)[OF WFPar.prems] by (elim exE)
  obtain R where r: "ri_test_surface A Q R" using WFPar.IH(2)[OF WFPar.prems] by (elim exE)
  show ?case by (rule exI[where x="L+R"], rule ri_test_surface.FPar[OF l r])
next
  case (WFNew G T n K P)
  have a: "n \<notin> A" using WFNew.prems WFNew.hyps(3) by auto
  have sub: "A \<subseteq> dom (G(n := Some K))" using WFNew.prems unfolding ri_scope_dom_update by auto
  obtain M where m: "ri_test_surface A P M" using WFNew.IH[OF sub] by (elim exE)
  show ?case by (rule exI[where x=M], rule ri_test_surface.FNew[OF a m])
next
  case WFRep
  show ?case by (rule exI[where x="{#RITHRep#}"], rule ri_test_surface.FRep)
next
  case WFNIn
  show ?case by (rule exI[where x="{#RITHNIn#}"], rule ri_test_surface.FNIn)
next
  case WFNOut
  show ?case by (rule exI[where x="{#RITHNOut#}"], rule ri_test_surface.FNOut)
next
  case WFVIn
  show ?case by (rule exI[where x="{#RITHVIn#}"], rule ri_test_surface.FVIn)
next
  case WFVOut
  show ?case by (rule exI, rule ri_test_surface.FVOut)
next
  case WFNGuard
  show ?case by (rule exI[where x="{#RITHNG#}"], rule ri_test_surface.FNG)
next
  case WFVGuard
  show ?case by (rule exI[where x="{#RITHVG#}"], rule ri_test_surface.FVG)
qed

end
